import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36065 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 8117414157133615890572) (lf 9150638986443679940632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819341473) (lf 134699570364428) (lf 12819341473) (lf 12819341473)) (node (lf 122610245099727) (lf 90166933192740) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 954857685445673004) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 720650713075810312) (lf 127007486189767) (lf 127007486189767)) (lf 66527500738633)) (node (node (lf 7748434236364146507923) (lf 1116976278524854283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 9150539923744552026166) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 7305631306099873546252) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 31338296188937) (lf 1117018059967332363) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 1026932871938179148) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 882786896731209748) (lf 122609976631447) (lf 122609976631447)) (lf 3514795))) (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652048) (lf 900805693824106524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 134701180977188) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 882796792335859750) (lf 15772459235) (lf 15772459235))) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831894059) (lf 7527091336166825705524) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 74772696662024) (lf 48933166948361) (lf 48933166948361)) (lf 1071986469458690218)) (node (node (lf 99516339658901) (lf 981883680853491723) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 7896107285733515526202) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 765688908372852748) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 6789122479188201341064) (lf 7379508360984463310872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1117009263874277460) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 6789167513528898502678) (lf 53332287348761) (lf 53332287348761)) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 1035913683048071196) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 134705073422430) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497681061) (lf 909820589123387434) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433745) (lf 3260783) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 918833286473154612) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1071931485487693832) (lf 120410416455883) (lf 120410416455883)) (lf 1648378493627318318)) (node (node (lf 47832447000599) (lf 954873077803057159) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 9150611983537613340730) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 8781541968785162420236) (lf 14295916739) (lf 14295916739)) (lf 8120901689)) (node (node (lf 102265051635858) (lf 837753100017549336) (lf 102265051635858) (lf 102265051635858)) (node (lf 855787295844221082) (lf 1117012562409160794) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 6789149501329412243482) (lf 1794139) (lf 1794139)) (lf 3162395))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 9150404810258172526636) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 7305577260705321746440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 891817186803892286) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 9150620987438333214772) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 8781316788803793485836) (lf 13758980293) (lf 13758980293)) (lf 16040943823)) (node (node (lf 1253401) (lf 981902375571374166) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 9150566955237920948296) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 6272631656766815633428) (lf 121510330671253) (lf 121510330671253)) (lf 16577716415)) (node (node (lf 121506840682651) (lf 8412670144302153367576) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148511) (lf 1103464381204840456) (lf 34638576148511) (lf 34638576148511)) (node (lf 990912328639266970) (lf 6789149504627947126816) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 6375612447) (lf 774704904257503260) (lf 6375612447) (lf 6375612447)) (node (lf 104466222612640) (lf 1103490770289606676) (lf 104466222612640) (lf 104466222612640)) (node (lf 122610177982670) (lf 6789167522324991524902) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 614411) (lf 3162463) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 963864884700430380) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 7305649318299359805448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925227)) (node (node (lf 46731190542357) (lf 1026906486007955484) (lf 46731190542357) (lf 46731190542357)) (node (lf 167129056133136) (lf 9150548930943806783542) (lf 167129056133136) (lf 167129056133136)) (node (lf 6375989319) (lf 738667310608580620) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 84628054252200188107210772) (lf 1117021358502264843) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279119897) (lf 9150611993433217990732) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951430) (lf 81370840498196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 7896161312436369653788) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 134701583302698) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 909818391173873702) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453707908) (lf 3178857) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267570048622602) (lf 8486322028001467220020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490512069) (lf 828737105206640648) (lf 13490512069) (lf 13490512069)) (lf 1941739)) (node (node (lf 117110136316053) (lf 1116991671687872519) (lf 117110136316053) (lf 117110136316053)) (node (lf 6863008549520194945170) (lf 918836585008037946) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1679561) (lf 76971719917580) (lf 1679561) (lf 1679561)) (lf 16712130791)) (node (node (lf 828750302635278472) (lf 8412526029114077249560) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 9150639019429028773972) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 82470351798294) (lf 53332287332425) (lf 53332287332425)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 630578717843881992) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 891813885987192880) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 8412670159695316156468) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 6051198665889813790732) (lf 129207314768067) (lf 129207314768067)) (lf 13503516619794991923246)) (node (node (lf 84023517546404981246148614) (lf 1117002666804314119) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 9150503904843137646664) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1071933684510949388) (lf 14430134419) (lf 14430134419)) (lf 136905708437688)) (node (node (lf 1286173) (lf 900803494800850968) (lf 1286173) (lf 1286173)) (node (lf 1548475) (lf 9150639022727563657306) (lf 1548475) (lf 1548475)) (node (lf 1558297154224275482) (lf 909811792090628122) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293467))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 9150422824656682041388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 675614714117668872) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 107759119564868) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 9150422830154240180278) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 7305586270103599759372) (lf 121509793849541) (lf 121509793849541)) (lf 1958125)) (node (node (lf 48929945346069) (lf 119855827910746) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 1117002666804510792) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 6789149498030877360148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16510599358)) (node (node (lf 121506572230797) (lf 963853889584152600) (lf 121506572230797) (lf 121506572230797)) (node (lf 1432179319744348190) (lf 134699301601288) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14832853149) (lf 855771894291759136) (lf 14832853149) (lf 14832853149)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 8412526031313100505116) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1103490770423824406) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 7010591501604692099110) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12349391012) (lf 1026915279752134700) (lf 12349391012) (lf 12349391012)) (node (lf 1646665) (lf 747672310840082440) (lf 1646665) (lf 1646665)) (lf 1630363545428901930)) (node (node (lf 83417800140907063963435012) (lf 810742494416699403) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 1035927976699232310) (lf 3557187619) (lf 3557187619)) (node (lf 1695943) (lf 7305658327697637818380) (lf 1695943) (lf 1695943)) (lf 2040053)) (node (node (lf 101715094462613) (lf 8412417942723020161048) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515703) (lf 8412679184486756958292) (lf 1515703) (lf 1515703)) (node (lf 1108007568553853078) (lf 720658410730946582) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 16442523696) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 909820588183650346) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 7527172400960118521908) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514207752328) (lf 882780299661443080) (lf 110514207752328) (lf 110514207752328)) (lf 1941733)) (node (node (lf 7822122132367603810436) (lf 100064618610742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112869908) (lf 9150539925943575281722) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 113263389507728) (lf 828739304229896204) (lf 113263389507728) (lf 113263389507728)) (lf 2023639)) (node (node (lf 50031738740763) (lf 7379517368183718068248) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 1035945568885276758) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 7305793441184017317910) (lf 48933972287513) (lf 48933972287513)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 810742497369554988) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853765) (lf 5534689829625983565832) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273482279) (lf 108858631045168) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731789) (lf 3506547) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 9150548929844295155764) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173263995074) (lf 6789068428839538032652) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16040943791)) (node (node (lf 118207768879251) (lf 1053954470104891403) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 8634031099575349706824) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 6789077440436839301140) (lf 48933972369477) (lf 48933972369477)) (lf 2007261)) (node (node (lf 18143888187405) (lf 9150485864056349065240) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 1053968763756265568) (lf 1548469) (lf 1548469)) (node (lf 122610379350171) (lf 7305793443383040573466) (lf 122610379350171) (lf 122610379350171)) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 675614716802023432) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 999907975236354118) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403094675) (lf 819738704125280280) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8412616117599299239990) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 7305604284502109274124) (lf 130305886871693) (lf 130305886871693)) (lf 974899)) (node (node (lf 31337759301641) (lf 125351037239307) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322647) (lf 9150639012831959007304) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 765693306419363860) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 121506840682637) (lf 981868288093667352) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292335) (lf 134699301928968) (lf 12819292335) (lf 12819292335)) (node (lf 995415378645057692) (lf 891800694129475616) (lf 995415378645057692) (lf 995415378645057692)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 9150404801462079504412) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644392003) (lf 134700912541728) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 828753596807315494) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349374600) (lf 9150611975841031946284) (lf 12349374600) (lf 12349374600)) (node (lf 57730333745223) (lf 7305676339897124077576) (lf 57730333745223) (lf 57730333745223)) (lf 131407411962027)) (node (node (lf 99516071190675) (lf 1116987273641295883) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 9150611981338590085174) (lf 12550840499) (lf 12550840499)) (node (lf 14966972619) (lf 8781397853597086302220) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 88520954912905) (lf 7822194189957278826520) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 9150566961834990714964) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882133) (lf 738672809240461334) (lf 66526426882133) (lf 66526426882133)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 9150548916650155622428) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 134703328591940) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727339076) (lf 828755796904312874) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647199) (lf 3506539) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 8412616116499787612212) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99739700883462732043010058) (lf 8781541966586139164680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909)) (node (node (lf 7822230220957885309060) (lf 963872583899070522) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 1026922976333529146) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 882782498684698636) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 102814874558611) (lf 8486322012608304431128) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 9150621006130030886998) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 82470352125974) (lf 66526963769369) (lf 66526963769369)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 7822239236948668891180) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 6272559592575707807752) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 891813888269008952) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 1062952877763674252) (lf 1035926877187604532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 182524098199620) (lf 7453151215494289850380) (lf 182524098199620) (lf 182524098199620)) (lf 1958063)) (node (node (lf 963853893275631750) (lf 981901276059746388) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957927) (lf 8486466154184659615816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522515988) (lf 6272613642368306118676) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1810621)) (node (node (lf 1279039888305586188) (lf 8633995044390051610648) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 9150639028225121796196) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 6272631663363885400096) (lf 122610245001371) (lf 122610245001371)) (lf 3244321))) (node (node (node (lf 13490004101) (lf 3227993) (lf 13490004101) (lf 13490004101)) (node (lf 11745419427) (lf 8633995055385167888428) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 6272613635771236352008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 122052770775128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 963853892201398296) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 918834385984782390) (lf 12819226791) (lf 12819226791)) (node (lf 14832738445) (lf 8781343810401557757964) (lf 14832738445) (lf 14832738445)) (lf 1666396739890462770)) (node (node (lf 31338296188949) (lf 136348502524000) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 963882476886474828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 7231952420594004721684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 1053925882802733080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 1103472078054785036) (lf 12819325111) (lf 12819325111)) (node (lf 105784551419033653416149022) (lf 7453250307880231714852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 12819308705) (lf 1103472078591655956) (lf 12819308705) (lf 12819308705)) (node (lf 14967070935) (lf 828752498369429540) (lf 14967070935) (lf 14967070935))) (node (node (lf 106507) (lf 3473755) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 8412670155297269645356) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 720650714149552136) (lf 127008023060679) (lf 127008023060679)) (lf 1621353597059760200)) (node (node (lf 1220629) (lf 819740903148535836) (lf 1220629) (lf 1220629)) (node (lf 167129056133164) (lf 963870382258569270) (lf 167129056133164) (lf 167129056133164)) (node (lf 5302214727) (lf 720652912099065868) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 48930482233353) (lf 1117019160485757030) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339772813337) (lf 1035940071327137868) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 891794095985967124) (lf 118211661586583) (lf 118211661586583)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884619280) (lf 8412616103305648078876) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 1103483074916057126) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 7453376409769309945894) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 3506533) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831861283) (lf 7822239241346715402292) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 74773770403848) (lf 57729259970569) (lf 57729259970569)) (lf 1071986469458493610)) (node (node (lf 117108525703317) (lf 98965106982964) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 900822186498523194) (lf 12282388627) (lf 12282388627)) (node (lf 13893214409) (lf 765688909446594572) (lf 13893214409) (lf 13893214409)) (lf 7986798647)) (node (node (lf 720660063086346376) (lf 7822230218754297856024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515673) (lf 9150611997831264501844) (lf 1515673) (lf 1515673)) (node (lf 66526426882121) (lf 765694405930991638) (lf 66526426882121) (lf 66526426882121)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 1053928081825988636) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 5460866824533992112136) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 8191264189316566958122) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 5534689831825006821388) (lf 129206509478091) (lf 129206509478091)) (lf 13503516619794991923246)) (node (node (lf 47832446984211) (lf 963880280480464968) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 9150620990736868098106) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 909804097522712588) (lf 14295916691) (lf 14295916691)) (lf 66527500640313)) (node (node (lf 119857237680274) (lf 9150422813661565763608) (lf 119857237680274) (lf 119857237680274)) (node (lf 855787295844155546) (lf 9150612001129799385178) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 6789167515727921758234) (lf 52232909840411) (lf 52232909840411)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 7822257251347178405932) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 666607517547266056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 104460584681534) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 9150639001836842729524) (lf 4228259887) (lf 4228259887)) (node (lf 14832738507) (lf 6051207673089068548108) (lf 14832738507) (lf 14832738507)) (lf 16040943791)) (node (node (lf 18143619768341) (lf 117656804655190) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 1026930672914923592) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 738671705970737172) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16040845503)) (node (node (lf 86322065875085) (lf 8634031073187070640152) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 1103469878763061256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999919527894007962) (lf 765699900804775968) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3391797) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 12752224416) (lf 134700107235348) (lf 12752224416) (lf 12752224416)) (node (lf 53332690018337) (lf 8781415882289246978086) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 9150548925446248644652) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 738665112659066888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076604459)) (node (node (lf 46732801155093) (lf 1116978477548142599) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 981884780768084022) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 738667311682322444) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 84628054252200188107194376) (lf 6346382606463792283672) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1405154423445291032) (lf 9150621000632472748108) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 720658406972850198) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 10805780625) (lf 8043735265026314502172) (lf 10805780625) (lf 10805780625)) (node (lf 15235375299) (lf 134701583630378) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8781559997477323096102) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 3228009) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 9150404814656219037748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 7305766411889671651336) (lf 110514274869385) (lf 110514274869385)) (lf 15906726117)) (node (node (lf 117108525670533) (lf 1116991672695062580) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 13758963857) (lf 76972793659404) (lf 13758963857) (lf 13758963857)) (lf 16712130775)) (node (node (lf 828750302635262088) (lf 8486313005409049673752) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 981902372954128470) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 7305739397988488773654) (lf 66526963769429) (lf 66526963769429)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7305541231908302716936) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 101162049536048) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113261375783046) (lf 3359091) (lf 113261375783046) (lf 113261375783046)) (node (lf 1351106279510458404) (lf 8634031088580233429044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982156300482) (lf 6124985642184786214924) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040943847)) (node (node (lf 84023517546408279848181766) (lf 1117002667811340360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 7896161336625625464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 5903633724897170210836) (lf 14698569923) (lf 14698569923)) (lf 136905708437688)) (node (node (lf 18143888236565) (lf 8412616101106624823320) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 1035953265466703968) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 7453313352777456877594) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7822320301741961707564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 6789077433839769534472) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 909835982286176326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 7822320307239519846454) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871749) (lf 675616915825278988) (lf 130305886871749) (lf 130305886871749)) (lf 1949932)) (node (node (lf 18143619768329) (lf 1117012563415990362) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 9150611991234194735176) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 765693303735009300) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 15973728446)) (node (node (lf 88521223348365) (lf 8412679151501408124952) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 1103483072902791176) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 87967909937184) (lf 14832804045) (lf 14832804045)) (lf 3326247)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 8633886960198017777692) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 134700241453078) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7231952430489609371686) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11141415048) (lf 1035922479141093420) (lf 11141415048) (lf 11141415048)) (node (lf 48933166964805) (lf 747672311913824264) (lf 48933166964805) (lf 48933166964805)) (lf 1630361895557480490)) (node (node (lf 83418980732527781374738436) (lf 918828887084204043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 1053942375477149750) (lf 3959873587) (lf 3959873587)) (node (lf 1827023) (lf 7453232280287582666764) (lf 1827023) (lf 1827023)) (lf 2007269)) (node (node (lf 88520954929289) (lf 8633778871607937433624) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 8634040113371674230868) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 6272631657866327261206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 9150539909450900865052) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 134702925938750) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 93464394334250) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 3391851) (lf 253963) (lf 253963)) (node (lf 129205167055019) (lf 7822320306140008218676) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 882780300735184904) (lf 1663051) (lf 1663051)) (lf 1941709)) (node (node (lf 7822230220957885309074) (lf 1116992772206690358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11363446580124630417428) (lf 963872581281824826) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728595) (lf 855760900920426508) (lf 1728595) (lf 1728595)) (lf 2023607)) (node (node (lf 85231410240267290920763402) (lf 7822239225953552613400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 1053959967663194198) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865689) (lf 891795195497594902) (lf 66526426865689) (lf 66526426865689)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 5903624711100845686792) (lf 125907571875973) (lf 125907571875973)) (node (lf 65428391796839) (lf 6980042800) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 3288473613) (lf 3539315) (lf 3288473613) (lf 3288473613)) (node (lf 846771849111306380) (lf 981883681256456244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053962173398212802) (lf 7010429357724455305228) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1958119)) (node (node (lf 118209782161559) (lf 1117004866834595916) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 9150539933640156676168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 7010438369321756573716) (lf 46734814781461) (lf 46734814781461)) (lf 2007229)) (node (node (lf 1279039888305635348) (lf 7822338305145354944536) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548461) (lf 1117019159478976608) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 882790195266093082) (lf 121510733373595) (lf 121510733373595)) (lf 3522845))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 9150485875051465343020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 675614717875765256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 108858631192646) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013707411) (lf 900803497418096664) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 8486403093894271664182) (lf 11745452199) (lf 11745452199)) (node (lf 14832738501) (lf 7453178237092054122508) (lf 14832738501) (lf 14832738501)) (lf 811091)) (node (node (lf 48929945346057) (lf 126452897726560) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 7896161338824648720460) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 828743699055116308) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 103914386137229) (lf 9150566928849641881624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 1103503963624030216) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 87967910264864) (lf 1826911) (lf 1826911)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 837755299040804892) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 134700912672800) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 8191183122324250886182) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 8634112148975479734316) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7453250292487068925960) (lf 48933166964745) (lf 48933166964745)) (lf 131407411765419)) (node (node (lf 117108257235091) (lf 819754097288069172) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 9150620988537844842550) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 6789167508031340363788) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 101715631349909) (lf 7895981166252251250712) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515701) (lf 1026937269984690260) (lf 1515701) (lf 1515701)) (node (lf 48934106603545) (lf 6789149499130388987926) (lf 48934106603545) (lf 48934106603545)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 134703462678598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339044) (lf 7453367404769078444074) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647215) (lf 3539307) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 8486403092794760036404) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99740291179273090748661770) (lf 909801897425715208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301)) (node (node (lf 1237015) (lf 102263641866298) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1035930175722487866) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151171) (lf 7453376395475658784780) (lf 5839151171) (lf 5839151171)) (lf 2039929)) (node (node (lf 120407060603027) (lf 9150404799263056248856) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 9150639020528540401750) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 6051252716781923729434) (lf 66526426767385) (lf 66526426767385)) (lf 3326231))) (node (node (node (lf 73735) (lf 3375437) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 7896026213243641315372) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 666607514862911496) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8781541992974418231352) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 1062952877763625100) (lf 1053941275965521972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 182524098199564) (lf 666609716570521612) (lf 182524098199564) (lf 182524098199564)) (lf 16040943847)) (node (node (lf 7896026202252887867526) (lf 116557293027412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 8634040106774604464200) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 720657307461222420) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 134156258083004)) (node (node (lf 88521223397525) (lf 9150503878454858579992) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 9150639029324633423974) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 738678303040503840) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277089))) (node (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 9150503889449974857772) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 720650710391455752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 130849266532440) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 83571944194072) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 9150503894947532996662) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 6051252709085342334988) (lf 15906480269) (lf 15906480269)) (lf 2023669)) (node (node (lf 48930482233365) (lf 136347495694347) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 9150548943038434689100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 828743701202665492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 1116976278525444120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 1103475376589717516) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756520478) (lf 765702102512386084) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3457325))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 6715389547731715719196) (lf 2214846487) (lf 2214846487)) (node (lf 12685090977) (lf 134700106907668) (lf 12685090977) (lf 12685090977)) (node (lf 14967070927) (lf 891802892078989348) (lf 14967070927) (lf 14967070927))) (node (node (lf 221195) (lf 3490139) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 8486457131592242069548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 6272631650169745866760) (lf 127008023044291) (lf 127008023044291)) (lf 1621361843598311496)) (node (node (lf 46732801122323) (lf 954848891969896476) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 8412679167994082541622) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989323) (lf 6272631652368769122316) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 48932092911641) (lf 1117019159478976523) (lf 48932092911641) (lf 48932092911641)) (node (lf 66524279136309) (lf 1053954470105055308) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 891794097059708948) (lf 122609976533143) (lf 122609976533143)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 8486403079600620503068) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161600707) (lf 134701315194918) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 891803991590617126) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 819754094670823476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 7305739390291907379208) (lf 57730333745161) (lf 57730333745161)) (lf 1062978719843958954)) (node (node (lf 99516071190661) (lf 1026919677798285323) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 9150485882748046737466) (lf 12550824099) (lf 12550824099)) (node (lf 1695949) (lf 8781415867995595816972) (lf 1695949) (lf 1695949)) (lf 7986667575)) (node (node (lf 828750302635278484) (lf 7896017195049270280216) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2039993) (lf 8634112170965712289876) (lf 2039993) (lf 2039993)) (node (lf 48934106505241) (lf 765694407004733462) (lf 48934106505241) (lf 48934106505241)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1116978477548699676) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 6051162634893771505672) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 909820590197129258) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 7896161325630509187124) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 5682263784414951669772) (lf 129206375243971) (lf 129206375243971)) (lf 1648378493627121710)) (node (node (lf 84022336846697872777953286) (lf 109960223260744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9150639005135377612858) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 8781559983183671934988) (lf 14698602707) (lf 14698602707)) (lf 13872496543862660726840)) (node (node (lf 119859250954395) (lf 7822320290746845429784) (lf 119859250954395) (lf 119859250954395)) (node (lf 846779546229620890) (lf 8634112174264247173210) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033349713947) (lf 7453250302382673575962) (lf 50033349713947) (lf 50033349713947)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 837764095133827116) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 666607518621007880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 891820484265033796) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 837769592691966006) (lf 7449485359) (lf 7449485359)) (node (lf 15906480331) (lf 6272568601973985820684) (lf 15906480331) (lf 15906480331)) (lf 16040911055)) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 1035937872303882312) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 6789140490831622602772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16510730462)) (node (node (lf 103914386186389) (lf 9150539907251877609496) (lf 103914386186389) (lf 103914386186389)) (node (lf 1432179320012849182) (lf 1103472077786349576) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 14832853205) (lf 7453250305681208459296) (lf 14832853205) (lf 14832853205)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3424565) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 6715425576528734748700) (lf 4228112411) (lf 4228112411)) (node (lf 12752191648) (lf 134700107366420) (lf 12752191648) (lf 12752191648)) (node (lf 6510338081) (lf 828753594659766310) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 3277151) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 981879283209945132) (lf 12416491657) (lf 12416491657)) (node (lf 8486466157489772093574) (lf 6789149491433807593480) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1630363545429098570)) (node (node (lf 46732801187861) (lf 1116978478555529244) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 6272640659568023879692) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 88520954929301) (lf 7895909108658213191704) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405189058262908952) (lf 9150639015030982262860) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1108007568553951382) (lf 6789122477532624715798) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293449))) (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521156264080) (lf 954848889352650780) (lf 88521156264080) (lf 88521156264080)) (node (lf 1613893) (lf 134701583761450) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 91266445148198) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 3309929) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 837768493180338228) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 855758701897170952) (lf 13490512009) (lf 13490512009)) (lf 15906726093)) (node (node (lf 117110136348821) (lf 1116991671687872523) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 7896161328929044070458) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679505) (lf 7231952416195958210572) (lf 1679505) (lf 1679505)) (lf 16712130743)) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 9150566962934502342742) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 828744800714293270) (lf 53332287332377) (lf 53332287332377)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 7453115184498247565320) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 107758045659184) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 9150539922645040398388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053955576194228418) (lf 6272559594774731063308) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1958123)) (node (node (lf 84023517546408279781031942) (lf 1117002666804314123) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680295) (lf 954873078608461896) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 6124994653782087483412) (lf 14698569875) (lf 14698569875)) (lf 136905708437688)) (node (node (lf 18143888236557) (lf 8486403077401597247512) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 1053967664244621408) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 828747000811290650) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440925))) (node (node (node (lf 40133852209157) (lf 3539285) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368103) (lf 7896107278036934131756) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 7010438362724686807048) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 909835983359918150) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 9060483083) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 7896107283534492270646) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 6125012663782550487052) (lf 112713566560397) (lf 112713566560397)) (lf 974947)) (node (node (lf 31338296188951) (lf 1117012562409111563) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015642742935) (lf 8634112164368642523208) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 6789167512429386874900) (lf 1761367) (lf 1761367)) (lf 135255903944894)) (node (node (lf 121506840682645) (lf 8634040080386325397528) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325103) (lf 1103489669972656136) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 882793493800976416) (lf 14832803997) (lf 14832803997)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 9150395794262824747036) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 134700241584150) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7305739406784581795878) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136398098442) (lf 3440993) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166211170440) (lf 1053936877919010860) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 8781397851398063046664) (lf 57729259987013) (lf 57729259987013)) (lf 131407546245323)) (node (node (lf 83418980840614172431630340) (lf 94567060471852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405347) (lf 1116992771199860790) (lf 3691405347) (lf 3691405347)) (node (lf 1958095) (lf 747674509863337996) (lf 1958095) (lf 1958095)) (lf 2007253)) (node (node (lf 101715631349911) (lf 9150287705672744402968) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 9150548947436481200212) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 738672805482364950) (lf 53332287348821) (lf 53332287348821)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3309887) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 8043744272225569259548) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1103490773510832196) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 93465468076074) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385035) (lf 3441003) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 7896107282434980642868) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 891787498916200456) (lf 58829174317131) (lf 58829174317131)) (lf 1941677)) (node (node (lf 7822230218758660702340) (lf 1116992771199516683) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 9150548933142830039098) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 85232590831888008332066826) (lf 819738701508034584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 1117010363385905238) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 891795196571336726) (lf 66526963769417) (lf 66526963769417)) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 6863008545114027376684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 6051198663690790535176) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 855785091249979448) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (node (lf 1062952877763674276) (lf 9150566944242804670516) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 118209782145171) (lf 1117004865827602443) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 963880277863219272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 675621313871790100) (lf 48933972254741) (lf 48933972254741)) (lf 1941725)) (node (node (lf 1279039888305635340) (lf 7896125281440327368728) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548445) (lf 1117021358502264928) (lf 1548445) (lf 1548445)) (node (lf 122610245066955) (lf 909811794104107034) (lf 122610245066955) (lf 122610245066955)) (lf 3178785))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 7822338316140471222316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 7305604282303086018568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 111057654448202) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 918817895927611416) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 9150485880549023481910) (lf 12819226795) (lf 12819226795)) (node (lf 15906480325) (lf 693631314334793740) (lf 15906480325) (lf 15906480325)) (lf 811059)) (node (node (lf 48932092846103) (lf 126450683084811) (lf 48932092846103) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 8634031101774372962380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 909808493555744788) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 121506572181645) (lf 1026904284635856920) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 134699302060040) (lf 1564847) (lf 1564847)) (node (lf 53332690034775) (lf 6789149506826970382372) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (node (lf 10625473221738958618640) (lf 9150422815860589019164) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 1103475378200330276) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 828753597881057318) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827026571307) (lf 9150620983040286703660) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259986953) (lf 765686710423339016) (lf 57729259986953) (lf 57729259986953)) (lf 129207851638955)) (node (node (lf 117108525670547) (lf 918833285130780683) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 9150639002936354357302) (lf 12148170899) (lf 12148170899)) (node (lf 14966972615) (lf 7305676342096147333132) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 101715094446217) (lf 774702705234247704) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 1035944469373648980) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 747680007421476886) (lf 53332287348809) (lf 53332287348809)) (lf 3211535))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 134705073340504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 891806190613872682) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 3162479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944578930204834) (lf 9150485879449511854132) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291233317385855918090) (lf 999873890375893000) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1957999)) (node (node (lf 30238247673875) (lf 1116994971229945914) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759972) (lf 1053944574500405306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 891789697939456012) (lf 14430150867) (lf 14430150867)) (lf 8121032793)) (node (node (lf 120409073885339) (lf 7822257240352062128152) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1026940568519573594) (lf 102816351084699) (lf 102816351084699)) (node (lf 103971162662587912732344344) (lf 720660605996105754) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408153))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 8043600165833586163756) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 6789068426640514777096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798918) (lf 101162049798200) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1116991671688233012) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 8191020978444014092300) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411994831)) (node (node (lf 963870386017198214) (lf 1117009264881107028) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091751) (lf 9150548940839411433544) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 6789122476433113088020) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577847519)) (node (node (lf 88521223397517) (lf 7896161310237346398232) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1103458883646619656) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 7010501426313609642016) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195173))) (node (node (node (lf 13490069641) (lf 3342681) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 7896161321232462676012) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497987) (lf 6789122469836043321352) (lf 118210990497987) (lf 118210990497987)) (lf 57731273498697)) (node (node (lf 12013756563) (lf 1035911486239457304) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 7896161326730020814902) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 6272613637970259607564) (lf 130305886822541) (lf 130305886822541)) (lf 2007267)) (node (node (lf 31337759285257) (lf 1117018059967332359) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 8486484170782192386124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 828743702276407316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 9150611964845915668504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 134699570036748) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393488019486) (lf 765702103586127908) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522861))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 12752224440) (lf 1103489670777962516) (lf 12752224440) (lf 12752224440)) (node (lf 14967038159) (lf 90166933520420) (lf 14967038159) (lf 14967038159))) (node (node (lf 352267) (lf 3539291) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 9150539918246993887276) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 738665108900970504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1621361843598295112)) (node (node (lf 29139004497941) (lf 963856091224653852) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 8486466144289054965814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731147) (lf 7453223273088327909388) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 48932092846089) (lf 1117021359509012586) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136281) (lf 1117004865827766348) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 909808494495481876) (lf 135804116066455) (lf 135804116066455)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 10805813401) (lf 9150485866255372320796) (lf 10805813401) (lf 10805813401)) (node (lf 15235342531) (lf 134701315325990) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 891803992664358950) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453732493) (lf 3408231) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884478223274941366282) (lf 8412535051706494795828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532535098123534404) (lf 828737104132898824) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1071985919098699946)) (node (node (lf 117108257235077) (lf 1053941275965161483) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 7822338323837052616762) (lf 12550824083) (lf 12550824083)) (node (lf 1695945) (lf 909804095509233676) (lf 1695945) (lf 1695945)) (lf 2040055)) (node (node (lf 828746454143238280) (lf 810731502253277208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 9150621005030519259220) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 82469278056470) (lf 66526426882073) (lf 66526426882073)) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 6272523563778688778248) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 93465468403754) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695879) (lf 3342703) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 954862083492184116) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 5903624713299868942348) (lf 129207314784459) (lf 129207314784459)) (lf 1648378493358686254)) (node (node (lf 84023517438318590189256710) (lf 1035937874518523976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 918844281589432392) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 76972793987084) (lf 14430134467) (lf 14430134467)) (lf 16712122612)) (node (node (lf 119859250946194) (lf 7896107267041817853976) (lf 119859250946194) (lf 119859250946194)) (node (lf 855786745484361882) (lf 9150621008329054142554) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275530) (lf 765696604954247194) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 8486340038001930223660) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 5903633718300100444168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 891820485338775620) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8412553067204515938358) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 675616913140924428) (lf 13758980237) (lf 13758980237)) (lf 16040911023)) (node (node (lf 31337759301653) (lf 1117010363385823243) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642841255) (lf 1053952271081799752) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 7453223277486374420500) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16510730430)) (node (node (lf 121506572230805) (lf 8043744270026546003992) (lf 121506572230805) (lf 121506572230805)) (node (lf 1432179320012783646) (lf 1103473177297993736) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832853197) (lf 765699904562872352) (lf 14832853197) (lf 14832853197)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3473717) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 810733701276532764) (lf 6375596059) (lf 6375596059)) (node (lf 12617973920) (lf 1103489670912180246) (lf 12617973920) (lf 12617973920)) (node (lf 6510288929) (lf 1071947978161651750) (lf 6510288929) (lf 6510288929))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 9150566939844758159404) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466157489704943750) (lf 7305658325498614562824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630363545429098538)) (node (node (lf 46732801122309) (lf 1116978477548142603) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 1026920777310273590) (lf 3959857203) (lf 3959857203)) (node (lf 1695947) (lf 6789149493632830849036) (lf 1695947) (lf 1695947)) (lf 1108019663920054450)) (node (node (lf 84122774184073) (lf 702645111196188696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 963886874932985940) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 720658409657204758) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 16442392624) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 828755793683021866) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 3342697) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 9150422829054728552500) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 7305793433487435923464) (lf 13490495625) (lf 13490495625)) (lf 15906726061)) (node (node (lf 6641530511650192507012) (lf 954863185621057590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112869924) (lf 954865382027067450) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1646737) (lf 7305739392490930634764) (lf 1646737) (lf 1646737)) (lf 2023655)) (node (node (lf 50031738724379) (lf 9150395792063801491480) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 1026938369496318038) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 855766398478565398) (lf 66526426865737) (lf 66526426865737)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 7822230229749414133804) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 630578720528236552) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 108857557303344) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3424627) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059301) (lf 963869282746941492) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398221003) (lf 666609713886167052) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16040943823)) (node (node (lf 100615582834835) (lf 1026932871938015243) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 8412670170690432434248) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 675621311187435540) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 15944730714125) (lf 8633977029991542095896) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1117018059967332448) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350219) (lf 855768597501820954) (lf 122610379350219) (lf 122610379350219)) (lf 3473693))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 900814489917128748) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 7305586267904576503816) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 8781560015069509140550) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10134659219) (lf 810731504870522904) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 900819987475267638) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849485) (lf 6272586616372495335436) (lf 121509793849485) (lf 121509793849485)) (lf 974931)) (node (node (lf 48930482233367) (lf 125353386082400) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322663) (lf 9150620998433449492552) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 7453250299084138692628) (lf 48934106587207) (lf 48934106587207)) (lf 991329)) (node (node (lf 103914654638221) (lf 9150548914451132366872) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 1103490769484300296) (lf 1564859) (lf 1564859)) (node (lf 14832738461) (lf 891800693055733792) (lf 14832738461) (lf 14832738461)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 819740900531290140) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1103489671583268896) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7453313359374526644262) (lf 7181475939) (lf 7181475939))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 12349390984) (lf 1116987273641721900) (lf 12349390984) (lf 12349390984)) (node (lf 40136939708425) (lf 765686706665242632) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059)) (node (node (lf 86321931657363) (lf 1116987274648551468) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 747674510937079820) (lf 13893198023) (lf 13893198023)) (lf 2007221)) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 981901273442500692) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603593) (lf 738672808166719510) (lf 48934106603593) (lf 48934106603593)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 963856088607408156) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 134703328460868) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 7305739408983605051434) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 900818887963639860) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979623499) (lf 891787499989942280) (lf 58829979623499) (lf 58829979623499)) (lf 15906676941)) (node (node (lf 7822230220957683957892) (lf 954865384644313146) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 9150566947541339553850) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107603027) (lf 7453367388276404027404) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 85232590957989897410068490) (lf 8412535036313332006936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 9150611998930776129622) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 999881586957287446) (lf 53332287234073) (lf 53332287234073)) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 7379517379178834346028) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 6124985639985762959368) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 891813887195267128) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1026919677798645812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 1958095)) (node (node (lf 819738705199775878) (lf 963886877550231636) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104703966975552176150) (lf 8412679177889687191624) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522516036) (lf 6051252713483388846100) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1941693)) (node (node (lf 1279038238836817932) (lf 918817893310365720) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 9150621013826612281444) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 84669375381530) (lf 122610245066907) (lf 122610245066907)) (lf 3211553))) (node (node (node (lf 9740205143287027277830) (lf 3178841) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 918828888426643500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 6051252706886319079432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 1071967769371410506) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403111059) (lf 954846692946640920) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 7822338321638029361206) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 693631315408535564) (lf 13758931085) (lf 13758931085)) (lf 679987)) (node (node (lf 18143619751945) (lf 128651921014880) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 9150539935839179931724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 81369766428692) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 1035911484024815640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911309487) (lf 1103463281961631756) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034719) (lf 6789167521225479897124) (lf 53332690034719) (lf 53332690034719)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 8043681221830785957916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 134701180649508) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 8781478932684030279718) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 9150638997438796218412) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 891787497708060680) (lf 57730333745221) (lf 57730333745221)) (lf 1071986469458690250)) (node (node (lf 117110136283283) (lf 954862082686615563) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 7822320309438543102010) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 7453250294686092181516) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 101715631349897) (lf 9150359763266782461976) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 1053958868151566420) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 765694403246637078) (lf 66526963769431) (lf 66526963769431)) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 1026906483659112476) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 16442523736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727093284) (lf 891806191687614506) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187975) (lf 3244399) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 7822338320538517733428) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291233317385788735498) (lf 74773770731528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61030076833871)) (node (node (lf 30238650343447) (lf 1116994970222805003) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 1116994970223116346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 891789699013197836) (lf 14698586323) (lf 14698586323)) (lf 8121032761)) (node (node (lf 120409073868947) (lf 7896044216647034552344) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1035947767908532314) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103972048106303450790821912) (lf 7305631313796454940698) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3490073))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 819749696624312364) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 7010429355525432049672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214755541699262988326) (lf 891817185730150462) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187981) (lf 3473785) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 9150611980239078457396) (lf 3288719403) (lf 3288719403)) (node (lf 182524098150412) (lf 666609717644263436) (lf 182524098150412) (lf 182524098150412)) (lf 131407411994799)) (node (node (lf 963870385950048390) (lf 1117009263874179083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 981894676372734024) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 720657310145576980) (lf 117112149942421) (lf 117112149942421)) (lf 16577847487)) (node (node (lf 103914654638235) (lf 954846690329395224) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 1103463281693196296) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 738678306798600224) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227941))) (node (node (node (lf 13490135177) (lf 3359067) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 8043735273822407524396) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 7305631303900850290696) (lf 118211393167559) (lf 118211393167559)) (lf 66527500755017)) (node (node (lf 14161240211) (lf 1116976279532273688) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664260774) (lf 954863183003811894) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 720652909414711308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 48929945329673) (lf 1117018060974129252) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 9150566957436944203852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 855765298966937620) (lf 122609976631495) (lf 122609976631495)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 9150620972045170425880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819341497) (lf 1103490769752735756) (lf 12819341497) (lf 12819341497)) (node (lf 12913148743045081579550) (lf 90165859450916) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p36065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b343b54835911e20d27cfc2ed00be08347cf8fb48fd33ea43f44fe58eb2101a3f2c7e511aa20c242cc83710b11f0647287c09e773cec14f8ed09fc7020c06982c90076023a7f0c0e902c605127efc02908c93d4e033836102ad3a867a982aa8f430124750427380be09ca05ec7a101793f7628880ca9fb7144c0654f9f9f3e20c23d6c8c30f593f660438f8e9faf3d5c3c24fd58f86211a7e9c0e501953f4620b8fba9ed33da405e4fcf85ce3cea7b5c84710af239c42b479b80b602f43cd88e50f0a01cc00288e89d9f06541bb4849817a3dac0a3479f817a1e6c3cf88e511aa1e144248071000e11ca422cecf10893f3602d800700e53f2e1a88f4a9f930d447c74fc78062024a7e2c0d70a063ee27e1c0d70a1219647dc4fc18a5a032a3d2c7a501793efe05e879b11ca1e140394fbd80b605ac0a34fbb8d1612fa7dcc49d0ef3016c3bc49ad82d626b279fc79b017923a679f8272919b23a446686f89f6f08ec16d4fb180b63ec27dac3ad07c53ece7c9880280ef016c03b4fb1806a01ba7d7c16b01aa0b847a54fad80b600dc25180709e97016c7bb888f0fd209c400880051e953dde02d878d0f723dda7b4cf6904e920ce46188328feb223c3fa483f91aa20fa7d5c0ef1f31213e41b884e9f53223c3e44f259e4a3e723cec79d01793e9e7ca821c95973e4c3ca4a3181da0512152c3ad0549284e29c85f50b91278e04382a4904b23a441249ad80b60354102821d028a1ed43ec47998fea223c3cc4993932626b456581091425264e4c98107021628c24c9c9e3021a264a46dc8dd11b51e8e3d180bc90cb23a44324fa5861e0cc27d1c30f07613e861c884069f3f23543f28f3a9f3b0c3c1974f6381ba3d8a3d4c7a911ce1e1a7cdc51501951df606d877c9f3301941af81569f170c3c7c54f53817a3d4c3f747ed91ca1fb27cbc8d50fc93e563ec8f9391aa1e227c3c05f1f0d3e460b5821c9f1f017405e8f6b02993e363ff83089f170cbc78e83b0904723ac4114f898fde3dc41824ebf808a3afa7c3c03300dd1e4e47387929e871be47a1889a9f0b037c02680a09f07239c3f74f699ed21f927bdc05f1ef53d9610181cd017a02443cd88e50f211f8606982c906091df602180a08ee71f843f487730efa1e144268f649f031e7c05e4779817a1e6c3cf87730ef21e144248f659eca01ca7bfc8d510913df63f4888f10993dee11a82729ef3105c2bb847a9eef01bc00181449eeb023c1808f738f263dc647388009edf143c0654f6d9ed602f27b3cf6701791ed646a87b49ed71ed47b4c8d50f3d3d9e3d08ebb0289201e3be88069ecb001c23a4f6383d63cca3d8c8e50f613d860378f35817a3cd43c247c791861f1a7afcf570fa93d1e7a387e09ebb082c0a24f5b91ca1f823e1c8e70f853d6611d82be9eaf23944224f55817a1f0c7a9c8e70f393d463ea821e9e9f017c138821d0fc223943ea4f4d81de055a3dbc7b711861f9a7a5c14500de3d263d88f4791ca1e127a2c8e70f513d0e47588ca9e831df43f448b391d222ca79fc7e9017a1df43d14f3d85ea0aea79dc23504e13ce607b81c69e6f0c0405e87ff1e6b23943cd4f3380960282798c2651da93cbe36987669e5b1c5422585eb0ac53c7678e88229e57090c122870e9deb0f542f78ef49e5301ec0d4437b82a60dea793c1af03a53c9646c880b91d2202a3a5c7170e953c8e390846f0af11d2e18b833e872b1cb438883950e953c8611f802c902b23ac40a4f1f8e2a14f42f681230ac93c7647588089e3714dc2ac4f1982820d52467c8cf0df121fe3e6886791ba219a3dfc87f11d61f2a3a4c7110e911e063c087be9e2f0e9475347838f0621fc2e34f158b920ec4789c885113220aa788c8631e1f23ac43f4f0d8eae102a785c1af07653c2638887469e0f1724782c6f9110223744674f0390c621be475886e9e030f041e1832505713bfe318870e9dfb0cc477dc7cd101b23744064ef98a721722318c027005218c277bc24905ee0ae277ac229013607f2779c7250b4205042bd4e998dfa3a62778c3d50eb53bbe17a82b69ddb0bcc15c4eeb8e26191c3aa85629dd3165c773c5350aad3b9600d802908bd3b8e11e823b07893b8611d8edf85ea0ae2167c23b059e0ada76ec3ef07813b6e2c2857f02013b6619c80f3025d164621185909daf145c21184d29dab1c5c1cd83d106793b4e077812e9da30c143f08ecf91ca1ffa766c7310b1d3b2e28e85850c113b26171830707ce1ffc763c8e5105d3b161e9875a9d87030c1164eb78c123adc2c74ec180d2122439a84869d7f018c070819901013af64258ebb91861eda75cc3cb06320cf275bc7310c113ad6063802c847f08f411f870e9d6701a428b84869d630cec0974eaf8a42032a756c7030e121632755c5130c111d36394874c9d5303840c9822c911323944444ea78e221c9c3a545918a2e132a2c5c5910e0a162a74fc41d1d3d3a9628880690952106c2444ea380c6144425684889d43018c07184af01013a7e270850f09953a7628884ad090d3a6e2f783db0eb53a661ea8e978bde1d6a74ac2f705753a4e12082b69d2312dc3484e8f91b22276474889c9d1b12dc2e64e8b8cd63a12744c0ff03853a1e2a0854300593a1612082f305093a0e2fa8e818a72171a73fc59d094d39f673e8aed0b6a2c0a73ec59f0b462bba253c46f094d) (ReplayFast.packedGroup 6 0x14dc2e650c590be1f3a861c05f109a3dfc7a08f812183003413950bf8112141c44c50bd81ba032a85dc5e70bc142e602780a2a16f105c24e90b588ea3f5c039457f8a3a15fc2eb8608a16703947ed50b180ba15dc4688ebd029942be17183e2a15b00dc06b84a300e542ae313869ea1530b8c3d1883507c5429e01b849708ea42967eb8070a147010c05150a181ee07e284fc0f70381427635d84fe9d13175c744509b8e621d9a84cc3490289425e0c88feea12b081c7d3509382b242461cb815ea11f08441a88144a11b06ac7f7504781e2076c0e04ff3883616148234fe78d563f9a333c1c1038a03fc2ed462f8c5e3fca330c6610cce1c3a845c5ed0eb5109e21384250e1d3a8604382e9075a3a82844cf4704e528c61a88a310f6e09c2835c35120d5421e2888488a10b14f42b15083917a22042e35081868a3fba83fc6d70ec941f60c88ff0a0f71474247507980e241de5658090a0eb0144077833b032204ba839c6ad0d4941c63708764a0df1884323506d8d521b34351506b81d205143dc8f411f9d41a603280caa0cf0d1c7cf50658c2a18f2831c0cf006201ba830c2eb1f01417e0648530a0bb17040db505b882611ca82cc6cf0195415e077815e9ff301947fc5055843e02443c987d6a0a713f42315051806207347d34fd385fa3f4a827c37106d21c3a757c2fd1d5d413628e85850919412e3d58794a0931edc13a50478a3a121a1c5c38b1f9d41163e081b49fc33e4c3d587b51fc201c2821c30f075d41062f58564a07f34ec32c8d42a07b1444243477b828e3aec3bd503b8a2214c20f9c1f30eb540e606f81f509f2028a81bc6d9019540d60158460a067129403b50318e221d6a817cf8b02213b4617086571da209ca816c14720571ec43d350298aee05327a8c8991ea1409e2aa8112a04b1eb43bd50238836123a810c5eb0eb5407e11f826aa03b147c20d8488a0371dfc40450198a22123a80bc7310ec90e2e3f3881f0715405617e82d78a3e032a169c2d70eae0b4a809c0f51e594046359875aa01f0bf4065487590ea232a806c7b11eb9402e10187970fb60872804cf9300ed401e7c9806ea00b037c27b80a4a007106c2314f75810e0b0c1198f749fc3044c2cb81469f8f3f1c3c64fd181ca08b27e3c80706093f160f781f10eb513f6210841f0e1d0b4602682d109fa02927e1c81510113ef6069803b05923da27ddc0e50a613ebe311802c9f1305ac7ae437d900e0c221bac3750e0e0df27bec2751ef33df423a438d8e860e3279dc05f1e753d3e06c8f4e9eeb0b7c7c44f6981063dd2474c05f11d13d9602f8f689e7f03447b248eb81123f12473c2e11f851dce0308772854b021c15248e585c60c2246ec0891f7523560448fd091a714342ff48d18a0a3de2467c5ed045923261028fe0918f08147de48c5840a3eba461c0831f8d01ce02d807280df016c037407580b601d2038c05b00e106ce04281b284e3017c13840938106024a153c087054d06d604281b4836f02140db447780c211da23ac06108e9023e041808e8977022425d447380c211ca23dc06108f511e6030847884ef017c13b427580be09d20a6c05d0299051e02e8146829301740a4414b80ba052a0a2c05d028912e604484b8897b022425e40918106024204ac08301290aae04382aa897f022425f42a9810e0aa2395c7110e5522f646e88ce90e72374439481991ba206244fc8dd113d1dde46a877691572354455487991aa21e23efc8d50fbd1eae46a87aa9133239479f477191ca1dc242ac8e5117920e64728854905b20e441648139072204a3fec8390ff91f4e41c87d2912f226444b48859132221243ac89910e921ae44c886a90c3226443048539132214a3e8c8990fa122de46488b690bf232442f485191922142450c8c911411dfe475877e916323ac4584837906e231a457c837115d224641b889090fb20dc43e4843906e210a447c88f118922b644788ac9043223c410488d9186223243dc8c310f5207e461881e8fb7230c3ed477591ce1dd241ec8e710791f7647387dc8df3234c37c48cb91a21be23bfc8cb0df1005e3bf80168ef71dec00b47778eee005a3bac775002d1dc63b880169f4f035402d8fa6a003016c10180d702ee00cc0e58fa69fff0bd43668ffd87de0afa7e7c05f1f9d3d76076805d1eb93fd61018ff48e9b1c443a64ed980a23b6274ec0691d391926389864886831c5c1a04e8b80ce3a2a142c0670509159638a8564891301a4244415d80ca05720afc06502bd0206031808082b701940ad415980ca0562323c7130c8d1936389864c8c971c4c325456b8e2a15aa2b3c7150acd158e38a85628ad31c542b4433f8e2e0cfa1a1c71706850cf638b833c891701a4245448d80d21232243c069090d3eae0c88faa9ff71ca47844eb98e2e3ae2759c4231d653a160338e849ff30bf47cd4ff78306087a0abc065032a055a7d3cfa700dd3d36032818d1e993fd604280eb039606ca7f9c62d00593fc60778fef80ca055a417c8e5105e0fa27f6c6ad0eb51e263c488d510060c227f5c2cd1fd3203c3fdc8c90ff53e1e06b8f869fcf18843524fb587a60b520fcc0650326055a0fbc1f90eb207da3a3c80506111cae3958746860f0b8c1834f7180ca065c0ab430781b20c1a3f7cf710fdd28c6106805f06a228c2247c069091d3e267c482a69f53)) (q (ReplayFast.packedGroup 6 0x5ac6aa522d8e6a48b2932c4c70d3d498e3b788fe9edb0d441768f6ca4c3018c0348cb4a4bf14fc304525d8462488291fc72f247d496e063802524a5496620b84b8a4af1dbc4c152558e623632825c0912096044a929c6b30d52133285ac015000a42d2928c03700e210f621e883d0f0d493e30a8638a49b0f4c207524b8d721d6a924c10b0ab944360b58deea14f104c853501ba0360cba4a1d10d224523ce479924912c616dc4a152498b4216944a248f391f623cc2ce88f89b1b01a4032853d0b1d35761d48ea69aa305b46284c6b82c631aa0bec17d030205ac0bb8d5082fb05f46ae81711a9505f60b2817d1b191ede13b87b70299491e05f924587aa08b2921c0c7017e1acc29852418e5a1d2291fc06900ce1b4c33b523d89e61d6a91dc3d91d2d48e61f792378792102a91ac5e90eb548ce0858fa5102221ac8cc5231a31e3e92917c06700ca0fe418f837ea45b01a4033861f0ce948ae39088751e4548a60338065244f0fcc1ba4f038a6a489c7818ef2a44f042c89052258d361a7433750af840e42ba911c2e12185488617088e88ee71dcc139521f857e0ae418f921d879a0f0290dc5e904014866209849308e5485e118921585de09ca909c5ed0ac5484602180db0101483e00f802500563a1c2b3520d8a3e1222905c4ed2413107426547f581d6073c0da47998e661d9a3cbc5d7038d06ce1d682c50f2e06cc00180110f311e5e3e487c70fea1e5c1528005011d481e1e78e96a40b170c0db479985be1e62901c05d04261e8a900c42b0e1d47fe0c68158a3fb17642c851fb85ce09da8fcc211029947de0f28138a3eb03c40e351f38a361a5c21584cc9d233a448f8c8b7110528be458880894230f2489246359012204c3bf88e30c6a1d124c8ca1123e226440858a2ea3e3041c08689e0942326a45088109159126e64dc867b136d47be18981af1e0d47b62e487bf8f7e07528f5c3c90eb547a636991e78e5e1d928f2c53d0e721c3a80cd01909610cce21a855d10d221b445088130c7a1bd41995193886a1bc630b86388ddf1bbc3789192a3c71ccc1f98768a3c315142ed91110b25477e21986810c71477621a91088aa71bcc2a9863ca3b71d5c3aa81fd03f6012c05251d98c3e191a8ebc67d0c2a18e426c91d590c2228a8e9c7390b11119e30b84670d19114e1ed86bb013e0b62221c44308a600b27efc01b1fbd474602780a8a39f323470984971c2947367048e170d16387a8e5c6170c76443688688a4a393202c19951c7885a159a8e2c44f0961470e8448072a38301fc14c51bf9c7234c41628e4aa37b0f74797c72f1e5d46ee1ee8766a373227c413433d87a20cf2828c20320a146de46591b590d6155a8d9c86b119546c6358875aa35f1aa435151ad9142203a8d5c30d020e0cc28d4c30d0661469e08181fea34b141c363888f0f453e3685f8f8ca3470f7420551a18c2e18ea8cfc617053e1a3a8cec4b70b8d466e2d68f1aa31b17948c64f198e4a3c628ccc5350b3615628cbc617053e12dc34951958a6e16b408591938ab24646198918f902621b28c6c53f0bc1462e14f84b71b8946262f98768a30f0a7c1d9868f230b22dc4145183914218e285bc503216d46066bf81cf1a6543ee38b90faa2ff15142f0517d806201c456588c2a2f71c7c189838506623f0c1aa517987aa45de1138408a2eb1d6420751738a8a180c2f151718e621da28b7cf49028945b602780a4848f091c124870ea2d71c3c12483c4a2d3443c1ed80a2a2cf140c20b847b1ed612fa8b2c507082e196c23d5163899a134c8b0c5e72235457e04485051131457617682151f01456e1dd81c0a2b308ec15b5157808e02028a7c065229d439e2a290e6a2ab185c31e51539d0a0a4a852d0a508e5454666d81731985453e034858aa29b147c3b24799858a1e62705c2e51c15452e02881348f33023c3cc89e2a29319ac1425147a00e1e528a2c6b10c8d409e0209026a2871a2c362514185ea032a89fc6ad0d411ea625085550f5201c289ec0e901da33123d4c7a9022544ee27d86b5014944e63ba878690930174424513780aa00b289ac6290e6e1c3a899c3d30d76027416c513185be0c043f789e2a25f0b7c11982c3054d44b6285865508e944ae07b815ea253147424651118a2e44427b6c2051eda052a893c3bb1ddd431604684df218a075a892c3eb063e0efa891c6150c75448629a85950ab1447e090833ea23b04a41ce833ea23715142ee413981e20702099c139003604ca88cc7090c8d445e29f8f2ca22b14fc2b151138d521d6a1d3c3a70e914446211848888cf18e444f88b488bb117400f8466a21f037c052510d90260cba885c5e50a7e1592884c865113a18e43798556a20f14fc2b451058e72164a881c53d0acd440645b8692a1ff1c24324864700aa107c22f50fd8a7a159287dc3d10eb543e61e8833ea1ef22c43fb50f588aa192a879cf1d1f4943c6310869ea1df179c26385daa1db17a487350eb9162216a874c73902a61632873c1bd0bb943962278eeaa1c7189401650e1810a0224863853721bf220443385589f5f18947d750dd8a7e176a86dc3cd0eb543660968340a1af048c2b250d58ff620a2869c10d03ad0ac615886a0a1a30c3c1d950cf84760ae2866c089010e2612865c7610781261630b869292eb25d43b78f171309432635a8ec4a18f) (ReplayFast.packedGroup 6 0x19dc0bb80d5006601a403380c51a220b468a381de818b1dd424880c7017e14c426a803f0cee05dc06a803300d201bc3c287870f821e4c0ef80c51a6a138416840c580d203141d583b71fea33c2062c0c500ce018c167829285a305dc06a803300d2019402c806f0f0a1e1c3d88f5b0f26077c6748d3f1a76347407488c71192129417382d11ef60d3c8af853b083248aa3bac0c7017e1244298803f00d213dc733403f80d2018c33b8ca5229e00fc65a41df83a2077a168c087046a1dd20efc0d1012100fe05f803f0b5216bc0ef82d1194e08b2168c06300d2019463781690206068c47d41df892200fc2a78025003201a40318555195e117c26a8c570b520194637816901d207242f782d1189600e448281df18ea082c0a387b30f2602440698c9e920b018c0348c4b020631fc10080d124bd077e031806917de077c3ad42d18922009400c84f708bd00fe031806900ca31bc0b4810300424a3464c8c4b007e31d40e181e903ba068c47b90fd11f100fe031806900ca31bc0b48103251a32646258bef017e006401f80a301421aec16884f9120a25840d790db1271241635d927312b206bc86d893685a3241c9398904807f018c034806518de05a4074820b028e1ecc7a28c991896040c0e48113008200fc6578c8905a2068c47b88f90bda43f2168c0bf05a2018c0348bef1f893266031806900ca31bc0748c9918ea082c8169288993300e4031806900ca31bc0748067191e00840e181c70392044c3d387ab0f621e548478147195602b41dd808f1cd63262946d10b1e2e4a2e4ad85b512b94a2601c81cf02254a1e3d587c4a4bf018c034806518de08140748067191e497c10f87d90f6a423c1ff8caaa4bf01a403181d1189602fc0348063004200640e481cb24be0282942c4d7012149be01c80d11b7d495e32392238e1215a28a7c06300d232d42ce85a31e2e25e2758c65905c20364861847b001e00549104e6b858a327a702c351118936163c2806e81270b240494ca1868a3d92630c23104e123ce4368813066d19de33b8c6111e6328269ec0d705c222644248785000601ba479c5f3229e23cc24880c7017e14c426a806700ca018c02c8021003234f424e92811b12394c7168db909c213dc06b82e1042639d46a3915f00620a4c3c8878501220cec03781c902c204ba69ec5f3229e23cc24880c7017e14c426a806900ce019402c80210032360c7278db31c4a399c06b821305c2138427b8e6b1a7a0224282915f00623cdc3c8878501220b2403781c91c0a058475848f3892201a4252849b11e6488c4b1860b1b0a066c6f852238b3a168c653c3a912f132869378c6180d2018c6538c610cee17cc8a78491194223cc0cd925700d2019403192849943124406380bf0a6201a4033806500c601646508cb518e232442848213197e125432c8cb109c213dc65d8c4f11a2034c9114c658932127c6574c6180d2018c6308c6309323192942cc6f18fe15cc3058962a4af018c2b8849912c6182c6414ca7994a329c24c8ca89ccf495c73284a51ccd495e2509256a50730ec2508c34a503125c24e849b1cd149fe11a88e8a4fb1d8c375527b85ce3dea93cc4e7099549de75388fea4eb1b6c855526d84223f2a92fcc75079a070291ec7dd100132ce65b8493196548be009847aa45b3e5c139504b804a006438a871308c539e6399922e98af009400c84630d6e117a33bcc571cf219dc79f923f12e53cfe237922c8cef39e478b897912b616bc33b8c5700ce018c6488cbf247e19644b946779cf23c5c4bc895b0b5e315c4768677092201a40338059004a006424e8e7108c6117c38984d50d6e49a4716923f12e613dc279846d1a8e00c491e875b1ca6066c82582e11be63cfc6eb4e71893a125c7344c579cf23c5c4bc806900c6315c738895b0b5e32d47329257894639ca738cc570922031c05f806924ae39c429885eb0ac614f492f4c579cf23c5c4bc8c5712b616bc78b897900d239cc91f867f12e5315e73c8f1712f2315c034845512de1a0473992579cf23c5c4bc85a3245b49544b14c578922031c05f85308cef315c03180690cee318262bd2771e2e495c031806718ae39e44bc8c650cb21a044b9922d12dd49863a2877f11ad495e031806518a239e4631857512c539e69368e7924ae4982935c02100321d6c87d83d5025d495e78b926b1cf23c5c0338063192249d432c923f24ad49d673c8063197d491e38487030b1d48f60108019026a04c491dc71724753db61768fca9cf348fc73c4d8d8e6a363273cd27524de124406380bf00d239e47b684a5094649e461d8e651bde14c4921819b248e48f293cc4a51e2e01a40328db302d60e8c47f867f11f93db678b926b00d239ca73cc497093a126c734849b093a49d49378491018e02fc61f8531248613cc73c8df30336491c3ad4e7989363c5c248849d018e02fc29884f71a8e033c2708e750a0602240338e2d1cf201946dc805902d6495c237865b1eda39ec3b18e62a4eb49d493bc49d0936362293ac0690cef36142528d828ce719dc3818672a4e717ac87e52718d763b12937c06924d149b678b926b8b6a16a42ce895d24aa2592934d269094a126c72c52699cae127472e51f7801e11ea825c021003207948fb83cb026d36fe0e8904a9a0349a46df81cf1a0149a60e881cb19e146c638991b0a4cf))) (q (q (ReplayFast.packedGroup 6 0x39861068ea09cbf034c7b443b781b20eda728c43323ad393e02f915c9c8703547fb4e27842642c26f8c21120d528c61768a309ba303ac94440938076024a6e7d2811ccd36fe10792049b6b1c548f24db181be44ea6c6c21121310a9617482a491cb036447248dd8a0e237246ac50311a9234e10a88d291a301844684d018bd23402492c5e5124935161ec911e83bf00e40ef4d3b87a24472693c2fb2291349606f916899f317a487348c3819e230a64dc3c91db90f2e18c83ca92271aac87843b585ea0ed2488c04b20710ea634c8ef6816b0bcc74940ab8d5202ac4888083010e022468f86b512720ea405a86e91a8a350c32b91e912e924460558911016a244c26a8083010e326c374850f1a4a348c26684231a3a19548f389749937244405a86b51936244c26a82b9057600ac26884cd0a361d543b2876b0e0a0eec2ee4c9b85ea0bdc3b540b38cb61dca055c911016a33e406f86b512261354052804b0086029c0e480ab000202cc0428089010e349c7218dc5193635bc0ee8de502ee01bc69bc78b0fb634d6306821e9a4f1354052804d008624e41494d01837a177a67cc91101be244c26a86b5014a007c679c50f099932ee042808721a1313606080c30572254601584cc816b24444a880b50d6a022404380831a3e037c04380890106347c0428dc51226135400080b3014e02940e481dd03c6010c6f28d6f193605dc7d340b592a21ad449c80b501820ae415d823b0eae02140448083189a33cc1dd840b01c20a4a626c0db052502d648889130d6a24e44a886b109aa003405a8089010632ec1d48d2719f208ec13582b91a86011c02a82f7189a34dc6a290ad0cae422267cc08301120ea46a1829300c633c46a286570a2625d433984ad0a6133c62908ce985ee032a65dc939122613540528043009a0a4a4a8c91112261ad426a8757010a020c0438519099a133c015801f0856108c2ec8951221e33ba4a8c085010624e415e82b901820bd417b80a5078233e46788ced0e0e196c33c8974929f1c1c1df4927849e0b32492c1bd17fd244e35889130d66253a489c6b30d6a020c04389130d52093c4a882cd21ee4332490c31f06ed247e0859198923b474c7a649118d52249c3588925219a22e4430808901061acc48e84dd0d6a244404388bb0ffa247c31b82cc923f1ac449286a9124e433445a889f0c2e1acc48e8639117222143aa8085011210b421b891f0ac614cc29f85cd124132be1f9879887970f2c1df479f8f3e000400790a499571c2c33a4ca78c421aac3244ca581ae1dca64fc41308ed32660ae90570355324606f80a699130b0c1834773a16a1dca63fc23523f531d639885450c061622637c6032235315e21b9154989746046e74a2395722d3c0868a22986b2e9c21b8b8a8f2f03fc3cb4c1181b6428a5ffc53f0bb9258638784fd0c5718ac0164959883640f249cc2411dd924be17683471ec9242607b8f98898b1ab431684c50d3d241e077835b212d240e11c828491fb166c2d085a7174123e647c895b0b3e255a47cc5ab0b32258a137c65b242900fe032803f04de23e424d849d1b7123e6032806318e2126463948f78bde08021dbc1d1076d23d62f585689193077405146778a6e155a236c1c922b511ae2ec81c2876b0ed41674419840a036442443a981060224689426f875209bc33b8165120a3c5c1d188fe875300fc3b780630cee040c032826f02ca23ec0d18491018e02fc298849b1ce213cc4828025003248fc4b98f3f08c610148d8426f8cee09bc0b4803f0aea241408184190922031c05f853108d6258c2da83a912c911ae9398f17251616a42d78978883323ec78b85b511fd09be33b80e9007e040c248806500c624244818c8103460814137846d08d6140c47e88f9028e32ec6c687b3119223dc3c98cb10862010447a81df09ce313a137c90900c619dc08189031902019c648803f0922031c05f8059197e125465888c9083232ec627841704de1354298490380c62fc40338c91120a19dc24880c7017e14c49218403080a32b4483875b06a20e4c1ce82270bd624bc481810d123524de27380a29213018c5f889050cee12440b0816319021014483c0c7017e14c49218e97045924160318067052d09be01c808301d208140ef80d10f2a1e443da8777113209bc0a24419818e02fc1a7c4f70a6103161098577028d00fe01f806924d200fc03480c51c9e129472840c5818a19dc01f841901d205940348067069e12947138f870f0a1ec484784031cc10d3e0b28403069d232601280190eeb138474f853ba216117a20cc06900ca36cc2528db4876f0b24047434f81ae01a403380651b66389472f82e124d9031601f8069018a37c403484a51bdd0b461028fa6818b0314102803f0cee0194034817701aa00cc24880c7017e14c426a8db5094636c403784f70f0e33a43c981de818b00fc33b817701aa00cc24880c7017e01a401085312486135406282d1069e1d6c2f785e709e6070c68083b7094610643ca81df1a7d10660bb80d50066401a1dbc0691a6a374480581de869f040c248806900ca1c4c3a8904b182230d45ff820101d207446df843512110b4606380bf0922490c298806909ee13e4941875a818b1dd424880c7017e14c426a803f0cee05dc06a803300d2031425182d11a7d03163ba8491018e02fc29884d5007e) (ReplayFast.packedGroup 6 0x4e8e0859190a7431c849cfc535236d4e762db8b52a7370fbc1e582b92733032417b9397a13618243b553958a8e49a29c9d31f1d0535161ce8d44a7231464267538f8a8e1c3a9c6cf45108d4e2e78785c8873f0e7c75353899102219c33b5387809e07fa3a4c5390bea3bca1ccc3990e914b5608592d4a2ef0e041ee9176a04b146426643158d7a1d92088c315204a04429c2c387134d4dc6085919aa5370f3c1f791b126e23c0694d8f00a6e30f3c9b85383861a0f3c197838107de45da949c48325254e06358929ea6ff17cc3b2537d8d6219329bdc5f326f31cc49955377870245e29bac22725cd4dce1d19178a6e307842055345896e22f44409344a6df14dc25b85a908624dba9a2d3451d194dbe2ab84d926db217c434536b8be64caa9b4c5370b914d9e0fd81ff01ba02929b2c5371d194d8e00e802b08bd4d860248292a6bf099c326535d8c0633e23f2c7e5223d4d6e2d585af0b6627229acc5b517394d5e22686468fcb16b42d88b6887c71f941f15355962a16a457a534f978214dc5d04e6b9cd62af456e85a9159939ae9a78e6b0b6a2aca9a7cab70b5e2b1a9a6caff0b5e2bba88fc9fb13a216a44f24f69a69e3da488f934ca6a74cfc1df534fa6aa4d4c9a75355971e2e842d18b4ca6a716642d78b54a6a3121c339534f96d2165c5da534d972a16745a9534b8ede24aa9a4c59f15694d162e381ad268926964d289a70b4e2b3a4d2c5b90b3e26929a3c99f0b422a2a9a2c5f326754af62dc859f0b6a271a1bfc53d24d106e61e792bd03720dfa9a1d3430b4e16ec5aa53439392168c4f4437f879e05641bf53418186182299fc325064e00b299ec2250402036c0d1533ba5364caa99cc3ef081127564f684b713a94cde1ee8768a66b00740525215a42a13fa780c3ef1e020f0c999c2f70ecd4cc638e871f16050dfe18f83f90e664c441bf532f8c1214843b3532d877e0ea4387532b87de1da2994c41d09994c9e1c2838913694c96114840aa64706b42e652d987d6284439c839125b1469e04591a690e722044398ef2a643107426845798af24c7e4398880a63b076c0e1531b9fde164a98cc21903a5436e35a90daa62f167c2da8b5aa62b179488a531388aa158a988c939077d3b7e1e28edf078126de1c28389136d4c3e38a86b30bd647aa986c5a3175d4c2e1868383065d4c0e406889f066a4c0c31e4efd861a041c1c18efd03ad3a3e7478744a613179429f856322161074983c05308c14c16312825b0c91476635891d8a5bb4b748aa5303885a040c2b453018e6e258295cc6b12571426684c82b8a5ff14e453e52fd863e0f1a8dad1b50de14bee29a92f9886a464c8dad1b511454b8621b92e8a59314d45d651818d624b22626cc4d25f2460429292e10db23f02970d18125c21daa97ccc4d25ef143c26752f5911e2132979c10b0ab142663129098a5e301542315109886e4422977c02705714a7606e80a0a4b71c4c8f54c4da53a0fbc359925b0d6a1d5c3b5894f0a361b6462680caa5db16c41995191a3221572975c8ad10994ba608692ad22a94aa695488a2a5cf0e8c20752e58c324b8e18687230efd4b861fd8fc0a1c71934324845921c54b7e186832ea5bb46b419b52db8b5e16ac51052d99272248296bc08b03b14b568c8891ea5a71cfc31d44dd89ba475431e52d187023a9a94ec3c925394b3e02680a8a59b0c341c2832ea40310a490052a7886e4a9a965c5990b562eba964d2b919e54b1e35e86eaa58b023426e52c38dfe1d6a960c24f011a0b3295fc3c9257b0c7c1f583c0a5771c142ee4f879f0e0ae295cc42b083a191a95bc04d01454ad606f82d8a5430c3495052b386a63f0c8d452b1a35a0cd2956c8a3114a204c43592ad06694abe13082d4a55b1bdc2ad52ab81be028a954c86b0ab94a9e62b91d509b94a9656692a38ede2b1a950c24b065d4a7e30f8648a53b0fbc73887690ba64a6e3838c9aa0970434825529987f21ccc3b45297979e16545db5295886e3b9a949c7350cdd4a4618f9134a51f0ee4387528d8846145c266494f929e1da2945c599146d4a262cc8bb2a5070f4c205528190fe4482936c5eb09c2143c2b185410a7e134a48ec91d0b1549a6398870ea4bf030c2694ae79f4a0cc41868ae6a4870f4c16d52158a1e134a902d1fb16c616ec4fa51fb8b6a16e44e551e587220dd28ebc8b5113e1bc28e9c0f1025d468e2da85a317654666014801f026914ae29580caa30300948c045538a8e00b2196c55d0aae0cb42a95181818e134a78ecf1d208545a643588a2a2bb1cbc33c514f849208ec3245149885a191a8a3c0f7038544ee46c880b10ca0cc437b85589e233a0c7889120a23f167c2da8b4aa23b152438751058a92055488251018c2a2f42878c6fb0eb5439e8808882a16b120c63a4c99993206a2858d0d1214b3c747ce50a3917a22d434950998476192a774c4351dd1425e2948ab6a11f14b48a05089861a22f2835c3852351412e40991a8a07322f445a502d8cfe2f2a805c10b021a263a803c82d07653fde2d485ab16d53fd62d485ab16e123ce479855c9f0f0bdc3754f7b84820bcc15f4f698b5216ac2ca8b5c9e7f1dbc4f24ef78b3e2772776c76f135d3b7610b91a29d431c4c3ad4e97874608b2749c5ab0b2a2b42738c75b0df61da2735c5a90b562af2733c5ab0b5a26ba0d9c2e30365)) (q (ReplayFast.packedGroup 6 0x26a24f5c59f13d524963b7892493d716e44f549778b3e2e42492c3191e2e4a6c1e7811112fe1c549888adf07de3c040de9207122a3cbc5e18b890e621ccc5eb84b7176e2c6430c8341861a4f2218cc3410e0e39c418c8977122b0f3c1f789248633422408885ed1ce20d0418f870706161c341e793d906320fbc9958d452136181c78f8eb9264e15a42168b97049e24549f44b97a7ba0cba18cd3d91ce20d0418c8707079e248c5cb508986820f3c78b8e7112f21c1c8444e718ede39c478b898706821c1c1e79089a7b22e5e1f7932b172e351280dc76f15c53b5612792b122a93ae61e783ef1e02076c2054e718ede185c1a087071e2e0f3c0888e7127b20fbc780932b213606b42f986070d7a3ae476a8f078d1a47c42e54ed58e0e4cac30383ef21360f3c25b930f12a64fa275cc96b27d139c61a093d90e0e35161f7932f265525ce8738e8c868304441a085ed079e0fbc64d83bf27320ae401189730816076c2b249738e0a24964b987668c571cd438786290c5518d638f86348af7167c2d58a7c862b17cc18a43cb913e203419b832f02061bd49e28568868306f41e783c10e2a14fc492876122d5098e12c8263005906e617e82f90ce5044694d83cf022215ec75c8bcd17360d0456b8f01035a06f45de83cb03722c3a1e5c53707de0f3c38f830d1e5e2f2c30c88bd268a22045c085c90bde1acc2f98e7086834a6c5e683cf0e2e0c6478083ef1a8a06b40de83cb13ea2ef49cd85b30a6e08ec1a081030ab2218c7879365240e2e0275cc76f0af506e696c81b892e71b5c9f4457b82223c5c94d83cf179e2e8c5ec857b15be3c041f781ad037a2f0c29b89731102219c9b889fd22f23cbc1c98bd716321864391908892e7284c9b4937b176d15ee94d8f17179e0f3c18c8f0107de35140d681bd079627f45e1939b0b5a14dc11d8eb906820e3c0818b1923364c7c4318bb71e1e1cc49b5936882230f3c088873126ba406c2bd91011e020fbc995909b035a17cc3038ed525b225cc54a8a51151a297c30b85370e3e3c1a4b9c97312ee4fa24b9c61727d23cbc4918969126225cc12785370e3e0c3433d8f4322453c1e1868f06a203044480d8731079e256c880457b82224d7480d87311e2e0f3c5ea8a9717824d3c1f78f01265615ec0d685f315ba4b642e4824f162a2204186880d065e46d61c08406a0371dbc08891b51daa3c5c1f7901b14a64d745478731079e3c0499581ad0be64da4440886726e2267c9f8c3a3080d406e8da811107de406c29b8f171daa1cc41e78f0126564b6484d81ad0be6181c2e48881101a4fc4127840707020cbc186893327d14fc649593e8a0373c5c9ae896b0e620f3c80d53bb8da61baa76ad35d1da94e26376863aa707181c3b2537784c60d028dac76f2369475e8eb93c2a36b04443988f17079e2574880c3ef20374cac5cbc7670c0e4fa22bdc3190e2e3c041f7932b035a1d9c1e585f30d7a4cb414d8533278647c42e44111879e3c040de81b9022215ec5cb9331262244045d98a89159e2c0c5d58617049e0c341c285372035440698881b902222e5c998857b07de166429a9377236a2c4c31a8f2f220146d61f781110af62e5c98893770a6a16640dc93310c2e18d47978b110cf646d49d4843515f214a45774635861a0e143bf91b70c6a235c19786370e894dde29a859915b63cbc56c867b236a4ea421a909715812e5e2bd83cf1e0206f408881b907de3c5c5ea8a97176a4d3c58a86170e4a4c4456e824f061a232c3bf886b1012247c197937713f515ee1e78f01037a04440dc8f17173e2e845408b8f172e2bfc30b93310a724c44563824f08730c341c2901a822306e41e78f01037a06b41f78f1703921dbc21c9311022215ec5d68bbb15162c2429b8617049e4ed41868f2f13de2ee48bc87230702406a2bdc3cf1e0206f40d6857b153e2f2458e824f14264ed44408a01101a4e0a2bdc5350b2a185c2bd85f514264e244408437086a4f3457d89298a522bd22bdc535161a1c9418691b7086e10d45bf852916c110e63b78b9517522e6458086170a72284c9dd888122f24f341ce92a482871af4347411195a22b54496892915c62aac74985350bea284c30b8725263e4e242bd8881085e10e40a18867117a04448905311879e3c040de8ed587de0c641e5939b04763b520dcc3ef079e1ccc0dc839326214fbe9979298a7db16cc2cc89e8a40f1acc903531f8e4a050498f53bb972a2e644f288fd27754e2e9c58808a7d71c9418688caa7d31b649f3d32501954f9625b93c8a7c70c341c192d4a2d345a462b4fc39f860cc29b6d36d09bd4f8629c857aa7bf21ac33b53dda35a45529edc43727b515ee2bd85c8a7b710d45a353c98e4a14e49e447838f06226a9ecc3cf037a3c029ebd1b30ab54bb608592eca6230c7c9888920a7ab1dfc44d91a0a7a710d48db53d1861a0e0c0858330a79f14cc98153cd861a1c9445e53cb90a6228a9e4cf051d054f1e2f69084a78b10b431e53c38c2e1a3a8b5d16b1dbd4f0616687fd11494efe12791caa77b202c3de53bb82821c9429c931f8bea284c2bdd31f0af54ee628c86088a57148c29553b7a3e21a329dac30d070646529c4d38926d14ece12793b18cfa448a9d7c24f25bd4eb627e846090e714e42fa887314254eae213848ea75310dc8da53a7885a45129d2c04b0269) (q (ReplayFast.packedGroup 6 0x3bc2011c73112ca1bec03380630032008c4828391074624cc47f81410526256c2f683d50eb61ad449d495b91fe00fc05f806500420064486812f045a08640838d4a928b018c03382930032008c375945f12771ac41354931889e4512491c76f007d23ee398806900ca151449d403f807e24c402cc391245100fe034806700c623b401f8945120a12c4149842d1e2e25e402c896307460e6c47d892312d216cc92a895a92d30c34125805912c601a41978c7524aa20444b493df12b524ee301859291db019c0318381052d11c6187877e80b3019c031829700b20e8c1c888fb028224c21a6c5e50bb501662b68f1712f201a4033806500c601646d988f90b4e23ec1a68381034e04a44918385244d0d3678b897900d2019402c8db30b4e23ec0328069074636aa02cc905074624141cd8f1712f223ec2d3806300ca15b46a68905069a499c00c8021025e07244918c711b1e03546f68381007e23b402c8391126224ec10382ed04421f643ea8f931f2e2264039847128a524ee78b897900ca45ec6d783ef12750d36032806318e223ec1c0803f11da031c05f8403045a0e6c1c88daf124624c46d3834d05da035c7de8d55021600cc4ad807322163e4c3048db70a12393a7dec1c9042e040c0f5818919d61ef47de91c8a44f489c4984d4d8ada3c5c4bc806700ca5184a318d9b28ca35346ce88f90252248c1c2945aa8cb518ca30806500c6040c0d354638746518603280671e2e25e447d85a71b3944e689c80729f870c347e18356a8bf1ad4375545d81460b6aa2dd22912610ac635782b0a8b315b447c895d0b2a25e21dbc039076d515e0b194569c671aa4719472d813e1cb2844c3d121114a6e2f4929aa1af17b486b542b8d624d7a87ac6b721e9024e0698092a6f717a49bd51ff8d7250aa8d2c0ef23fd3f860b48fe0a15302248d24f6780ba3d9a79dc20721510a861508f3a9e9f0b847a74f798cb63de41375457840a4002a2ac7e70f1601bca29c00504e5011e0238f20a8a318a4243544f808a0202a26c72f0dce1d9aa25c647260a110aa24c10d1f49511e1eb875aa88b014c22f431d82be0c7419f544381ca3e6a793cf271df63e92a20c76705ee24941e180fd038540de36b9036898313042ed487f8a6e04242ac887f1e4d50fe203943d87ea032a99cc3c9267150ee04c82da8cf31a8405a8678a81f373c658940f197d50e6190940ca86f1c14383810088b31ac422c935e81b7036c05254358c46112432341b381a606caa19c64d0c92188c22f4c6982ee058c63454318d62116c9af542f8f861e1a9aac6690e1d2bae5759354a85b14fc2a181c6a857189412e8648a29f453c15f542987b63a8635885ef1d41509e10081fd01e2452aa12c323038d4e3e82f82bea68f18946ff4c7d8e724e3a165c29f059531ae9a38a9698bb05f463e8c6b18b9508e517868ea843204c4718744a23b11242a085689c671b2c3504e2f8e6a44726ffc6b10c9137de7178df70592346a6fdcd091c6634a41638dfe9a13342416182c91a41342668482c51bf54dee0dd937aa6a34d3c9a8541f853e0ebaa0ec23b0579506e07b8feea0bf030482f5419883a00b258fcb1f164616bc5974b1f8b562c7a933cded1abe499c631500181d2051a4dec5ab137937b66408c7102ee363a640c16302ca32026e9cded196239346c090011ba5505e5718a52a82b1a2c15344298852132a9a6c06501f6154c0af4aeba69a16d457554138a3a1222a08c6210d62244c352823b2815503e24a8cb49aff17a46bf534382a2068a6bfc54d037635fc964d0250bc135fe2f493d90bba13340dd8eb492df25bc9648b9895d72bac57785ab15e932b66568d7ea57b4af49a14b1f8b6a2c7a571caaf053e2b8aa06c7392239502e35286d1056d29ae53785ab14d5501618d831d00590c861909404a00b013c802540994e62a5c2d48a86a80f15149ec5405864600b2a01c5130a615006a0089c50b722d32a00c5b30b5627229cec5310a2a1baa69ec05f1a791f963f2911f273a2e825d5c8d910ca155c33b853517554ffe39c854906461c3a9fec5ed1d0e00b408e856486f71ce41bd53fb8e1a0dda9aad355160132b66d7816519594fe6194870e8f3f01843cf53f781e603d438753f58d5e1d6a9f9c32306ed1cb62f7909c87331cb41cc53d98bd2176a9eac30f061a2b929e2c0f90b1d398611a8e60a73702640fe537b8a9a17729b8c7ed0fa94dae1f680caa6cb0f6c9a2c09905b14cce00c802500c601a423284b08b374d1499985b10b362d724eec5af0b76277253eca7d0b3216cc4cd4a7d94fa169c4cc535d89ca1d6a9a7c7350ce14d165ca89e50b4a2d4a999c9d10b2e27ba98fca871516166c4cf53119fde163a97fc42d0de14b6630b91dea56344ac0fd529b837a1782903c7050ac547c654e824f15c1466e20d848aa2d7185c3465101852e455c148494b807e252a873c8d90e8942261cd840e9d1b10dc746433382160cca75cc617049e0c349ea4e8d886a2d22738c24f172d2a9e1fd86d90ecd25ce29b92fe92df14dc29c8b94924b0fec99983be922b17b42b2431993ea169c5d7411186324a6c4928bcd12de0f3c08887151e020fbc90389151e5e06b40de8b810e0e1cc45e58bbd096e0efc5d78619053614e44b949b7a3e23a32492d29b1e2e0c64492876f17b126a64db8aa7070e) (ReplayFast.packedGroup 6 0x2fd60b08491044a01fc5fa803300ea1e3440385272a52040c3a781a3183601940658c310dd6239417e8c32aa531d4ca875525821a2912a8bc7170e221c5473587132812093c7fbcba31fee2f3aa8ac5af2a29543e11592e6969f2d8c7fb8b4e844b543ca8b873d044949ae37d86ff24d554562da8b9a844b1c4438a82250932129424f87e52a2a1d4ca9292e72a221bec3a9874f0dfe064c0cf858d0dd63abc20355278e261c548015525aa221d3c5f68bef0a223a94a8580caaa2b1c4c38a807b17da14b422e422582061c4438a871716a62af4086810b144e2744a8a87510ea6089406f8200a4d7144c9355515aa225452a8bd50f2a2e14bca91d5110a4e032aa90c9af049e27f2a8fca3302162852a8ecfef2a37009c14255198db21baaa8bd511018254563a79513a06e1baaa88c6fb0dfe0194034858eaa1f040c38887150e2e1cf45688b95021604344f78a392a2201fc113950eaa231c4438a8f68aa1f534c0d581a3072e44aaa86c9ff02162b8236ac6d52885542e36a86ea97ff01045ff43e385da0d441f182749e0f12dc7835509861e541e14f83b2aa0b0e6c20343bd877a3a24996508b8e2a0f6c845550387a654061f98406a9ff0fbc20354fd87ba0eba8ddc6bd2375477e36d866ea06b007481a49f193e23fec4fd49f1a9ea27d49dd86a913f2185c35989d729f626743698f2f23d200fca7e882710520fbc44f88b71382477c8cb89c913e21814297943ca9fb0f7465783ef136a2704189941ea9f71ad49dd54f984c21ae432454f781c208b2989c5eb262550e6a1c802ca9eb1ac49dd4d01898e3402a79c72f0db619c291ec3212601383e2a2842885cf0bac17382df1c1d0c0606b82df046600d41618301247a094a7e3cfc71f6153c61f98799081a08ac81b54ef8a7a1ce40a9858ea9db1c542f2875aa9d71d543ac82d8a8c717b4a3140db8086036aa74c04d221d539e29e90e88f0714dc30b84370c7212dc3c154e580a6158aa71c539233953860288ed9025e06fc1e04e338c4e38caa6fc6b70c995376273804b221d536e07880f50bb953662f68568a9af0d1ca6754d585ee510aa69c7530ea207eaa68c40d299a3aa2a67c2ed04e953361ea8406a7f71c149fd4f7d8cb20bb47be40b38a1602caa65c57528ad10f601b841509ae10f4a64c0cf00e539de17b82be9cdf14442464e6da87a1da2715c5eb0ad538a621986389c47388c7148e6d0cb639da711ce6f1c4619547154e6f8cb2195c73743f181c6032c1f8840ca98f1f6c40254c5804e04baa61c031011d53060768146a97f140c44c54bd87aa07f2a5dc3bb0ccd52e61c8840ca413146490454b7858a0b7c18054b588421182a59c2471ddd52c62548958a95f00c403854ad81f6057a994c50f26515296046899e9aa3006ca524c6986260ec20bcc1791aa1246e48d8c6918b5354610b817d1aa23172a55c055005a1124a3b54a986da0d84206513184660b0c89854a7999e33247ba8ccca94b00a423054a3805600a419484fc82db058c0b68cd0a9430b7c184549f89ee3042a4ec0f702b13b4e0228ed2a937011409a54998a2e108c24754978cae485c3f588af0d05525686184752927003ca48c01511d1523e20e9024a5eb4bd4361548d8d621baa478c6ab11e1522e28686c8a9130f4c2034fb58d6a3ed2a43c3d327e1521626390ba82b703bc0ad548387924dac2035481821a46a2a3fc5e518dd51f61c88296a8f70bec4815479844e0f54973547780aa09aaa3ac27f019551cea02802d02320cfaa38c4ad052d51be094856688571c242ee85e108564092a36c519099551ae38687070b1951a6096910aa63f4c7c4ce85ab1331519e5438a970b5a267a98fc5b90b662a0253eca7d263d51962fc81b50f86222aa31ce870ac5518614d90428d9f143c367869ea8b71d642b254538a92163aa17c3c92886102a9efc05528314d2e30194069e273c4c2e44ca585c2329293bd0b324d714442c4526381ca3dba00bc84f002d3efe02d8fbea44f00cc07581cb01aa06d4a178070a393084c2b99000a313142490c41158f663d1408a517b81c6018c7ed50cb85e6032a83cc503082e11ca814c4a91fe53ef6075820303693bc625084d720f137be15d82b704921a7a6dbc60b0412390a3d4c0330f5136b6200875a9a9f084c8144bff8826124c2aa843a928b037c28784e70146007c265491b82ee05ac6a748f18c421a82477c3932451183636686ea80b31b3435040238bca2ffa00cc0190702008c02c92291235016600c802311de0e041c38ea71255008e1c0802311e201641c1927680b33a9c4994023870248a200cc03f00323c5c3b7896480333c5c01f802300b200640a092628047167c2d088fe803301946d68023003218346db401980b201946098def007e031c30489450ede00624a2d10b0bca25149354def807e3c5c9a54daf9b5e3e926f6d1a91b5f463c8904dab87ba46226c7c0d700e52516374894480b3016478b803f0ede24ca306c03f0c1a1da4201806900ca363c2bb8dee9b4f1e2c0384d4d9d76051a4bccefb03a525a63838705037a43b41e790ca804700fc3b7802291e30e141c488f092c71a6c266495b835e284a011c0230e4e24aa011c73100461c9c399893312b600664b2945912ba0194010801911fe04d40a0810b1aa9256e1d1890480471c9c011493b8bda))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec40378cc9005e08e401b802d09fa3352ad5ccd106c2330aad4c76319a548be284917b19b931866308ccb02ea48bc425884f1d761e3c0a4814b000602b4108821300de334c66e8c4305f245ea917cc61199605d49178c4301ae126c7d887850f6205240a58013017211ca917d22f0a1614246708cdd05f645ea917d21919aa01242578cdf093241e42398cd908221dd2630c17505c20d2c9178c6119c21f9c7ad8ebb0f0a05240a58003015a0844109806f19a6337462182fd22f548be172850b0cb60d2c13a87e70fd63aec427922f0291569e2ba8cdaab4b0b8c66955a399960bec06555a185ee146c34d84cd099e00ac2e982bf21b60ae2acfc2c30609567632a8cd52a96125489692eb0d05566e32a868b22ce56662b88cdaab2f4eac66b527f810e49faacac0870112333466c850f2281564613a8f651eb600046c2558d99be563466f865b0a160a3466d8cd10e861a144548f571eb65642ac9c65b0a163dfc7cb959188ea0054137558f99aa4ca62709328ab1b126466d558b8bb23b5a460c0ad0cae49ec3f588371dbe1a243458cd911823b5aac3c65705c208bc0068005046a333417a82b9057e0b041dd8305198a200c7c980731886561c66e850d041e0ed2ac3c2f522f53b7e32b82e10d810ee632b82e1076a021c042800d199a3314768827307760bd416087eb057620dc34486c2876b0b8402f88e90f46497479b822f046a223c66482c1199a1b0c1da91271dde1a241dc8edeaacf195c8e19566918302e446080e5198e080c10495869183108c28b80690cae1af41708bf72282333411a927b1da21f9c3f58f5b05863aec41b878519921b0c344928d09c233548568c43095a3a74146915711823b042b6854519a2058466180470696039c0a45589842a0834ac3ccdd0bb23312ac2c7eb106e1b1a8e1c001001a470aac1c0ad0422330c2c2949d02c2064cac0c07718853f2e66191511f9555fe1e788f6aafb1ffcabdc8550d8d3f36426878d1f9a44b2abcccdb0932337aabbc1972aeb310cab9c49b19b555c6ab88cc702ae03dc662820d0806334aab8c203198a54d61d1941a9183338407184ad1d3a1444751856d0b0a193c66e8cdb0a1a54d466982f1042a1b1c460888d0bfa182c2988cc71ff649cc0c987e4aa6b3384071851100ca450466682eb1d3a161466e850d19b63a8c3278583095a3b045fb8cdf01960be46659351046a189c13987eb106e1b0c3458cd922c64a3407b84e1008e3354664849f292f552ca4b54679d4e1f924f1c65b0826142c23d425384660b0c12989e321e743cc7d1540186da3a148ef8f7aa6b70f6c04c8200a3b71acc8ed531f81963e46289907e9b2b038c14c47e58fca352ea00935b0b7654d2673c5b30b722e6a671c9030531293e0b9817f0306352a503c0d51f21280e50182c70586339a501cce3058a36524ccd31f28cd265e2c3870e9317262c4cb8a070216280a4cbc1070212293a4c5c999131604344cb556f97aa16b45d4556d882644b28bec0cf22f955ae0258136aad3014c09b556785de1e6aab2c7110e2a149c7b45527809e549a8a1c2eb2285558e2e881c4aac32a9452f824f161d557e06f84f92805437e29b90df0b8d557607e81c0a413038ca274c5d8aaa124c4e245cf8d521b44375417d835e3c520bcd0fb07aa04ca0b3c17d18ba05e4629816718cd13a627485cf2411556e0158462aab312a43235557a7020a1414944398e3e10e2848c1ab2122068aaaac281052d554e29a85990ab1554629b81090ab144e602d9138a76f12dc9db85c69ac70b1c1628d629d371aec74d554f8e0e1c2c3374fe9811a137a65cc619192f14e49714c879fd20b2a624c6591971311664b8c87188a0b0c6244c87858a0b1c6434cab8e0e32aaaa6c2c3199d552e664863719a955260e6821e86ef1cdc14086750e160ddaaa3c3c907853f564118fa291a323447ea8dbe992f311c64282c9192d477e397862723bd55162a285e2a1c71adc8715543805600a419455418d6e191aa9fc5ed2a7b0f548d852238bd6115491190f4a7cf0f6c9f3553b8c4a097487a55398c06405aa91c4370de12b2e303943c91872b2c461511fa23e2b32a89c0e122ad5446261869ea8fb427c2c653118ede2a928eacf490291447e21b8ac29ccf137c8ea863e985b1bd419749e99eae21da4abd2f508f123e64f889f6844b23e44ab82250aaa399c0858c2d0b5627a43a7951126b614bca894c2d8e221c544f78c2d223d3f7e03a8f3f9fae41e2616cc390a5e1c4c37d87150e9e1bfc61685290dd6548c3d08fdf05f651f49884e678e221c5c7338add0e2e1c4473385b3134d255e4ab82251e7e05eca9c4f3faa7623e438887151e7d54ee4ab871511f2277c0bd82252a731d3c60d86eb0db2510a4abc7152a22255aa9bc2fd28853d0e7a18638aa6b16d44ef5533969a04345105531813a0b6aa97c87b2a5b16f43b785beaa5712c4a94c0df09ee42e2a91c4a9187149ae30a92e29be308448004c27821a289a47cc22511f2309a619c60720fd309e38a87111ed254a43a98c2725cd30b6a88926b0195309e0b0874f17ea54ac375819305ee0bec17e8c15185a309c6f88c3297eb544437d86ff24ee032a47cc2252a5201fc2938bf52a561c4438a80cb2a4623e44b2552b82c21d3c37582f705f60bf46168c27052e30cc6f881951829) (ReplayFast.packedGroup 6 0xbdc3dc8ccd1e8231fa129c175198e330c10282529efb05d4663816f19b53b7e038800708e90bbe177956699d3091c15f4cab8c4e1a6c3384c61857e134c1d5905c92c3454462148c18946127466a8cd70cd63a92457c18519b522a606c80d7198e05d4621482f85ca0c22410cf5d0f7220841c68cda903b223442547ef894a336a1bec50d199e0b9406c837d24051f766218cd305c603543ee8cc9006a3f1c16082c3199a09047458e850572335c327869b216e33623eec217050e1032234c0690196450417c8ccd1996333c0438235202a035c460922086f7147c24743038606193c74282d785ae3332181cccf093a105c05d8475109e1e3c23480af17ee0b7c85b8077199a00bc01a82411d0a33243348663050e33440b88cc328024d3494742d785be333a152ccd5082656720baccdb06f60a24664817519ae0a2c66892eb19a60a94a688cc2854b0d242ba8c61199d05d666781750a220dec1448cc925d6334c17180e100c6032c865827d199a42841618233198a0c0c3f782a482eb0dec9758cd31986084416b8ce105e20a2c0ba8cd1103a0d24417417586f64bac6698cdf051633441a48cdb02ea0e3216bc37b01c2018c17d82d68f6f0a2c668437b99b61edc6658cdf01c2018c1bd8cd5093e14543ee8cd7082622a4666914105ee334c859906919ba330c28483511ef922a66658cdf0fba335c32c87b706f6335424f806328860bf46698ccf2b9622a493d8cc30fd6213c64f856d02ba52741a28f9f198922a61a88fcf0fd6213c2ba8c9e8fbb12b466587b719d2333411a8cdf06f60384454915701023324aa5801f005e4834327927b0fc61f74aa682549153332c45487b686f7337c3d0819f19a21d0c665819319860d2c03f8ea7115e335c32c84990aea2dbc57a8b5d19560dea457c7b70f42332c454cce9199a572c66747b79996337c0318bf719c2195c454804919b61e840b08193033e01fc6618cd106961edcad884990fce335c75d8ea512b2144420d873526a215b4384870b0292039c4b047b799be22a466d87a1033e33443a18ccb19c2195c3db8cc9242e1fac45786848f6f336c66f8ccb19c2195c17787b69153337c6658ce10cae0bbc66a8cdb093e525c3dbc28d199e33443a1868511523d6c42a94d704e61edc66995870d123b7aa4bd4971991572e11a82e119be05840c9819f198633441a582710fce207c1c652eb8516334417c80e100c6337cae580cb19ae14540318ce10caa42cc2878cdd19b633643a184990ae241e49758684ab97018c07082f91fb94126824814a99d3147c070806319d1405632c865719ae405467047b7815e0334031927b04ea09cc666823119920a3466883470696334c66191411ff21444670958d19ad09de108805d06a21edc7c08f8f1f2e004413b47b7801600343db55c9810e08d49104e3399c2142c286850719ae337466c8e330c063b5aae3c205040e330c1b68cd2ab87570cae2c0e31885570e3358cd719be033401a849d00e61e344038ccf2b3f0b7cacf55c18ec63372adfc16102d63fbc661558185be0b0c7e3510585f22fdc01380fd220a1c3ca068735050944160738029004e04ec2b682f900ce198c142834506ba3344adf81491d761e2cac087632209560628f84890196124403e80cd2b0156fe661817519b556e67ab87b12b720d141b6835d198633440b8814aab733a2c7428cd70c9e55cc23c55b7894a035c3c28077030656d60728cc6909b1a2415f42538ada0bbc071884d19ae144412995b12b67195c66f425380c61f8c3f38f830fba3aec0a5814706960d4400180ed19a2334c1469141199233341298cceab630bbc90b827519920d2c6a6c28d19a121362b68d4d01c60bbc32d884d22ca278c66c8cd50a1e568e2708530909b212c4268ebb1e82051c7bcc01104e5353624884ad095e335c66a84130a16278c7bc884b002235321f2c34507560fe41f28cd2a26f0eac811c1c903813f5e10382e311313b3e10b806b070206aa373cfd700ed0dc604382e91f010a0e0328161068a14041b88c4319b656dc1418cd70a1656d4ad18ce0850701940a983712b6e310c058850102c20d1414194992046336466a8cdf0a0e3eb40658ce10f0a0bec17b8f5b19963f3c666428380ca0dc4ad88cdb188602c40b083451d9e3384283850d19b2337437390b30506332a767c64f29aa19ac6668ccb19be31fc25295b28dcf09b41a2816102a656e466e806b2b7e335ca4c90290dce1cdc66a86712b6244dc3858eceab7f01ac0b083452b62019407295b519b51b9e0a9850100ca5264adb86e7019556e605880bb0a1a14246708cd7084652647598e9d0c9e19ac2548c431996337c66a8fad1e8e09d2848c2e1199d0dc60a98bf703264244669836906e256e466b95bd8a1656ee91782fd19c156e62138e9cab6f039407195b183560d7c669909182a6053cad880e3212156c60a9806502c20d14058850119b62fdcad88c4303560d841b2835b199656d466b93ab084e193c81e84a919aa337c7d687851eb6533aadac0b10176140424d850b19c2032c17b8ccd046a09c4ad9cf4700ed56c60328501032e0fc289bc153068a336c1af836d199644dc0d580e31ff233842858cd72b5f108c74e513780ca058405885010326310c01b84a100e21e147ad8fcf199a03948a044fd89fa44daad6c06717ee)) (q (ReplayFast.packedGroup 6 0x86c16b8ccd0a02030c0cb8cd302aa332c07b8cc5015e14447fc851319ae338466e865b041e49fa10dc15501ee03ec1f485130a1e178c10d8c4301ae333a10dccc50a1e33642898cdd0b861444670817503ee19cc0ba8cc71996144466b865b1476086c5df42d781ee3314811850f01ee331404280af0a020554665805f017a1f1c3d2885905ae039c0138cd9097e0afc1d58dbf18fd12fe66c8ce10a020214057805f0f4a21643d1888f0d1212fc2e18cdd0a3a335c32d86c2897f140425f84170a22335a16bc50101ce009c28f85210a36335c66e8cd90b8636fc20b884c832f0554665805f01ee331404280f9015e039c01383dd041a065c1f488050f8e0b5c280851f0a42146c3d28cd719ba336442c85c31b7e105c1d6876d097d0b5e40287c7032e0fa407b8cc507ba055466580fb01f2009c5fb86990c9e198466b88d305ae3332469c20d015e039c0148235075a49fc93d81b70a061f8c2e08cd91f06134c34482aa85af1b6c16b46998052065c65083e901ee3314057820d02aa332c07c80fb0042032c469880510660f74013869905ae33341d683e68d33017c5fb86890eba1c3c34c89969943065c1f480f7198a0214057820d02aa332c02f802901f203ec01080cb11a61e9442c88050f8e0f74073802717ee33746508cd90b8636fc1d68ccd05ae1a64344870f097e105c66b858706f532866628ca11cc3134c26685e70bb9328602f86890d36265e7308ccc91a72fdc4698cdd0a12141466b8cd911830dec460899691a7208466b88d30a063362469c52d0d9a4092410c58506f520160cb80af07d2201440ec309199d1fce34b875d0e1d0fa601080cd1f35065e07b8cc502aa332c0108ce1032e033406585110a26143c66b8cdd19b2170cacc83e88edb1a2416b8ccc87d3459440e88d2832f338407b8cc5041a0554665805f010a02bc3b6879d017a3e044468f7f032e15b41f48cd70cb6524423d43e98ada03dc66280290042161466e88d30b82170c66c90870a5616420cbc0f7198a0214057820d02aa332c02f879d0f46223c0cb8cdd2b6602bca45868907d1065e0aa8ccb01ee3314042820d0f3a00a483d8cd70cb6065c4978cd0832f0554665865b00be03dc6628085015e08347c08f931efe1fcc0ae8161032e55dc76f8c428fe70554665865b01ee331404280af041a32823cec0f901ee1434285850719ba335c66c8edb29311db6397876c87d303dc662820d07ba0554665805f01f202bc01383e88edb193c67080f7198a08341ee81551996017c07d80f9015e009c5fb870f0c4e0fa616b8ccd046a0eb41f482ab0d16336493f866581f203dc01480210a02143428584cd19ba335c2958edb20790fa604280af01ce1fcc7c187c70f3a06dc28585070b82335c76b8cd885af0afc90e82b882ab0b5c1b683730042055406680cb0a2a144c3b6415581ee331416b834506da334c0aa8cd707d23384010944329510fa6030820d010a02bc28587a3106a083405783e882ab0b5c1b680f901f62fdc1b9870f02aa00a4332837b091e14743b642d781f603e40138bf7050a0b5c66b84758cca19b438742d797ee03ec07c8027050a198c670864f01ee331405782d7104211d46215023841e31fe2898cdc88eb142c07380270a1e144c66c8cdd19be105c2e1849d08ea566c4238ccd0f86215c6df884d897e0eac426482199c2142c030808502ea331c667820301b21e8c3bcc807105d0b5e01080cb2b8a008406580cd17ee03ec07c8027050a198c670850b0c9e03dc6628085015e0b5cab9877885af008406582032b6902be16e82d718fe33840139023015e1b2c14243c7ab4e051a0a6d5a7029905b60b6828b18850c8e07280e3198e310c0b5849d00ed02be191834518fe33841e38cd705ae408c05b80af01ce2fdc66782df05c63334669869906da0dbc1ae870f1986334407f8cc5220a310c0ba8cc719be05b4410510582e2051475d878b20bb55cc03b43c7a0464174191913d19a60db41e38cc3005219ac1bd8549220a040289ec32305ae408c0148bf705e20ba46708ccd0cd61a64a06837aa14300840718fdca0bb408c0138d27078d0b5e16b83c798fe338216bc51505ba009c1e382bf05ad0f1e16e8021204600a400d802717ee4cfc1e38663050a0fe4468d5a5199d198e3319354878f00a4010801b267e0eac81182dd01ce009c07d854d01fe330c2698cc519b24174327866b19ae0f1c46895c0878f487449c83c6a0bb0a141fc921f25f9408e8488ccaa02b1d94381869e9183146c34b916287cb331c066816b040a0d147bb883507ca3e9c0a28ebb0f1601dc4608cde9f4f05ac10280e7000644f48118fa69f8f0eac662902304393e7e06a818300e129c6175941487e3336c071851304a6335c0ba8cc700c6337c24c80cb199e03641f882fb05ee332c666865924f63e5c40194a087e3337c66b8ce10caa333c03180e301960b741f890cb051209fc66682d319920b0c53843f199be335c67086550a1605d46638ccf01b2332c339958d292a27341488205032e330a129c253003e00a428e817500c6038c0408f9f198616140cb83f102bd3e7e12980e3003e02040ba813b07460692129c51d00c6504c1298ccb01c651d263fc2e5199d094e0ba8cc70a3a121c2c28cc3040a15b4a09864f00c6038c1298ce10ec6334c1a880cb0296) (q (ReplayFast.packedGroup 6 0x335c073802705f60536142834502990c8e0a48cd701f6330c01080270a02142c67082fb28860a1406580e307ca310a05ec1ad01f605241da81ad017a0be428f80fb1986082c0a48cd701ce008428a944319be032c663832301c61e1462187b102d60f1a28fc14901f60fa41da40bd817a337a25fc14919ae03ec66180850416039c057814dab4e3e3a05eccd3035a052466b80fb198600841da82fb07d202f428080cb01ca0c8c0718cc70f0a333c62187b11f1205ac1a287dc817b03ec0a481ad076a0bec1f4864f1986082c0428cd700ba02bc07380bd1d76053407d8cc3041602140a48cd7015e0d24668828b1f72310a1dad4372a9e19bc3848100829303ec661805d097e2fdc3a1814919960ed4662820b015e02143358ce104fe19b432780210eca1b1c28e8837019603343d243b581fa03fc23a4149829203ec661835106960ed46698cd1040a100c66343b5999e03ec6618149069633441a88cd30eda310c25f87430c9e02bc073802911520ed428f8403198e05aca2a8ebb028e15b4243849123861e6a1dac0af097e1d0c32780fb198605241a88cd319c222a41da8309001a48b4401476d829203ec661879d01f6330c0ba8cc7040a12fc3a190a10c9e09fc17a8ccf1996333445495c8897f12fc621814901f6330c3b6879d99a60d441a487b719951db625f8c430a021d0c014802101c6032c8a082fd1c663a7225fc0fb22a21db405884bf00ed1db628080e7017203ec66187850f62051c2b6806b0e86336c2b98cdd199e1db407286090346442c78b89f10b2a167c4f2476d8f1a201c3c28f5b016214043a1876d199619ac4178ce08edb1d0c327814901f6330c010835124f6334c8a08ccc8e8703ec66180e70052144424784890ada12b462191510e8602e405881471e921b0a3a1c0290a2212242568c430952335401b80fb22a21244247856d1986039c3a18cdd0426051c75d878b00e91d0e66780290a2212242568c4319be03ec661802111521d0c1028211198e334c0728eaf08d233823a1c0290a221224248848f0ada03ec66180af01ce1d0c0a388491d7600046d3474381f64542332c0af1d0a33340438fbe8aff199466141498a2203ec66180af0052006c2bf8487091215b43278149188605d485080e3198e0204102827f02c241246654149999e22a4014857f090e03ec66d915102923aec3c5903319bd15fe07d84910afe3aec3c584ad1886333c8a888a900ed1b0e254915119be3eb466a46619b1e0014138457f81f6330c36180b9040a082c6638cc502ea03f407f8c430afe332c330814981f6330c073856d22a20522330c0af00522fdc247864f0cc209d4ac28ce08aff02b42bf46c381f6330c07381450ccb3df44b0457f81f6330c073802917ee084c102820b19ba331c66281750afe03f46218475091e12242b6849122a2475403b43b9a2a201da16bc7c51f2e08d40aac35104e103ee05780e700522fdc07b80f901f63314042815505ae0ee467082fd05ee0bec6678cd3199a332c45483ad00be1b0c3328cd7104233744608cd91b7e14147aa466582aa0ee467082fb19960bdc6668235015e199413986c98cb2337a332c1550772338417d8ccb00be03dc66282fd19a60bdc66683ad046a333c45482d70192021405780e700521f8c7cb8f830f863e0415581b70a061a2433246c382aa0ee467082fb19960bdc6668235199e22a417e8cd3019203dc66280fb01f202bc5fb864f0cc2335c46987e904e50ee61dc8cce8ccb17042698cd887730ee466586651886016c07b8cc502aa22a416b8085015e09fc3ce87a3100e1a16454882e8ccb03dc66281550772332c17c8cd305e633341d688a922620a2466443b991520b5c0aa80f7198a021405783b919ba14343328c432b6622a492e927f1992333417a8cd3125e3532341c8a90cb64974ac68cc88ccb0b5c17784bf8fde337a177c2ef19bd0ee645480af0052006c01383b90a16141c3ce8cdb19ae33643278585207a40a4ad7849119aa310c66f90ad292e1e143c68f5b100e22b413a83050d0a1a0c1a282c10e8618cc0ae8cd1074209aa1dcc05f11520b5c07b8cc5010a02bc3d188070772334c25f8c4302ea239466344bf85ae017c07b8cc5010a02bc7c08155019200a425f8cd72ae6564a25fc585091e121c32784910f350ee645483b919bd0b5e0aa80c9018203dc66280af004202b405c820f0406083466e8cc719a63abc0ba82f919c2310c665819719ae086eab980b2832f11a466f41558042086c06595b5032e336416b8ce102aa12fc3ce86650d33189ca7944bf81ee331410184bf032e336416b8ce10042086c06580cd02aa332c02f8085015e039c0148027017a1e8c3e3888f24fe1b24666868918c112fe16b8ce102aa56cc665419785ae3384010821b019603340aa8ccb01ee33140578507032e335c32d80e5198e080c25f419785ae338428380210436032c066819719a6055466580fb01f202bc0148bf70d32123c243864f0e5e1244387862719be1b1c45f8f9704e6561c667469985ae338428380210436032c06681551996017c07b8cc5010a03e4057856d1db6337410785c3017a22342ff44bfaaf2525216bc0210436032c066819719a60554665805f01ee331407d80f9015e00a45fb875f0ec61c3c66e820f05ae33648af87ff10390b5e34b8e608437) (ReplayFast.packedGroup 6 0x33343c2885501960bec67085072285015e66f84a919aa310c02d8069001e332c848805719b202f46708ccf052e42b43c28f5b02da334c0c28cc729aa33347e7834506a2055c66141859152016c0078207029a3f2c66e8585212505b60348ccf11520bf4a218cc72b820536104915e817b015c66c80691996424462184a919aa12442888507017a032c06680e5052e0bbc6638207040a080c6698cc3198a0d7ca9a40bd99be332c32b8507188603042348cd3199e0a5c45490ad05de1e141088f5b198609d41a2957080af332c84884a919aa12cc02b8ce1199e337c6658657188622a485682930f0a1e341258f5b10aa201c93d8273060a08dc16687f711621a4c3604057884601a48488cdf095233546218511001e2fdc02b8ccf04c642b43c287ed1eb602f429584cb251a47cc344869b199a08d493d8fcf0556193c1a283ab06f615143989269047e0ca205ecc4319be12a466a8ccf215a1e147ad8f9311520bf417b8cd3199a021c93d8fcf0c9e0d44661882119ba393c62180b10952335401b849100e61e2c40f87db0f0a3d6c05c80bb19b6003c5fb850d0a0a338466c8057017a332c14b814905fa0bdc6698ccd1f963f3c1a281571fde331c0b080fa829301a42868ce1016212a466a8037092201cc3c587db0172336ca218cc7030603ee3058222817b337c0348cdb05f619ac1438903288633441a28cc7030a0e3202bc42300d212a4288829300ae0bec335802d0a560dec12282431c1e49a2057ccc7188605ac05795a9016202e40338f6d199502be6638c43199e02bc28080cb017a332c3b183e5188602bc0b587dd19bd02f670295a8815f0bec17e8ccb1c0a334a007cbf70052052466b80bd198a03f407f800f0a02142c284850319c2337466c85d90fe6134a007c0fb198602bc0738021001e33741bc814d02da33840df8521019603940718cc7199e310c0b5841882db052466b816d1996196c0078cdd029a0c8c1bc80fb198602bc010826f040a42cc663414d86f205b4665814919ae03ec66180af05ae05341b88ce10cb609dc66982f5199a49ec3f5884f22ca278c66c8e9f19a90dc61bc816d199603ec66180af01ce0bf417b8cd3199a08441a88fd885af0de40b68ccb001e337405e8cc501f6330c05780e70bb23364044814d05ae338417e8cd304223f2216bc14d017a33140078cdd0bb233642e0837902da332c0a48cd701f6330c057865b04ee459c669868b05ea33320b6c00f19ba0dc41798ccd05f6338404380af199e22a407d8cc300ba0be466982110f4a21641da8f810f6a032407382d7198e0fa442488c702d90fa62b68608876b02f4662814919ae17042ec88d519b10b5e07d8cc30292335cad3817518860dc466788a901f6330c17c8cd304220bcc6668087015e0b5a1bcc14919ae03ecad38cc286e3003c66e83230292335c07d8cc3004242cc2898cc7019608140718c4302d6569c0078cdd017a33140a48cd701f6330c05780e710921e7c044849719b233542ec8e9e864700840668fda801f02f466285f306e2003c1a28027076a332c17c828517ee03fc07e866323cd003e1da8ccb06e20be407d8cc30426052466b8577017a331407f80fd015e039c0138bf71a9e1eec42783231f1e021c044800f199a336423d83bb0c9e3dec142869d06de1c3a191c14919ae0fa41914371829a0dc2191cce10646195466f437199a612fc0a48cd701ce03ec661851f1a9e1eec42787b5076a332c1098577017a331407e805d015e009c7c78371001e333423d82f30c9e0a143998378897f147c0a48cd701ce03ec6618d4f0f76213c1da8ccb042615dc05784bf199e11cc454800f1f1d147e1da8ccb01f6330c109814919ae15dc05783450692333c66888a905160a1c25f8c43199200d4039878f0cca3efc427864f23ed12fe1459574876b0ed466741bf817a33140148027010e022466681bf19b10ed607d8cc30426052466b8577076a310c0ba8cc71d62337a1e3c65b04dd0ed645480fb1986084c0a48cd70aee02f466280af0052009c137865b19c20ed40438089199a336417b81bf8a361a6c15f81bf09a50ed607d8cc3015e084c0a48cd70aee0b5e0739151109109be861949308f502f61378ce10a2a333c45480fb1986082c057808500ba0ed43d28891017a332c16b834b19a20d44669826f19c21d8c66e814919ae03ec661857704de3384105802917ee17fc2e085c319b2134c265869507fe138c3ad43b581f6330c05e8ccb05ae0d44669826f19c2052466b85092b810b5e66782d7017a332c0a48cd701f6330c01083b50a0248bc06580e51886231466343b5999e22a425f42d7915209bc67080bd199603ec661820b0292335c05780e70052032417e82f719a633341a883ad05ae12fc0db85030b82336437184d284df05340a48cd70a1602f4665865b01f6330c105808500ba02bc3d187a51e82213c1da8ccf0d0609bc6218015000a11ec0a08f60876b052466b850b01f6330c10580af010a02f4665865b1ec90c8e0a48cd701f6330c0738021019a032c289850f19ba389c66c40bd817a05364548cce817b02f419180fb1986082c042814919ae02bc1da8ce1029a0be466984bf069233441458cdf188619547dc414d810a03ec661820b015e02f4191814919ae039c013814c876b021407d8cc3041602bc05e83230292)))) (q (q (ReplayFast.packedGroup 6 0x332c17088a900be310c07d816d19a64504666864f1c6649ec7598f5b0f0a1b0a0bac17519ba333c05e8ccb05c222a402f8c4301f605b4669800719ae01a47574175999e02f466582e11152017c62180fb02da334c0038cd700d214342828ce119b20bf47b740fb800e335c034805f1886333c05e8ccb001e2fdc07d8fef02b20d142c1858519b63374286850519c2336466f84231ede129417b8ccd1f9e3d6c3c28d8f215a00bc66a832126023a9207dc0b9000e335c034805f1886333c05e8ccb1152003c0b0828302be161466d8cdd0a1a14146708cd919be3dbc25280771ff20bdc0c2878519a633343ec8f5b1f9e0d1c668819501f6331a003c00f043602e40ba80070ada0564141815e843702f466586c9199e0b8402f8c43115208d2003c17500ca086c281800719b1086e66780bd19960b8445480b38d9209ba003c05f18863dbcab98ccf017a332c170805f188622a40598ce119be0bdc32c8ccd24f61fac7ad884f0f0a11dc0038d8e82eb333c05e8ccb05c2017c62188a9198609c4327821b19c2337c24e81750a123374ad395a906a2533c3f38f5b1d761e148fc80031b1d086e02f8c43199e02f466582e11152086a138ccc3199e02f466582e100be310c454805b04e2338432d850b078e25d44748f65113200140a08d8484e3330c66780bd19960b8402f8c431152337c32c849d12ea329447588e719b233740578271199a49ec7ad8785077109c6a6a869b004a251c294902484a717440e142318422330c05e8ccb068a0d1c11840bd84a6333c05e82dd05f633841798ccd04fe22a413882a10ffe5282150c8550d8909c617d8ce105e6333402f8c431152142c66b84a919be335413890ac84ff017c62188a909221a243458cd92652335401b807304e31e3440394a084c700d4039878d100e567a05ec25305e6333417d8ce1199e22a402f8c4319be02f46648f752b3e1a24345880319b23e4c99490ad19a902f6667825319be02f402f8c4305f63384454827f2222335c417849d100e3f3205ec239199e017c621825305e6333417d8ce10192019c0078cd90d1602f48568cd500aa00b420d842119ae1a9c24e865504fe2db2129c26304a6335a131c0671fb9094e02f8c432ae6019c66f8ccf1152017c62180cb0a2a33843bc8fcc846b55cc3b94231aae23342110d5bf198d05d624e877280bf333c66f80631152038c1108511095a032c16e823519c205d4144828d22ae332c668816100be195c1558253105e337440188070a1a3e5c86087a282eb08d4670806301c6088428880cb02ea33241188ccb05160be4206423199be0b744548175198e195c11882731da23e5c1618803199a239417a8cd2846b018c07182210a22032c454800f05f60bdc17e8ccb199a334c11a8cc90522529c89882a1068a0d447b88cc2846b05d4663806301c6088428880cb05fa334c10382fb19960bdc666823505ba12b4007828d22ae33440b0834720ce09c47a78cc50fce0724419822384c60702110c0e3115205d46638063001e335c1ac83230446338428a80cb05f60bdc17e8ccb199a334c043823524f6081c91087e71f2e140c28487db1006336466e822119120724664846b051a33148338cd084470c8c66b8cdf02ea331c1728363054a1e84257816107e2337410482d7298e088a1b1c2892b1a332a191ccd706b222a466f832302c21e8466a849508260d8c670882f108a44b21b1ccdf02c21e8466a849506b2038c031851501960bec17b8ccb199a49ec3f5884f193e168466d435981c6337c03186590caa332c67082fb1f350c8e66b83231986038c031836306b2021c0448975199a336428780cb21960bdc339436381c6018c00785010a12142c0658cdd19c20bec17b83f119963334248807f095e49ec0ac8cd50fd615b44278c9e86b305d4663835919a60b8c03088a91fae1ffc16b435981c6337c7fc8ce10caa0b94285957d05ad0c8e07188a919be05d46638063040a0c8c146828b1992332c11890910cb209cc3f387db06b2334caca95bd24410d6610288a9001e28c47e383e2864705d42068cd102ea331c10280e31152337c03195950646332c14890910cb20d2cac695bb1ec90c8e03180e32b2a05d466382f922f6032c66e851506fa338216bc8a90611088e4548222855705d4663820919ba22bc1f84263875642ba0c0c1812b8e0d1466788a9001e098c66982ab05ae0d841b18359198656b47d3916e85af333c0c095c7068a22a400782d719a60db41b78367198656b43c283eb0f623e9c0a242d7842e0f7420642ab8302571c1a288a9001e0eac18f90af106220d47c98f772b5a0dcc66142638302571c1a288a9001e0db41b7836719863ddc4038263199a56b43c2878b0f621f6c7ae8a0708da3312131c8a9294106060b581812b55090e121800f199e098c668814b02c23d4c8a8414b850e33243c688070556334c0a58cc306c20b5a0a5c7850556334c1438cc90f1a201c3d880c317ee084416b834506c60d640a5856d0aea565a16bce85199a03946448cc685570a1c66480cd06ba3a1413ad5811999098e121878b103e01ac0608381030e338c1a2838c8487033411b8cc9050e33440c38076846f00d40668072837f090c1b58284830b0b84454800f1f263e5c03b866102c242048a8416d998608447e541578c42192a05ec0672196) (ReplayFast.packedGroup 6 0x331c0b58001000e03340078ccf05be0b8c0018ccd19a6335c66f8241093a01dc0068785201a3312006c3bb22b6449c0e385e926b5002e8488000800700041718cd305be33341728ce105c2332c05d80b7002a330c00380cd0186017c621800f17ee19ac745835d06ce0dbc66893ab02e215b4ad695b90f09000600380e50002017c0058cd9198e00d466b80151986310c0578ccb00061e143d88f5b00ae3acc888856d0c9e3de4463400b802a330c02f85070a0a002a001ccc7015e332c00a8cc300be310c0b5800700e6000401a8cd7019a01bc00686c30006335475289590c9e15b4a2a8ebb118d02be00a8cc300be310c0b58ccf00e6000401a8cd7000e03340578cc90472349c66f8ce10d0a336c40184a5201102be00a8cc300be310c0b58ccf000e03347d882750f1a201c3c28855199e01cc000803519ae001c0668e851d16193c6708305058224e434486c080e700041a28073199602e400a8cc3000e033402f8c4322a23d2a039c0072b6a017c0c08c42806b0054661800700be142c28480e5001733840578cdc800301cc0598000800b03940034001801600046658005199e00546618007019a017c621805b1ec200bc0018037006a3d9c66a8cc9068a02fa002c007001e2fdc0438089010a333466c8cc504820eec8ad91271ef6071c35785d31b5a4d6a000c01500be310c8a88007019a333c3c48007019a017c621806f0166000400240b3800e005466182052b69001666780151986001c06680c300be310c02d88991f023d8469e87851f2e00142b6807704e61244237864f091a335a005cccf000e033402f8c4300b600546618cd30422002c7c087b511321f5407d8ccb06a202ca07dc0fb002a330c669821100be310c02d8007019a002c44c8785001a33540a2802f006a332405fc239000e030405f805f1886003c142864f005a506420d8cd919ae23ac66f414581f600546618cd30422017c621805b000e0334005800f02923d82006c05f188600dc0a5400b81f6334c00a8cc300be310c000800b001a0514664814b0f0a1ec47ad815519960a1c66881711b19052e00380cd00be310c007806f029303941104145800e334cada805f188602146628001002a330c1088007019a003c0b590951f6207243c281c11d8e0eac1f340fb99a6333c07d8085198a002c1a2801519860844003805f1886003c0728cc702d605144d687b9039220d411140fb868a00546618211000e033402f8c4300b622647c087d50f6a02ce00a8cc30422001c066805f1886016c00780e5198e333c7c48f3b198a44dc50340738afe0056003805f1886333c66d80152b6e337a00ac88901f6005466b858519ba336c667814b19960b8402f8c430ada001c06680c100b6039466382090c16053466c85fd0bf614340a485c119c2444436d8ed6802b333c0a58ccb05c203ec2b680730f0a3d5c7ad95790d9209cc00a847680e7017c6218007019a003c0398fef02c24172039c05f1886333c0a58ccb01f615b400380cd017e003c5fb8739016633742c08cdb093608dc0398077199200dc0cb823f09fa3352059c2e1000e142405982092b6902ce00380cd0165052e0a98cd700be310c0a5800719be12740b6824319b505b600782811fdd054e02f8c43001e052c7f7836b01f61ce400380c317ee160c2138cdb08ea1224248824319bd052e66780fb000e030402f8c4317ee054c0a58cd70b06161c2c28cdb1e5633741428d270c9e338466f850d05ca55ecadb414b82c2001c066805f1886052c3c2905c829703ec0b08ccf0ada001c066805f18863d5c0b69577050e41e466d8cc919b23ec40a5864f08f2327c2858cd519c24ca4ae1869b199905b607d8153000e017c00780e5211903ee00380cd00be310c007815f02b2058466780fb19960db41b9836b19a60b8c3c495ac81f703ec66b86c9199e0b8402f8c4301f6335c007815f02b20a0c00380cd0ee655dc0728cd11d9e331a07dc00f02be05641418161068a001c06680c300be310c5fb80e5198e06ac667836106be0d941ad8ccb19a64eac17082070c9e564205ec41b090d001e07d800719ae01a466780bd19960b8402f8c431152016c288816d19be032c17b8ccd010e06147c0927f1f26193c8568ea519a906160b6800719ae01a428880cb05fa334c17b8ccd017a332c0c28215041a081c118849119ba33146638fcf1e8e560a0bac4d5207505b666f817502da3364670800719ae144407d8ccf017a332c170805f188622a402d865708d242a40c2ccd3042208546618cdd1e5e41320bacce101f6333c05e8ccb05c2017c6218491030a337c45f86570d8d05b667080fb000e335c66780bd19960b8402f8c43115205d4669821b293244442488cdf02da559c2c2821519b9086e05e800719ae01a47b78ccf19c205d417f8cd301f6332c170805f188622a4007864f04361244241816d02be0bbc39b958919563b5a10dc0bd000e335c6678ce102ea334c07d8ccb05c2017c62188a91d6615b413b8cc30b0a336c66e821519be1294ab3419780be310c0078161030e3fbc1ad8cd082eb001c66b851101f6017c0cb8c4281f7001c66b8069199e02f466582e100be310c454850101f605b48a88cd3228233340ba821b19c23a9466a803700de1e1466f8f5b0cae49ea10dc00719ae01a40ba8ce10a0e33642808ccf017a)) (q (ReplayFast.packedGroup 6 0x29845298383133d310e2ba907883ef310c0fb4c519d7a1e6a037c03301aa05dc0374c43a4363ce2619c56d257a2da42d089d0985b093c1e34959810e020c68e48ad915a3dac83c422387e6088a221c6b912b247fc2214243886e4aa41214bf7a57a27bc5ae85b717692d2e0868535086e4f5a56dc67d0c2a38a251dd3130e1243d2518c59d0a7217d491548538cfa228c42984a6940f18549e94a03a31e3c6a43fc2190b5a21fa4f4c1491cd5074e413882b10ce1f444428f1b03a6182c9b449c78a7a271a4f1d4211f492346398841b11a212224e3c56329de271ca7349dd896e37523f0c0931ee61f824e3c41b282527162d58f1a85a709849be86eb23fe329ca9482d2936f317c0b98d52935b05bc628495992b2191a4cbc029003e04da4b0d413248d25667d782690c99251e7898c6892871644214858e8367073c0d9492f9e4e2e62483d2311e3523ae43183dd1fa923a6474951f0212041c56648e993ca265408689ae91cf557477f81c091cb10d40a242ed8a8a180c637873128f90ba617682e91c1123568c783348b271514301953928fe1cc441b909f0b26478436d928c91a71b34a9c48d18c0e4532464c0f902bd231e0e085e0918b046c093802c8f4b080c3d245fd8c4e17f21f4c20307d10c8e1d1832286bf00dc1af48c181a652da45fc3d526491b3e35486ce8feb009c3fa48af87aa50ea0d9c20d036522b62819258846f1cd411b48a9831e3b4a448c3912a05223e06794ae911b00c4a64487982d2472242cc571231121360e58fbc80b31aa402c48458d6a490a41bc5e521b90bbe0f582ee906b1aac83748318e6230ca410c6a924e9207e1fd9440808f018c023481d84764e3a402c0e91fc11ffe354940a8feb006c6bf47f387ea4e623f7c0d7216d17e60b48c808b3717e42cd47eb87923c023f4c41b084a15a23f3c0dd21711f8e254903a8fbb1fd49438dd0869b14f478f834d03851f1e06e88c88f7317649dc47b780a23c823d2c0d12a911e76097813300a64c523cdc20b29811e5e0ce92088f130b14a61441f80a200b4097914b04d61124a314253809212bc3d0949f09ee4014130846108ba107c86b41e781e2079c129477985ee1a6c8674495892a55b2333c6150cf6166433347738a661c249d385568edb180c2f28c75251a43723a1d3cb1cfd1b9635a908a8d930f7478c45d78e1a1c1499585d719351b1e1ea86c38452103a2fdc5fb28bd1b063698cae8d3b3c5c34e46a79eb24d9234ed01b15b51a56302907e8ccf199c7734685835a1782341c12708a2159a336c3131e310a0614091e48cd3509c16d4667a30621a232ec6150cfa1972332c41d24a5198e35c83d3255d1986086855c8c97556c13541d3821a074a314c63b235a154a2ffc0cb0c0a1b842ff8755202917fe2ef85db0cce1c1499545fd8db642ac35386af01690f5e07c832885a70b6c16983cd1ced097e12f83d706860b6c48880fa8bf714541e984071fa6103a226c44d228917e62fc85a313b917e62fc85a70b662d2a2fcc9c50b32271a2c3c5eb0ac50ee61dc8a0319c916060a083568aff05041554553861e0cd228fc28f0a130be414244bf896e26dc34644978d9a1a7a242c0db034111ee3b78a6e884314f487e856300a6118401484210836163c0c88fef120e36d223cc6bd2a71055e355815688eb0f24a7f446d86262332235c24f113a202c616863a865b16a421a832c88d317cc30844198b2a4a52168c16b05a10fc60bd902687d305dc91343e58dca1d921f1c44d29bd0f1e33d89428773022c5018d930592367a1dac427090d0e36013802b26c6438c231437d95722ac421b8ab286f7014c829437981ba029a1b9c10d11e50dc63668cae867b0e7419e436b8b7a21dc43c8f570fb211cc05c80b1043d0d9e284860b0ae211cc4f485bc86cb211c3c38473016201c21b1cc5918b60b0c62a43618a0a182c2fc435f894236dc7ca8f9e86bb03ac3d4435b83fa012c0fd435980a201340ff434781ea154a191c22b1e510c863479185075d0c161e986b529d90c0e02592aa85e703c40e142ef81ba0b5e02580a28557041c1c18189277a46a2152c6cd21350a8635692648507131c836427f8d6a476a13bc3bb0f2d09d6366876684e3512c9828faf08864d7a137c6d120b1090e21b8638848314f487e94ef0ac6049c08d8485247908de31484850cdd08d672a8e39075a3732118c3d104470e3c20342218052007c097418191fa06042d985b9171d086e28784e7099d065e28c80ca800b00146958d0b0586348a0c2c757080d060647e8bb511fa16b45ca415582aa27ec4f2859513dd05b618f942482ab05549f689de82ab16ac77b41538e26492a0a6c6a9122652d434f414b861e093ca84829f124e073c19a41498a7a4c4a0a2c10d2462157207dc717288d02fe2258e2a8177113c2b38709228902de381870521c902ce4119460815f0f6486c4077835a4342039c42d0496455202fd2b10341015e340863e806b131c839401581be0282007c0f12639003635c8261253d002e03193fc800f0f542054005800a38d41638e00800b0b241628dfc8007139c05340018002234400683450016332c00a8cc300be310c0028cc702d6000405d8007019a333c17282df000633846668cd719be3a14181864f0cd2336485392252b1d00360058ccb002a330c02f8c43000a) (q (ReplayFast.packedGroup 6 0x24f441383b2939b06bc29b831b139a3c6c43188230efe0ecc309829b00b12736081810921f20e744e4431b8e0e1c2c18d82751dde01624b5c76f15dd23be5b58a73157a23bc127896a9397006455c8a23120e0e041c48385139653c4578463592560c5435983d50446119c91d863516d22af4a3c89d1276a22e457a46358d660f5491d89170ede29bc55b824f061e18d44758aef078e0fcc8da46358a6e18d430a93bb16c923ae5b286c115dd1bd6127810d1e3621a443688a110260cd419b86f525a5088e4a9831511d6260c2338223125523ae00c83d31ed21f94418950f19ad088e1118a27035e23ac55e810d1e36241c4318381104652241ee8fa291d728944e8887f16d1088e49183d30446295c0d7876f156e0434483838111d51e0e00c86b30d9a2734762852d0a4a138ca1e87830d3d088e29b83d304461c3452b8a250ede2bbc5b389c906261c7c30b91b32aa128961ce8a2494af1dbc51049b187120e144d84a2580325224926822b0a4a50f2501c4b31041273600c86fb0dfa09d402c86cf211d260e74d86fb1b1a114c11d8983130f0afc73b82f50ecd260e00c8e9b08a61bf436782af1f811cb61ed809f0e5a07fc259932292ff249c87b898492d7280c2a9496582160e0c483493385361a82475cab72a663c6c47584068cf33acc33c48b987e63e82214c2f51bde10a4a5943159e2e0c522e3d06d1172016218ac3150b8d19be1e882228b8f2d243b78b46862b11742338923062a1cbc36991e90cde4e44495895323d217cc369853712ca2dc425b85c71106517c45b893292cb14dc21b8f2f07ea47a42f986d3195e517c15d895d096e185c2e38e3b11020a7c52b893d86261c7c45e4315862a24aa329c76f16bd0c56491870d062a254a25fc24b1f690c5629b84bf16e22dbc30b8315127a1af43298caf28be2bd453983132072465a49ec617096e4edc8b585f3116a478c57a83130e4622f218ac6170a6e10dc378831511361c64399877f06262bd225fc537086e24f433d8b6d0c2e12fc35e8caf15e60c4c38f873d236d12fe30b84b70a6e10dc25f916b035e22d4512886728f219dc2d989cc927b14dc4ae93a9062a16643998731127a2d624aec76f16cd254e5a9876f1699252e3b78b64927b10dc30a871b1e861dbc1898aee8cdf189c41085910cdd097e1cd825e9267465c53947838e0609d2233c90d16490c5625b84370f060c542334699a3be1a642c885fc88531c1421485d520e124ae5af876f16c1248e5b589178ede2d8a486c76f16450df655e8ab315760df455c86671569241605491d1009615a20abc0a923a201340ab48ff91fe0eeca4248ff8d5a131c3b186a2806b43bc68087090bce131c01a94bb0bbd23ee5a98e8d16d518be00c862e91df309c5a948ed8f721a7a1fdc3fb0dc61d9a45cc62d28d91dce6198bf68e1b1aa430641798eae05e22adc3f322f1125e301858c871f1b6c8f34243888a161a0d1c2ef03d604bc8098132818f0eec0e240af81de0562034c6b31901019e787895a80cb04b4057870d0ac9018e8898110807f1acc87d40258b660424121401991da0062010c7d103b1006678b8923247e260c4a5806900c600644ae8021004a14a42588953085a031c40888b9007e21a442f84d900ca24cc91488ef1cf20e3c47f893d1a9e24aa032c95d0e46523435e86cd130e186425b868f12d60a6c47d896528b214d48db830b06260efc49e403f80d2018c01f84b1085a14a4389802112ba019403389650e6223ec2c785330ee6156c2d6810311fe068c0d38405044e17c43ad40c792ba01a4032886110d61364259806712ca491c47d896b096e125c4c34067a8b23b9a012c019129614a499940218d661ac49994019a47e260c4a580c700d2019c031802524aa14a44a9890500421d5435a86a924a61ba448b89871c4612c425b842d12d6442c29f85e1020606b4862890d21ae51a400c490580d2018c8e24021a47e260c92a89650e4225fc30a802121f624141d180188043259401f80c7004217b42f2890d038618244b5933b23c617d429c893d23de24ca6cfc5e5220d364e6228dfb02e60ee26c7c5c1036936361ed809f1b0b1aec16d4d7f815a01c26b8cf490f35358e09683d929b21c3419f4d538aea386207dc6b501f5353e0858fa4878b08a49cd42b5856a0f126a6c053270d34f644d88a510461ff4409814a9a770234733417d8a7205f2695c6050045349e046843309bd1a0e094839d0d06018c03281a68d0704a469d870d0aca17ac1ce83d11a4e1a0c38383d1073a4b9c203822b2a6e500c3b24ca189663a0a242d12b09091a0e341947308823282693c31b1a753396189830f1549338635b84550bd6495a66fc5ed0ad5337638a93f70abe1eda66dc73111a2163a66cc6250472192266bd037287a426a66ac6131bfd334e1fc82748af715ec5448599150133465e6829f1671333e7bd82d4999b1c547b48c3e99971d4c2074cc99e1a1baa663c08d00013316330810d11a917562ea85190851330e25b90de99573a1c2b44c7d98fa50e20aac18102a93296462856682030714080443f8aaa010421f4ca19d0e51ba2a6c54d0a9600b24b1c51b12c53226792874499031c5481043bf87de0f241df4c7f989a20da4b0c9611d5931862d785ab14dd317e2a2858c98b700046b882c51aed31666b1800098ab) (ReplayFast.packedGroup 6 0x11ee216921284bf0c143728a1e818f245c48680c7068a0dc465786bd1122097c33781af0ede29bc4758ab716ce1854187918684bf3abc52b40c7921a245c12f80c708f606bc4b5876f13430c4c5378ab7070a093c18a91bd1f1511ee52b8917121a031c12f896b28f2268409283d500d21c542f691130ede29bc5b38b47156e465c51793ae862b29bc5b28c2d156d031e12f890d122e049438a86b507a61b946408a57035e25ac189847b062a273c06383851c9d273e86483d30d6a3caa063c5c125ee1dbc1e985c116ca2d9c5a38ab7078e12dc12593f107463ed40638dca862b1ad49dd831488f724340d7812507a61ad464085c1122e1b3434c831527e2543c1fa94031c52405218ac9a106261dbc4e48b65156e3bf41e3808b0629097e48685c1024a0f4434180fb04be11ec4b58f4b035e30cc09283d100d2245c48686831e96273c0d780fb0b821c545aa87311062335c29e84cf018233a40e2876f168e462c5b349cf835e0c4c38f8539139d30ce3548c81192233d46198b5499eb1b3438a87310a7a0a943b294b30b8d30ce2b68c330ede27245a38141011a33ac8958cf49e571cbc8f48f2f1e560fd4299955f1db52d563b78b5484bf1ad412f4f4b824a03ec52b46798d521b3439786270cf220825b6c24f070a0f1a4d0c387070a26824e7cf2b139e172630b829f0b91273e4e78b6d0b4e0e1c30a867b24c13d2646b87449e8f0a7c8514f41861a0f1a49dc715127537361c98dcc9e771b94031c7150bda018a795c1af23d23cbc2f983dd1e2939c65378e7116cd1efe35993ba8df31efc2e645c9a00e1be22a1c7310c061da2031c3cf00c503ee38a85ed025a0f642e480fb0eb6044435985429e530f7433644298852171a2bfc2190b4215fa792c1af27153c861c984069e27543c71a4f0d8c261a3a780c53924d53bfe0a5856496c72dac8fd8b629def536c3ce4eef853e261276fc0c105f602041494edb99d20b626a2c3ef0bda08a46a281db2676326caa3870719e21d9a6a2d0fd0aca1c146a24ed38452182467881bd2a8d181e30380ca9da30c3c9df43e58e62181c1f24eaf87aa22e22a1c5ed221615942b585430a82071c7574ecfa65e1da2758d4a308c13abe6a684609d5b4c2441b4e8d82be069a743ce8715793a2e5b2859f16b13a1e1278a72824b04941f783c927e2049473c83ef07923f442054cd79062335a73cc3ef117e39e44b48e7f95721d9a73cc3ef1cdb22fc733cab9272e3986289876a9cab0e6c23a4e4f8ede2ada71dc3a32671337674481c3064e4cb200cc01919b932ae00c8caa99e300646784e35803250fa2a6c0190a9931f600c8c7c994b006465247b780321eda462c0191189110e00c84429c670064a9b45fb803217ea20fc019083d090600c8240832f00640cb438d80320e321a3c019068d18ae00c862a84df00641374cd78032335a714c0191edd13f600c84fc9c4f00649ef4e238032403a700c019263d2b2e00c8aca9bfb00649f34dd580323eba6e6c01929e136fe00c8e6c9b6b0064a554da78032518a36ac0190da9353e00c94d49a0300649a94c27803250f25fbc01928852d2e00c926295e7006493b4af18032520a55cc019206d09c600c8270944b0064a1749cb80324daa4a9c01927f924ae00c9404924700649f4452b803214aa465c019267d21fe00c91408bff006485e437d803242ca19ec0191d5d032e00c80ca805b0064016414b80323a1a092cf1712a604941be85e70bfe0bb4092837d0bfe0a0c2f386b321f60cf4491887f16ba2da45b88a27157a14d430b830f021a36bc890838110d2218c43687fb10461dfc409814b0e4a29cca818af490ff1dbc5aa8b67156e14d438e8617061e54cc465863590d6554a2ffc1250bfe180c9a591e9222231d22ffc12506fa179c35983d50eb623bc4c190fb067a3da449186350ede2dc455e85ff14e518d65b38a6f156e17fe14f824f1856507461042838032131c1418635055e14b42ff46358d661b342638283054237bc38182f504e90df64a98125125628941be85450e62180c8f482ed0ea2239c4e585e286fb2894495833d1ed2248c43f834507e619bc797837d061e18d43b793db16aa199c4754a259256117409288d31ed2248c4e68c9115721dbc5a488fb14e628945134ab9968e4f6c5108a6f144b023469c49cd8d9a517a495c12511de24ac9a589cba51a31d2495c019024a23bc1ea833d1ed2248c43f873307e632bc34a93e890ff24ac5ae8b7110fe2bd429a861710d60c4c39288ca92571dbc9ed8b5516ce2bbc99885350c2e0c4c8db48ef80320f542f486cd0d52444c37d86fd0d2a09d43b2869f287a176411494d3078a5374a5e487f96922d7420c8b688c6b2d245ae8b6f144e1c8430a8b4a8b931c5c1ec9112898b1af48b54467a212439a19ecf1708cd0c6e38b831707690c561258844824b3c5c09242238a6e042c46a92f2824b254c18a812500323da4418852d19ad04964958635062a088c233812511de0c5411184670c6a04944e58a570ede29bc37a8ab6824b14dc33789cd16d629cc5138b6915ea06bc43f831313a204945b88617053e461c1d986bd104e20ac45e88850e324dfc2e4412580320e741e886cd098a0c6c19e833f024a0464a39862f047601624e6c66f122e295c0d7853712d60c4c38f876f14de27345b38617053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec0314f6b8d763202690c08d1a413d9e30f8f36890b17b41ea8f1f0246089c100848503f503eea7d80fa9ecb037c95b40fba9ea03ea342c76f161d03ee3428f6501f63d941ea86850bda1cfc3b786811422044456b8a911e5e47a41fa8b3919a201a41ee904328060df441380df101a08040818ae69ecb3d9439f876f0d02284456b8b0f147e2a449dd8f2f23d20fbc1868cd10eae1acc1ee8b3928060ebca87882713ea20348d54f658d0a1a0c8448ec30da610a268dc29f1a352e46a51845e91ab04cc0004685a9ea1a1231ad449021a18d440846858d0a018c5c8872f27761b4c79791e90e9e1acc46a845d05f20fbc508837d0a2645ec844940f076b0ed4aa1903c97231a042d185af17211a1603186812a2a1a1441893bb0d663eec844468580c61a047b293bb0da647a435995390be61dbc4f88b9b0d0a2f345c08bbd1987042c6614f65a77647a43ab86b32a1e500a7b0c0e501953d763cc88ec9eb70df42064f558a5e2ae27a9c8f11fce3d3e37084ca9e97180c2f291e08f330ff436c87989e6f1154aa048f38712042c2d988f29e574f6484f4f2584ce096c0164def87fe1d6a36fc01b08b637bca1a87130c8e1c2438186de9e430474a6c4efd80fe0e5c14c4edb8e2618849ff4b2d965a167c5974e97a51628b2743c5af26b131368128c4c9ce34adc16c4e55857203049ce4def8c9a192422d8dd489fb1c4c6ea84fd2289372e22a9119262537260168dd518d3111c8a24c338c4a23124b0c62312c130b6296852501952dae30c93b68c6318c49fb4b658d0240b2577c6b32a3220c429680ca94af27d42d589e0945f11044a94a1f87920fac7d04a1187e637341c88407081a0f547e849cf804614644a649cd830a1baa4d0cdef0d4525de98b8b66929b14fc2f288c701e217824a4c759118d251ea03909f2a89245e1ea921a921b1c5429f870e91db149c35f48eb92ee2e6a22bc7570dd50fde1fb80ca888b17ac22b85650ac6111446244578bd615040a588c508ae15aa46ac6730ce21474a2847cfa9ca15923dbc7550dd51cb63d082928dbf1edc2b446dd80aa4d8235fc52f01951a1655b868115ad19e68f18521195d156e1c9855a8cdf3c947d246658a4237f231dc3f31e4118ae1ee83208bef14d408688d50ab1151e2a3862a8b9303c409844c5a14a410a214c6eb0d663eea1e0c3d12a090ef6a3c89c8868b0a6c7da430b8bde1cb2092c6dd0dbe032a08fc27507ea14b470040c78d9a1aa4214827480c73c5c0928715018e047c1e483ef261e2d241858a7300c6289c04682a50fd606b41a28abd04622bd477e93f113a108c61f783c90e66478c1188cae868b395408f42a58d9a1aa415282751f521c1c38188ed07810c2e0638125023e4c3c5a483ef07922dac18286b50dca224472a928329122d841a28af5157a0e045b8830d096e097c12582db01ba521c116425f865e203c45b84c528bd047e0638b6b024a2c945b4830b14e60ef4513811f0eae1d641e88abd1d0e0c3c2e4825f16e2185c14f86eb0d7a461c9e181af116a2d8429f930284bf289c592837105062bd45b081af0a5a335c5ae85f50a72097c1ee89468b932c941878a2714e62d24046863b16e217245b0853f05da19e45b7861526061fe442e8927053641b425984da8b930dc457a8b250b82172208fc0c7077a289c1858a7316d22c945b5812500d22d2408f8abd1d0e18ec5b883710bee2bd231dc30f011a185c14f82cd062a1fdc1d988b1035a06bc3498b61096646322fbc069164a1aa4a768b610b931a6467a8b6f16ba185439185f50a7247ba08fc0c7061629cc1de8a27169202345b48b2516d60494341866f13a2047c57a821916c206bc43981d516ba1f3c67a88b7232e2dc21dec0c7061629cc5928b6b024a1c542f683d5127601a48898b4916e203ec55e8e87077a3abc57a43bd853e0c5482183dd1e5e2dbc2f68313076606b439183bd16c214fc69585e10cca484a1dec29f0c2e465c25b88b5279e428a18ac617104e20a444f87fb116e18f449384d70d250c2e0638b69164a2dac0928715060a1ad41e986e511222d840348a2715ea2d24189831516de18541859283068a2dc425b83bd16ba1cc466b853d0182037476d43bd86264f221a2c2a51d563ea2185cb2516c2289c189831516de06bc1ee8c69038a20a441588b7110a0c2a18ac699139d0c2e5b08a1316ba335c0668b49058225244a68615139a2dc497b84b722d61a4c6e485cb05d61afc2fb8f3684bf3cbc5b7861506261c9429c91ef0b9217cc7d48b7084630ef450840c7818e049498783ef1e5e08c448b825f1e76295c3b78a6f168e2d9455b808d0c2a19ec127863b114a11d43fe8381059a0f1c14d830b077d097e72a80c6846304940638e5507de522494183c90d6a22443728f2f122e1dbc1c08aef16ca2adc18683c704960b6c06e8e96818f245c063834506e20fcc44882311d5e295c3b78b2314de23ac55b8b670c2a19ec1278d3d0c75031e0638917024a287c12f890d0ede0c521e5c4b30d090c565378b5f19ca2bbc55b89a1049e14fc2f28385035a0f2c18a947f0bc222d433c84b31dde2d9a12fc0c704be072409283d100d2194c08fc53f0bca442c984811f118d287e09283050ca5097e0638917024a3d2c12f896b121a295c38a85ed07aa444c3b7831316be2adc29f83851ce2) (ReplayFast.packedGroup 6 0x403614b90098a12101a28fc51f080d401e0298055068532ce6e78cb28b6f401c2db859d13dd401e4fd85a517693fe633e8fe7886a4aa48c94fe1853e2a1a7eec199081d32ae91184550bd61adc88e9215009a32aca9d80149fb714fc7de841d0bc13f6617d87669faf488c87a811b024e37527eac61908e1199e21a8666892f1514398849686173c6c33b810306152a9e1e986b30e6220c4553953101953f4e2f382ec9f9f14f42c34fcd87a601a27a3c5371e8d3f2e35c871324693f26a1d80ca972716d42d18bb0958b2e4c562859f158d3f1e22a8d9e9f87092c8e54fc18a66471a7dfc5a325f53c96792929e894f10b42534fbd8a7e4b24011498d931e167c4c645518aa21bc24d1c9a30b56269a495c4491255003600682610d720b547428290974b2e945ba8adb16a13ee66c48cbf02ee37ca7d8c08d1f4f0a7c6914f7d8ede2b5a778c7e909152bce0648af29d2f033c74b49618c3e25821e2c3d307892346468919a8f13033c3c44c69870646aa032c5ed00c91fd601487f49193188c634436986d22322120c7150481248e1ea8922801701240054e97807a3bc2630c20f28c920160198804871b00741c6436184120d821aec17f06b92fd60728bf48f5305fc3d44a6ba81229ac63085b515012dce74b85ab0b3e28a202fc5ef00bd2bde35d953093a710d42198af713a605045b949cf929a133409c89ce874342241d083d1080e3c868f483f506f92c9e21a8433164d0dee38b837b26ee414a565c5b50b7627c21c5ce471cba0e2c71649eb9596426a185c42d06150c664f5831880bf0f541d1822700bd2bf6189950693673df42d585b913650f6657e83d915fd2bf62d5859f15f9333e6089152972716ac2cc8ace96bf272c36e4b178bd63b12582c71d0e3e2c124fbc6730ce252c490349b98e3e1c6c58b44518b56167c5c943d98b322c0a07dc0fb0a5e11441ec496b999e0a4a12bc01d04ae517236fc3d30d6a39c236ec3cd0052006c68082ad0195114635a8fae87b303ec29380fb0a5e28445af80fb1e4211442f686df1ef2335c4b583d907aa14a461381110dba001c4918fa702ba032c29f8565020604ac0ed8f630bc233cc01582bd04d60bfc136876f137227dc1dc8fc314a127de4dc89f70cf62ebc0a089f493ef2ec40a089f699c7338c14b445181f614bc07d8527142203ec5af8f791f621d5c61384509f631afc07d4faf95721baa7d6c619230d3e9e6138ab9272d1b0e1ea86c319ad3c8607d8f211f371ac435fc5272a321afa7c4cab921353d1e25b82229e432d7c7cd8f891e8e044407d83d51f4e3e841c0839b0ede3c844fa8baf173648cc56b4fa781f62d7c7a38f891f360f54088867b1f420e041cd876f1e422e745d889f724662b627d0cb07080d3e6e07d8f8f8a5e335a7c4c0fb16be28447bc48eba59623aa7a3cb5f142203ec7a38f790a5e149c66b8c271f120f242284f898dba1dbc7908f890cf628fc5cd8baf0c6a2b5a7c4ca4115b23e0e5ce863517613c8659c867b167525ae38d896a8dbf1ac42f68931089e1b7c3848f211ba93df64da85b315fd0f661cd83d8955314dc8ce49b994222aa236eca11135219ec4dc83850db92aa6588867b161d26e650889a90cf626e41c48aa894af339c52b4f7980fe3dd61d189cc9e8f42241cd89cd00fe01f411649cd85320a5c48182fb05f22732228c22d08150f6609683d91ac60cfc228844112553c362a2937b2635395625995449b972ccc2d389c0988f1edc7f28e33081d2d963b78a1696bf03ec7978b0787ea23b24aec3ef1e5d088e1898f4681f7088c4ae80fb00c525ae38e871f160d03ee11180fb16ca25761328dff0e163cc24a5c3db12d5088e4a582232a7e372a4a5c94b05a6372a4a5cb5f12ba311c6e5894b04461ac4a1a8b5f01f628443b78a2114de2d1ca8c948d011a50c498283bd05760a1490680a916460a7c68e86591a19372e5af806292972d7c07d894a988f088c5af8063177f1adc6e54b5f84462efca9f8b5e977f2efc07d82d316c92efe1118b5f01f619fca1886b1260a052c5df80a9286a311c3b78bd0988f03ec33f8c470ede2902623c6b1260a395433f80fb0ede0ef45498b831676023414f9087273a3474071849d188d2efe9898222935705444b042239356088c78683db00c646c42f783db0d6a2efa786c9ab04463a1e16980629ce339c416a4e4f821a46424d5c22313560f6c35a8b5f0e263a6c5dfc26116cf50ec9ce4b5f81f62d924d5c0fb16ca088c169c6b505a525ae8d88062844725ac11183bd00c525ae11180fb16ca0ef635883ef2a322894a4642238e7a088c727822300c626ac4b5876f169a2c8c1de83d512ca46c42f48b5e9357088c03180fb12d60e14186894b0ede2d9ca998a6f16461864198829f101e22dc0a1c143291925ae508896a844703ec33f8e870cfe03ec7868b6504463de236ec3871355088e50880fb0cfe3dd418686b1260a5464142876f173a0f54a3c86dd236227dc12585e904462efa36ecdff26fa1ac474c86dd28653c3633f80fb1e1a3de63b78ad89e1b03ec5b2867f14223dd41c2948d0d7a1dbc5ce8bd116762a4c520829f028a0434835842d101e451445b8f0c9eef54641424f758ede2c425b2c76f16c93dce06e82d89ee34ad49ce4f6f88b6112401644858746121207dd4f501f53db64a6910a81f7)) (q (ReplayFast.packedGroup 6 0x3d065898f4117a1424618986150b313b0e1278f408d0b1c7c34245998b3214d493049f9a49a522476180dd10fd27b61c983eb291116e64fc859f0b7227b2559d2d92a462aca847c43300c54226071939ca047550c9004c9da68233c263fcc9d0c0631fa4bbd1a312ed329629e8ca49edb14d42384f5d9eba408a77ed02307e6408c1c894cd20460fcc84490231dfa14bc11694b8939f3db48859315083a273a845d0331b3d422684590889e9f3cf47a782ba86eb4fcc0ac8374a1170e4481150898d6236549ce50818c06478a83dc3d5246941ce3f982baa0e317a4a9e506f94a22bf45564fcb87b63f2a377c10d0dde44ec3a250678c064de2831d343005941763988dcaa0b3335c37650538ede297a828c6cd11e141363b78a50a0931c6c38f8b10a0730f241f782a4a06f309c3b550338442273a816c3dd2085408e9be86b12702546498282850e5a0e8c1484ab1958216d45584abb957616d456c46ed8dda16d49a44ab7845609ba07cc0f924d1230e46190628bc707042f145498a9216ca376cacf0b462ada2d9c731278a49a2012c0250b661bb42335021994e03ea80dcb77011a2a1a80acbb717862f64a718b8898d71b4c338499b933631aa809c9f3096e276a7f3c0631f93421c18d4e618a2a39827dbcb89178612dc5ec4d8b8ede282264acef5184d21d6398934b0c06362a240c72510e90e3e1c784810c112a163428a7f8ede29fa4dec5b913792a0e35a8fc894ff2c4438d8aff08ce2be24b9ca8314fe2a144b98c949b97091c4c34a358d7644cc04e8fb7130d28ae1fa944c945316cc4e044f98d6a030417a8e7109f20b624dfca35145214e451545fd937e372a240c6db0c4e120428c85fd22b926364c685b91fcd40363b78afea00f1dbc5c14ff7a52e2e8a51ac5370a6a28d243ac8750e9126fe2dc859f137d3f9e2d38a369f8f3f1c584872116353f1e3918725177132ae7e38caa9fc32a2c0468b7a9fbb4a245cf4d9997762f542ca8ba8933736642dc859f133536664ce85a71511322e6ef8d9902d6322a7ecca451466165451c4fa195721eda7a7c42708153cc641a80fa93f32ecc2d389f89e1b1fcc8ac4f0b974210dc5c34e7b8d6639d6a8c8c2c9cb7151493448fb975a44845e047ff8ffe23ea719c8ed00c5382e25b8e50969f2d3c5ec46e397722e9c2ca8bd28d4b1a9434f86e322b1381629380ca9be73a140024dd79e9e1a926c5d28d1e19356e38681109a6718f48aa861517b534a614285091fb13456967877d014e02a414980c1003a0a12681cba30b5a2f3a675ce951e7a1d9a63dc7e524cd0d1e016834701de163248dc91b1ab631ec0b28d8a989f340c6948c4f1a2a33ac7028d329b9f0c4c7854d6198b235826cec6a92775358e258831b00c532ce13786a0994718243b24b2d802a061a2d5cb2d0b3216ac5994c9d8bca0bb2063c6cd018e1d92647c72f191d325630a846c8d971b2c313929296c74c247b6474b96c616ec3a54b4996e22d2425b8b60991f189c89f80b50ce13196888901d0d3d31261dc81651889244e33e924e8ee744443b9802b122524ae22d892a969f2d0414f8a9894eb3a9c0aa44c9837a17a42a584c90bc126865d48fe11661244e3168736911b2d3ca8a8ff68fff1ffc5d18431086a2e223ffc433086a2dda3c6c07b273910a6214848a8ee712249069111019226823a5c9fd23f627d239bc6a90ffe1a7a370c0290bca132446343d18a4e309a1cdc39b007e0f447d045b78a5e309a2cdc7310dc24e0a204c9ff174e16b45e9403f88120e6c361803e8a8f10cc21a8a7488c32bfc5878fe7162510a6a09946a881310a4296840888530f441cd840f085208ac204ccd7007d0f063b78af8861322343c6880706122304705439f8ede2a521b4ce751cf6391a1a1c6eb0a5a1494711431ba81e373c6328cb28367394c6eb8e471cc636240d98d4684cb189c7178547005904b6888920d122504560748115200104866458ca30586327208cc02908c5019665f8db91be6351c6eb816b20a100fe032839b007e04641e88343081e089ca894065873600fc1e88ebf081d00fe090811907a209948d8803f025a01942308564807f0f448d88121007e1172132c1190bda04842f7845d04ca0c6a19fc40f1c66101a18dc121023217b42f7845d07363b941e890071baa37fa090c121067e39bc288873706350cfe1cd908907823c844e6412182320e6c19f8121073e358c2cd83d123621022090c22702420da219fc11907a20e6c84483c103da08a419f8707063911862a0805500d2118208cc1190d060f440348429a1120e867618fba873b1dcc95e85b6830f17ac27f417182e238640b98d9a82e3061c0b88d9c86f71abc921436f86de195c32c8e5a86df385432a8e1e86731d2c647865519290c5e17b82b684b337cc65f816b1b71069e0298462823342247e88119073a0f447ee840f080e0cfc3838e330852144c3b24119873a0a640d38119073a0f4402883391e624fc412c82971d4e3da41d0900d06de0c5c1bd8409a81e018a0d3c39d07a2069a1b4c39d07a20da4204474b8cae3122279c4f308b9069e3a581a6a01f37d468782c71c110c761fa8e00834f0c740d34e7b8d1639ea75ac029003e04c2213c0c104590e2e72e8db91c5a0d2c1c54317862e1c5c18d84271d690da619f8369034100c601980310001) (q (ReplayFast.packedGroup 6 0x941e0895d13460e7c359897293470094359811f0d9a1c14381869f09c2161a4ceca9314be2a247808a8c92bb00941e0930f0d3a0a0c08f86cd0e0a1c0c38c8731227e0a6c79686ed0e8a2364412876f11f3283c5528aad1b9e2b4a33dc78500e90f061e0867b20720e7c127876f12ba3d0233dd0390d390f0601286b3078219ec47c839f12e7093c3b793bb1e8123e6012863311f21c7c4c7899d0a5a335c6ce857b0dde1d14531897311b12676186871f0d6611ac127876f11b20f1c3a2852d19ae4eec7c185aa931f0a0c01248f9804a1a162968cd707b21bbc806467b804a1a74988871f0a5a335c6ce876f158e2ab4567909115b10f063428b650e3e00943b78a2d1412286c127852925b63222012c63307360092191c0290385009601283230cf603ec6ce900686470c8c012800504960f041868385078e401c6ce876f23962e121e0c02507811d2e69e91a08647009402bc76f158100967ed874b004a015c1c085fb070a23e47a78f7900c61dbc1918a5e91f31dbc993405780ae234e1c085fa80af001412588d31e9e3de4031843300ae228c430876f1fd22942469c76f0e7b4e1455240258e960014012824b0ede234c47c871f061a4b7c8e5881311c61d1439e870d17a123e658894fb1e9e1cf452f90bd11f1234e3b783c722460c349ea88a507920fbc40993f1066e041c4da4773a06a51da012c74b000a1dbc012877315b2367479794fb0d3a0fbc77092cf14a23ec455647738ede2a9438f824b0c9e448c45088df0e8a1dcc7bc8f8f13491dce38a876f00c61bb482c85bb0a7a1cc44d3823f2a1e1d641e987cf04d50096552871f0e762b1c23380251cd6268c3b6cf4f1ef11d2e7ed86850e961a14002824b16ca0c343b691cb0ede290a3b6c00504961a145b2830d078e1dbc6ce8a408e970e145b246858ede283a2d3c46f1cc9120e08385a70e3a278a0dfc6a905ea32ca002cefd000a06fc3608f4f0e7a1a144c741bf8906373424181bf0e960e8c002839b1dfa1cec8e0847500c622342da85a316c628fc56b8a91161e2ce45d78bbd070a1cc446981af19d607146688dc28e973bf424181bf0746001480f91c10e9506fe1e981be8e971dbc1cd89b9074611d451f8ad715222f2c5878b3927aa0e143a286ef11b22e6c41288b30e962f346688619075e1a3c1ee86bd21651d2e5c08a3f152202345e580630d521dcc4698c911a5e11bc5d7448389061ccc1c8847511220fcc77e800507360dc42068ceb06f21dbc54890c319a237da241c0051dfa1d2c2418efd000a26723a5c73b133a295c3a583191fb6149c68a870d0eda133c3b78a3f17022a445e68bbd011a12dc6a1499d9372263e7ed839b13520dee7be874511b2202c3b790c4837f543c1d1948906f611d41fa86b51f6a095c15f40059dfa00140df873d94563d3c5658e32837f333c0df451f8e2a1cc429e8dca837f001439e851f1b9a147c4c780051dfa0e8c8e080630b4616d423a873b27aa2db40df824f064641245c14323886634ea0dfc3a323822a2453588310e62335c78987150a7a030403d83230eb2158c14781bf0f9e4eb24c7c0051dfa0e8c8e080630b6a0e6c5588abb1a8e283a28fd04d0ede37cc993851f14ee2e0c7618af88a3f37cc0028efd131e324438685270a3e0f241f7840b0a5e08b228fc73b27aa2db428f899913362a545328c7f038a133c54681af13b9263e03185bb0866267469d898e9be700143b7839b134a3bf452889a70b76335c031807d192237ca002c00529f60014667c8910d6a333a002cfdb0ede00147a790d9000a0e8c8e084751d1e29dc5c18b29049e37341879049878e0e1457c4e8f9dfa018c6e6843320924f545b68d3b1526297c56d83851d1d34ee1278d3a96db285c5208b6d14114366002839b1dfa2b045078d4715b23d3e36984571e424b9a6a3c39b14a20e8c8e0806308662b6c4f8c8a310c23fa2002c76f1e9e351c4f883890d823cbc6ce83ef1e7a32440028a0914ca297c083871f13c53d3e3b78d471e9e41361c883f3081a36541164f4fa0924c9c3a288d9101611ac504899d18d2297a6a3c39b1a8e1b4c7978d9d08ae0fbc6488f4f000a41326a3c76f1422351a865c3f323c61e647ad4d47873629445078ac1011a34546a350c593ea28fc6348b0e89073bf439d86b5108a17ec608839107461d2c18c952b0906333a861c9f507122b5a860c3a3238142f61278389020e11ac19b88d9101e1d144509388a11f29dc9d98b82a03f0e8c8e080fb203e1aa49ce4d0b85361a3c35e945e8a3f093c0468d0a86f70f4c357837b04ae304428f4ccf87a6490c66782d4a03f01ec14c4df39be60a4a6a8c5650f9e158c6a8812e9fb71c3407d4fbd8c66423a370c53f0dc13d2e2f28fda9da717947de437f8e2a0dfa0bcc75902f1090e2a08242816f02dc78449f7a69e27da67ac5211da5234e4698cf48b2717942c94f1387463c4a790cf211e5d33361cd901e92471b5c49149ab8e623d2a47fc61f135508c611892be862b093c18a41a38096068a01ac8ff006911063888ccc83a704340e9400b8882002a131c0d704c53bde2f28ef72215247629e891ca16f08ac20650b388ae4fc2857c1551cb942ae8fa8200a1531c7c98850a7a5761d92852c76f1799428e2d786eea1430fbc15692831cc217fa84ad3bf078e2f42849c29f1559) (ReplayFast.packedGroup 6 0x24c405d943518650c7e35893050e26188418f892492bb1ac498284591b9124963589305194e3b6ca088e271069189649286251e6d254e026929c927b23a40998c5a924b23244628ce092433f5c77e471d8e3a1c6c5d8431f863e191c324805518f918fe956863e83b33bec0ec4909949604345d448f9974e043452445958b2a17da47aca87021a282a453c21725ad1fa60008c59059235aa0fbc0af03ed1e0e11087e885c30b8472f474b835e2b523a1c3f329711d064f28ba1043228ca39fc757081d04ae2f6812b1a9a536236fc67d0dbd1cf6219874315b51c06127874a8deb037c70046df8a6a165c97c46db8bfe0b62367cadd1d262b32260c7330981091e12382d48ccf1ccc66980c68ccb0e04865465f80a209aa32ec6790c12478a092c125227d15f63548cb28a8f0a7c18a95088a572e4c74545258e023a6a261d24d04561b7a260c3f912410f3e5178da68377006c0dd811726cd0bb635685ef079e4b0c1764479873600ba228c4511fb900be7ed802f09821dbc23c44c1a8f2009223cd3270e79015e30284c0805f0094017871500ae119e2f783d520210b4676889a480cf0f541f78925265619943b3402f804a0f5402b85ef005e08a43598ab921e20c743b3402f804a015ca3c86b3004a015c23383d50bde43c41fa840f00ce1d6c017809b1c0100be2f783d5039223dca5e80f1293604d4295802f1a962fc460982d11831119e003802488c3353ca2f43558d663a62176c4c72535098e4de8a29165d019e7d5890903f5015e012826300ae149c2db85270e2a0f542f691130816248c9cb853f122a076c7a5856280af18cc1318715004a0f5437285ed222639e4a3c806305da019c1aa8057257a1cc421086c286ab17b473c83d523d23c84a0180df297a080408e81c680cf17b438a853f242640d475687cf12a61d84a51405786aa1c7c3a288d9113a015c235806725b21dbc84740578d3a4b6402b43558c661dbcab08aa515ca297c672909484c7098c35a86bf04c61ad4a7d802528f21cec31980630fca0bb41ee870d14fe1c7c3a288d911ae227440a8479061a0d5423091a10de2092c4e988af19ad118639d87e50e8a2364432889d174a10d4233924913b10d461fa8c271c021c0c3674263804a18cc2308491160e1cec73c947907aa3cbc20388bf1f1205540ae8e63150a394c6dc83511c5a02d4143828b1c8e381c1318cbe88c318cc39d80250e1a39e4a3c80630fca0bb479e846088f3227434e8ab323ba2afa230c63308ba39a472385471f7a2c9c21a829f16e90bb645f892328061daa033ca9b15b629e2012c39f0e7e0e6c1cf8741073e118401284790bd61c541cf8067070a1c7c31986b31d8a130c34e86170ede29445568529053e018c47c86b327762b6455687150bd63b14528829f0c2e14fc1768973159e21c4453846f0cba197c35e834b0a5a15f429285f3206d130e4d18479873e0e04012847929120fd46164479873e019c1c2802509861a7431985290ede018c5638a51155a4be421a8fbf053e14dc56791d708f22b4a261c39f00ce0e1401286330a5a335c6ce85290ede018c5638acf0cce2b62033c067073e11861c0847485071ab4137951080cf0e7c3a0802500ce1c542f5927108c20a0c359811f0d9a1c0c29680590d3e1fcc26180ca88c3019c38a80250bd649c44c782838ede18cc5898aa515ca285cab0874b14bd019e0338283004a18cc3b78b0b16262bfc294853725f2018a033c283004a019c3b78b0b154a285c37a8afe80cf1e0c52f8a5514b229345028a5d0a5a04344e28cd710c6019c52d4283804a18cc141876f154a285c57f8529021a118403145999a2e196c69f40358d9a0a0c15087090e0600d413a439f804a0e7c34086330781154636d8c8e873f0e6c01285510e2a17ac9388551004a4c3c2cc839f141223d438f905291eb0e7c2cc8a09004a1544319893d0ede1acc9dd852900c623d45778a89133a168c7a448f58ede1a2429f8c7f1512168c3a289e311b2040c44e92ff11e924f63b78a648b331544012930f21520e7c2a88617004a4c442cc876f155a277447ccad311f2209c49e853912b927762cc876f0bd614fc4b988d90e8a445c17686ec92e72094459906f0d0b0f2c4c245998ede424c5284551873e1a144ee89730aa21dbc57f8a63061a3f0a2a8c025146a15442cc4a639f6a428442249dd873e25cc4ee900d061a1dbc9df8a8093bb28d42a889dc946b009439d8a6316c925ce95180250e764c4438f876f12e614a473549738e8a23648ee90968d0b0e7c012873b146a1aec1e989730d0a1c7c1868a770ede472c1258551165e2bdc16a829b0a52335c5c78f6909061d144ef88d9290e2094a7e4551861a1c7c30b94810dde203c40488a10aa21dfa53bc5990ede28b22ccc30d2396092c38f83d30c2e1dbc2cc8a3715ee335a342c973004a1a145b24a638dde14a45754a35873e00944b989dd14121dbc540873b0dde14a45354a09a77e1dbc9ea49dd96ca0c349df8d8a92e70e7c30b802526221c7c3b78ac7155a33942cc895d95de2b3a1e0c52900c50e7e012839f0d760f0438a8b1687830e7c012895d078225cc1f7876f1e5e2e7c5218f410dde092c5538fdc92e70e7c4ae83c107a600943b78b9f14862cf431a8bb319ae1cc451a434584960d124aec39f0d3a0f063c18024873f)))) (q (q (ReplayFast.packedGroup 6 0xc545e381af06562f6c577811f0d9a2ee438186a114260a6c44187fb124d0cae14f8afd21aa249a18ac5eb0d0a00d45ed402192362a7413a8a49011a13545e98a1116360c545eb86b1004207644ff83a3273a038c4e641d9820e31a410c81d880430bd413a8a4917a602ec1aa89ff1022041c0104315865647c454e82751492023418a842d08662dbc1aa880f0ff6217c96084db09660a6c17a906d17b612dc98a8bc686ab09d45248a11163631a42044315953a09d4524808d09be217444f870d1a650bd617a891a8043086401042f5974e09d45248bd314222c6c195830d11f20bd45dc86e31f8e448429a85f710c6092c8f88bd719aa1dfa17acaef153a09d447c8ba714922f4c5c5808d19ae14bc5b785a908624db42ae427584ea263c5eb427594222c6c17a8ba7153a0d545ed811116860a7c1cd8ae1061a09d45c583d523e230d418a8ed5172e410c8bb950c931f284458d82f5174e0d545ed8bd307362b8413a8b8b07aa1c4c3589235178e4dbc9da8b6f08133de44ff435585ea2e9c1cd8ae117a6284458d88ef178e4ed4a3c89fe85eb0f5438a85ed22262a7413a8b8b07362b842f68bdb02222d0c17a83dd14222c6c5e9830d2a7a248c5eb909b0c2e1a145dc93e5178d0bd65088b1b061a0a7c1d783152a7a2f5a13ac40907aa17bc35690f106aa09d402c82f5185910262f783d5153a2f6c0888b43053e263c80886fb19d651e42048c2a931f17bc1ea871520211a1654e829f15c20c3429f861723e24c0c41388b50d0a2bf22ffc7990cf2261c675823b250617fc42241e182224a0c0f090da92370e6c570481b9f6642b23f4c0d51ea118fe1cd8abc8a13043431f43a58f42069402787a1095e13dca949005022e048c22e8dd529f10d8e2ec946c86af034469a42458a26032a0b5c4911cdd058e29c898e82430a1c1c8812108f22adc55d412187223a141d283a305160a1c1cd8121048a294c0b1836306ae0ee40ae951d018205aa1abc39b050e0a2c1d183a507220484122816301ba0d8c55589af1d0a0e040b58ad106ae4a7400e842705090d5e06e821715c21c8c13681dd15ba551c2d08aaf06260d5c40d8897157211a6234876a86c70e6c143828b07460e941c88121048a058c5298aab135e3a1409d814115a20d8c28480dd02d705ac116450998920eb63f48d6086c70e6c4d7813b14a63a147b18d9286030074a62416b84523e220b1ca53135e3a1455f8163060205ac55a8c448603294c74283631bb6378c6f482c719fe14240f19547060236f21b1ca531d0a0d8c6ec82c9156a33f21b1ca531d0a0b141618cfb1bba14240f195471b760c061d68aae82c704ec48d816302d605946ab83011ab1058e09d891b06c6058c63c82c318ed2afe5298abf15da2b3c1424aed803a001c00a4acf85f6332255fce850772547417d909b02b92ad6003850980963ccc09780c12a3509161c88e85050e3ed2090c3a507360e44742828702423ed4529412187460e4428480271f32100c1d2839b135e3a141458287048a322c0908ab5157d091616083a3072214240138f99048a00741d2839b15c23a141438acf077237fc55d867d157a14a48874acf8722142412282871bfe0e6c1d283a3135e0e44555814115a22b8455d867d1f1e2af255acab502d6048255dc3a507362aec56f4abf9b4a0c046d44abb87220e6c23c8f7c956f3bf47ae89d929be1adc1c686490e0634a255acc831bbe37ac1808de6954f021c830431f91222a9c18f827c954f32bc55b8742952703ac2e18c6091eb23d45294a7f800e08a40654a6d87aa3a824d8c6651362199457a838313a1272e78e8fa4878b272c0de83c48def202c43286f694bf297c1cd8ab494bf297c576839516aa2d7252fca9314be2d5c53f8b590e462a9c5908abb14da1ac478b8b5d291a546435e86cd229e2d6c07d8619053e1a3c71c88b50746236c95e87449577297c5ab899d933a0b4a559c10704323c9a558c0e515712a9e52f83bd16ad2a561e483ef0dd6102c73086d91ec12676130899c95270e043328aed070a3a9c5ae46f786621bdc9794a8d853e508c7d24a85988e47aa53fc6d314be52345ab4a5f8c66018a50bcb731fb126ce50b89b3160216b458a43d7847a0f5a306c6b10c1a4ae452f4a79a50629de1e989a294bf1334812851b0ed5080603080890a063e020fec20103fa03c4a4d4a5d82220aea0b9c16f02e6320a2e7c70d0b9d0d661ac8a588b9f0444a0e42b784760adc2e7941c94b71aa43754a5984760e6c135400d87a60e040064a558d6a0f4c16c8fb50d46139c7b24a4f886e315c125945f1f6a211435e829b01164f0c87584de949b0e8c9264a2f849e28ba51dc24f20c928d6127830f0c2e06b4a1695092606209a517c39b155528a64cf829f1385285e4d989ba941301346928f651b6248d24d6c4e326b917e69338a4f135a17e40bd8c66935b293c4d68c52940b4d04a0149b7995a26dc0bf816918d9046600d81188f071e0c24549dda83a0a424ecca3b1df9274e9118efc86eb54844cf427d87221ccc1f991e306ea09f47ad49c5804e006c13549bd948e2d045e18fb7169e06bc6e2466987b619a24d1cf731ce1091e11f8246933b363477e49978d721c4c762498f8bea4eda4b9c9972031176e8949499091610942ed4925933e276c09988e9014e331c4ca40bb8d62) (ReplayFast.packedGroup 6 0x366c2c58095280503ce7af9078812b014c00780f3073604dc2f784d5040a02fc70a8017184613dc2708d0f1c2e034404a879b1b82079480840958a06105c0e487b30f6a215c3c982010976025416e8689053a0b0452e8e0881e702fc0078c2301ea03bc08c80f312c216ca079c0ef1b3602fc70a8e190aea05fc52f40bf80a6003c61190030836117c26a81ff1b8202fc08b802701ce03cc0778d9b025a187c71793f70e523da470c412d8416106c00b911109161224a09901d025a385c2b680c90a02386c3cd85c30f661f0c42b81b7097a0eac15f91cc822f0e6cab440bf801e014c801841b184602fc08b864327ee14447604117868a045ca278294817f003c02980bf200507fe0078053200603c405fc41b08be1adc7929086815f15b42b984870a3a386a007c345001e02bc70980bf1c2e10540ff903b2806386c70a854f002e3864249857106ce297c48e8de083ff02bc70980bf1c2e1054007854f002e0d142488e1903fe04a409182d71a1e00f426b843b1076210c7ab878f111e323425688a91c2a310c6cd41ff815e02fc70b81ff262a3864709800f002e1c34753832b079e343c26b89d70b3e276a1e7c00f068a012c16b86e5221d0cae4ea89e683ff124470984150a9e005c2b690851222343c01e84d7087620ec4218f570f1e41e44478e15095a323205fce19001e0d142878531092202bc2a7931509964bdc2c88029082238540ff856d0aea366c05f815883ff12442878e1d029b1a2470a8345019609bc16e8e1f06de142c4ab40af815e12bc14b40af801e0d143f1805320be14c47148515029a3874753867306de03ec010400f9846090c0078e150a2202bc22580530abe13d422a8ec119020f4c6668290815f144412185eb0b0e4c54384853d091e27dc382853d068a3aac7118768801f090c70c854f002e003c6f081ff1c26161c98a8493082614f41b380af1c36148c3044309893605c20ffc45508963864031817f893238720b4c79b1b81003e70c8017001e13dc22584e108aa343c70b81691d7e06346468d9b02f7126c2ba81719e7e223a0b4ce190f42323424d8062801f386400b8e130b0e4c5429e8eab001e469470d8dc11b3615cc6288858817f005c0c68de106ce182470d40afa07a38542498a5f0ae23aac70d4017868a05840578de1002e323470c817102fe35a48d28f4d0e7202fc92283950fca14f457980691f7502fe611834502c202bc6f080bf1a1e005c6468e1902fe35a47068491019e149c116924503da1d6c20386e910fe0c22076c27d02b9005e70c81610f42384c05f8d0f015e37840b48d692412011424884ad0736387470a841302f607bc0e481db1b82005ca4d80e701ea03bc6cd820b0aea03b42e0937b036a0df43e287c91efe201c706847711820dbc17b8e0881db03b42898eb681db38642c58ea70301005e0578de103b63704709841300c2386405f8d0f007a020c1e793c7262a08bc75591a51c36366c42c80ed002d07be099812f01ea158a0bdc1ed1fa105a60b080af1bc20d149228c4702c2040c0578de11c3205a46cd8ea9068a491405f81ff2a02506a05fc0af1bc2058420481eb03e207bc6b4817b09aa139c27d84f71c2e384c20a832b191a484424884ad1c3202fc70a850317fe20ec7ab903111fa11ca195c0af1bc210240f5832a82f702bc6f0840903d635a40bd85fb01b510260578de102c20d14116432b898635a20bdc4c3191902be20480af1ad205ec70c40af82c20cac64687a101de05841958c8d008a0e6c097949b278e02ba33bc39b0265136e1cd8134898705fc70c44099c3205bc6cd43558ae238621a4c4a51c390d1607182968657060c70c4315981a1d6a17ace9508ad0bb66438f9c84eb0c3c12791a1053e472c44d8381104653f4203402f805e093c33291ca82cb0bb408840b382ca230a010c0b316860fbc010945f004209d494180b31686248c2138a2484eb521c010411f8dba032c0e182ad2a8d02ce059802105a6047a059c91b0042047c35c8a11163624ec7e58ba717a62f1c9da89ff044e02cc1ee92828167008408f86b912762e9c5088b1b17a63f2c5e393b513fe089c5368b8b25060fd44768b6f08624dbc2d48bdb0cee41440598862823f1c3448d8bd717b6047c5d38275116a185c5088b1b0626008418a82f50496342c7da42f5974e284458d831305ea14a461a42f580420f4c5088b1b25d22e5c524838107060bd4207431597ae00845b784350bf6517c1c086bd172e0d149e142f5844e27fa13ac91b101a00845088b1b27a227fc0c3c3a30bf5047e5ed8bd7023e246c0108305178e2e2c25b86b514222c6c189893b149206bc0c38fa307660f7414d8a78830f29240108a111636209c414880d116e31a44c289ff05360e8c261411f9f9a00865088b1b153a09d452482f500422e2c359930f16860c4c1cd818717ae0c545e381af023e2f6c30b92c7230d047e17a802117164c3c5a182751492284458d839b030e2f5c5e98ae1062a2f1c0d791f10a522dbc18986b315de047c3668bb91f8e1c0c350859d0bea14e414d93e11e2a0d24858418785ea00845c58455106a00845c5832b01161acc17a845524da061a195c39b15c20bd40108b8b04ea29245e98a11163607644ff832b0c4a2f5a195c39b15c20bd40108b8b261e2d0c3598bd3153a09d45248a111636)) (q (ReplayFast.packedGroup 6 0x2234874847916a62e84250860b191a064c6f0421d8b82003c6b480170b0a17646cd8dc104161f720f9c34503e612b4646821581ae38320f9c4e7029b145c29841379c2e38640078d69191a00cc00b83450a1e04dc298849100e21e147ab87b110aa21e46cd81f326521f8c70a8e1d0ae205320f9c50f1c32384c42c8e15251a1a241a2906905ba1b4470f850d0d8904de287800f1ad200cc00b83451846135427384e309c213946878e13094201c409b8785039207440e78ec70f6237846e088790196366c16e8dad213e38441d5821507cd02460078d690066005c28785111c2e385424d85711e7e01c2035c00f1ad200e402a8e0d00d6387c1728e5f05820b1422b87b71c1246c452c406b9c1a034c0078d6900720d1428a806b0f22023c1628e0905ee032a035c51500d6323470680d3095e020c1a28c23012207cc32286430a622574270844701ee03fc07e8e171b361c3c1a1805d1d82384470a82e3042252fa0f9c4af00c502460358c8d095e024413080628123003c6b48dc100d6323470680d3073612bc02a8039002e0d1410e84d501221e543d588ab1ba2153c325863303e61a1a10ec515095e0d142984201883a14ec2c841ff801e35a401c8017111e04dc26a859106c617040258dc083e709bc07d41eb8922145c1a295a28097003c6b481cf01d61e143c387c10f2606d40078d69039e0d14107820d1c36384428c887f009507968a3957f1e71077e102800f1ad2074400b834528ae1ecc3da87930fb2077c26a84d71c2612bca0183571c3505a60078d69039603ac00b8e1902d2409c64681e3836e384a0e6c203037f005c0a3c1471c1906de20e8049095e1dd20b4c00f1ad205a406a8db706ba386c70990291d3e38542e0849b07d105a6101800f1ad203ac6cd8169191a0354402835d0f8a384c0da81998b823a7a0b4c217001e06946cd8d6901d6005c3d08e13204e1e9c3d894cb0f3638542b695ae828f036410e40f390b24e3481340b1868a145443f4037806e3e7a04ad5291a1d01d624d8e18809738243c48e0c807b387c1728e0c801f005c611800f012a12440798e1300ea051c0e4804b09aa139c687803d026e323425681191c3238546cd8575016202443ca87b50f3637040f289ac8163025400b8491028e072402584d500ea139c68780f31c2600f409b8c8d095a385470c800f0232366c2ba80b101a248646f0884b03b63aec0b44137911e033c83b404b80ea143c04a8491001e38740258de11c320a5c2568119033238546cd839b0aea46640a684cc809738640798e13001e025403a81470a1e012c0db84b11d4e046409b8e0f1d9904de0078137012906de68781c90922005c2568e19191a223c1af878b1c361f6c8fe8dc10c1e1e920b8cac50d9d012e025814780d63234007867700fe025209bc07f02a901ae035829680eb04dc687800f00ea051c09b8d0f0097012c6d88911184607ca0a3c0ef073655aa09bce1d001e01d408c80f3012a32347098e17082a124400b80cf09ae45f492882c10c6618dc6fa805114b238241628e0c82630b7406540759c2e03cc70980950922387470c8075009601140288d0f191a37d431b843c80eb366c0798095001e01d42b685730aea386c70a8513095a04c409b81a906fa0e6c5158972826f3ad40aa874d091d04c66468e1701e6384c007801703923a5c68781eb035229d203acd9b1c2e03cc70980950922005c03a84ad1c2a41e4423884b0f263aec3cd8dc1026207240ed81e31bc2343c01e80d1250904c600b8095092212b470a907910963aec3cd8dc101e6384c09884d509ae30446874131812a124445685c105e501d66cd8e1701e6384c04a8491001e005c1a28c8d096200dc288813100ea1e143d8879b1b8217240d48af1208d01d6646801700e904c60798e13006e0254248801703923a5c68781eb03c637846e08d711f3d03ce04a8491002e12bc2548e19191a38540798d9b0aea04c470b817120f2343c42595291d76078c0b441319c2a38646cd85751c3a4ca4287814c81e7014c007834501de03cc99484e1083a143c31784650c1a06fc83440f3868a003c04a81371bc212a470a84af191a386424880171c2e04c40a381c903c603cc6878e1b02e2144c2b680cb0f3244aa0a3c0172a52427c68781710ada130489541319c2e003c04a81371bc203bc2548e15095e323470c80530922005c6e081472a5204c46878171039a15b450b83991931051e1a2800f012a04dc6f08dc1040612a470a8e170a0612bc64680d51c32124400b81c9028e03cc70d851301960b743cf856d193218241fe85e927f61782079c57101e636da0a3c095095e323400781371bc2035470c84a90922051c0aa924102b5051e70a8c8d002e15b43739078826f03bc029818d09b504b629080ca80273d5c3d884730026051a08cc0ef008a063c26d4095812a384c70c8119191a12840318095001e3a9c70c87e51ed24df4358914528564c14385870311fe13f208cce19001e3a9c3f28f69012a063c08c89612289046603180951c32045e70980bf893e387204ac00f012a38647538f68812b15b405f8e151c3202546468117002e13dc2708d0f0612385a08bc0bf1c2a126c0078017068a511420e8e17061241e4687884b05de42e43ed8de1039236dca018e1a812b15b405f8053068a3afc040818f1bc2) (q (ReplayFast.packedGroup 6 0x74409280fd191a1e840d290291c2a018485f87d5028d03f602d80fc824b003c6b4808f1a1e074406880091c26004470882f1040e386470d804b1c2e02242488125191a016c24d8f811c2a20147f98d9a824b124400780091c26386470d821701ff0d140248081034a40a40bf8e14811f00247098e1b068a023c2488513069d023e0088e1105e2081c70c804b1c2e02240078d69011e323402d803301aa03f679a8f9e811f00247098e1b068a144c27b84af0a6100260088e1105e2081c70c804b1c2e02240078d69002e10b42aa8037191a023c02e800900c2366c70a80f31a1e03f407f84d51822337c256894081ff012c70b8415001e35a40208017087620ec42088390f5a12e408985c10392072c8a38dc081fb02fc70c40f389ae49ba047ce19017e38640088e11011e036606c8e0c811f012c70b8089040e0bc401b8c8d082a003c6b485550082005c7c090bf107e1f5421d84d509ae343c60881c9028d00de02d84a101aa3cd401b40119c32386c10b804b1c2e003c1a2851310fe38240088e13082a023c64681ab00b6128406a80370f0a3e4c41c833d1c3e2a9c46e8203040a17046e08d9b1e7203dc1fb8fee811f386c1a2808f067a387a047c0111c360d14289887f1c120bac0258e170d161af40078d691c32384c2aa8e1d093e023c70a84ad0f6e15ac8d78b50811f125432a92f48023386c1a2851310fe382470c82170096385c0078011191a1e840d290291c2a105c70e8499067a387c8e682e706de4bd489640119c320d2406a800f1ad200cc70d83450a2621fc70c8f9f0f0e1e4c0088d0f03a2023c807806b80d63872008c7871e8a1e143f68f9301aa003c6b4803300b60d14289887f1c120f740258e17002e4014a94833d048a0b040e48e1f239a0b747068a71154e0aa48978011040640ba056cff30349013606285770f76213c82d404b801e012c68780ad008603cc0268e1309da12ac100404d81fa072407984230a2e03fc6e0804d1c36083c0078d6901d6012c6878e19002e409c3d387c1036a170493c40fd8096343c0568043068a24da079c04b1a1e02b40218345126e013470d8e191c2a02b40078d6901fe37040758017039203cc0f140ad809a386c2598136809b012c68784e70a32003c6b480ff1b8203ac0258d0f1c32005c1a281251c26013405380a501b6072400f8c8d204e0d7426587a7015a1704822404d801e35a40928e13008203fc6e080eb010a012c6878e19002e0d1416080fd003e010c0269025191a37d4344805b0942065c16e82af1c1208cc15387f11f261ddc038841303e6385207ec1251c26175428c800f1ad203fc6e080eb0096343c70c8017068a308c05181c9204e1e9c3e080fd1bc207c40a684cf0fea10ac2e081b5015a082c10687a91b363844646904f03f103f60078d691c3203fc6e080eb002e409c3d580fc829b0f6c61193f4824b012c6878345184645b4274948f21720f6c9fa40ff8096343c259834509ce03fc70d81250392304409bcc8d042a04da092c1250ba6003c88583450096343c273850f1c3235a4714814d01463244a9492b70036007c7098005038213342aa8a33079a1abc818414d824a0d140258d0f01fe386c273850f1c3212cc0ee937b1bc208240a684cd02b2323406a813682b31a2416e804301b600b416082af045e38241539371037d0536305800f1ad2005c208841d0846384c70a8555092615c41b54125868a012c68780ff1c36139c2878e19001e35a400b89452416164426581dd1c2638542088de10aaa124c1b340ff89ce17641b1821b0052007c31681c7014a09bc158404b9c32003c6b48017068a022c0258de1052a386c28780ff1b82176474f8e291c2615540928d9b01d249bc26a87b90e62250a092c5d90a1e079479c84cf0566171a07fc04b1bc2003c6b481d11c3203ac10180fd0f560fc40b48e130fae3a7c3e18d8e81fb1f640e6404b9c32003c6b4801701fa323406780ff1c2a126c44781251b82073c1ae804b0332384a092c0fd191a005c70c80ff1c2a126c447878b10f612cc14e8e1b001e35a42ec8e9f1d56384c2b685552a5903fe25980fd053a386c1a28c8d1c3203fc6e0958b0f72045613789ea81ff108c067800f1ad2073c1ae81ff03d6384a07ece19001e35a400b83451846045421181591c2615542568e9d1d46053410e82bf0ada366c07e8dc11ba240ac3cd40fd9dae189c5a580fd024a0acc0e340fd8846145c76091111d66009c00d80ff01fa1634132958a82b3003c0db4115801e078c70a8e1905ae05646cd8493022a38720acce19001e35a400b83450326020400d804902b2384c8818c5c85af38640078d69002e12440db8e131c3a155408a8d9b03263aa47538cdf13ca284407d8479106a278208ace150826003c6b4855500c200e40418017068a03a42ba82d71c360bbc90c8c9f01720dbc80081150ef633c43d987bb0622382441e887d046610fc1e385be85df1554a97884a85af21e475e8858857f064c70c800f068a3acc040858300923a9c2b387e4852b12cc14e800f1ad200e470c8017068a034410481d10c16415410f84d5036e1f647098f7f10b23854256814c843b003c6b48e19068a05342708e130aaa108c28b8ec122223acc2a2821d052a317a14ecc8d019e04da14ace1b001e35a470c8e130aaa49cc7fd91d90fca) (ReplayFast.packedGroup 6 0x3a541c28619151a004471c832107460f744ef8769020e0df40038a2c802300443978b9c80231a2457f87190e060e6c56382c10c9e18643988727171e2e8423c80fb17361ac48a2948d1bfe4c1454a824b165e0c5c7528439053e32242b78e3e801f27ac80b4009852e0044256851100123784007801329623a9402487a10e6a064c00b900312c21b543384017a4e63eea009c0091bc2004c00b8ea91b35005e009800f1ad2386470985550096385c20a8041002212b42888017068a3874753849f0066343c26b843b107621043d887ad10f2374470d8dc128061acc578956309fd00ce608839b1c562d4c07d8a11106a0e7c5114013801e35a470c8e130aaa012c70b84150082004425680091bc2005c1a281c90026064c6cd903b01d2135408987af1086387424f843a8027003c66f8e19002212b4a334011801237840258e17001e35a400b8e150a0600440098037039200cc0c987a11c26386490c88471e8a409c50880e703f100ce70a8c8d00ea003c6b480330026012c70b8e15002e3f7a01bc01300123784008804b1c2e385420b800f1ad2005c1a28ea9191a00cc70c83090936343c83c83652a52212c41e8e1310f62ffc2aa84d50b7e4adc0024013801237840088e150096003c1a2856d002638642b88e1b045a144c755910b1d4e285c6138037029e130431d93fb129100de025800f1ad20d14a56815f2256006c6e090bb039e028c68740138ada3854008804b002652b489580370bd2178201bce190ae2386c2b68eaa8027385470c85711c3600246f0879906f9004670a8d9b1aa600446cd804b1c2e3854009907902fe3862009c00f1ad203a40258e17082e140c00b83451846211c42588571d7612ec062879b1be21a2470d8dc11c220cf48e6827707761d846e54011801e35a46cd80e90096385c70a8503002e308c26a80111c26135c6878013191a473c0268e1b0a2600dc2b6860914120a3a01bc04120b6212c4278ebb0f1e35fc8004013801e35a4074804b1c2e140c0048de1002e010c60887c70392370470c820b092615d481380130f4d00466cd84d51c2a0d140088d0f006e323425794031c36084c70c8575001e35a40258e17002e40043dd884f02fe41e201bc04b1c2e005c0bd8e188023366c0258e171c2a140c0048de1001e35a400b952903ba37041058e0d00d6323401980d71c32126c2ba807100261e12004c0390096385c0088e13001214141048089001e35a470c8555006e32340238dc1007a170402d805d228e337c05f80091c32182c5a6405b8096385c04480111c2600242828209007200dc646800f1ad2155420a8017092212b41b38e14807b012c70b80890022384c0048505041200e470c8037191a003c6b485550c16005c02d887700c2124401e85bc80c3386402d8877001e35a40258e170012004470980471b8202242828209007200dc64685550c16105400b834500ba01841b085bd1116124c42b8e1502ea12e2030c5f30096308c2b6857122563854288903d091a109489a92911e5605b202dc04b1c2e02240088e13001214141048039006e323420a83451eae20e4444885909720d8470a84d5007a40ea023c0eb0396170c1f89287109900f625683551c2900e670682e305be0b947088e090162387a008c009001e35a40088d9b008e515c75d878b007201bc64640398022366c004804700b600e4248804b1c2e0d140ef8d0f09ee14c428a803c80b700240088d9b008e003c6b480e90096385c2828209042e022400b884901a2035468783a51919011e2b6857700c100460088047191a386406a805b0096385c00485050412022400b83450c16024409887e8808f00440258e17001214140078d691c32182c047804715263702023c7a1009200e424880090be6012c61180f7012a3854288841b29623b04016834d0b06011c1c640959c3205fc01c408f8ada15c4030d4b11c2900e670c80110012082400b860b0072036410f40398fae1e4c030800f1ad2002410480110c1600e4646806b84a60a42030c0111a1e01ac0078d691bea0edc706403980663e7c7ca8e428023003c6b481c903a20252004c2170096385c0078d691c36386400485031c2a00e40088c8d00663e7c3c287b100c2384c2548ff30836366c057945680c3085c70d804b1c2e00242818e150a0e387c01c8e19001e35a40088c8d00663e7c3c587db0f0e20f43c287ed01720d142aa84150876135426b84b51a1e33c470481bf1c1a072489792b71be9004610b8e1b0096385c00485031c2a003c25680111c2601742c2903d005228440af405d801e35a470c8555042e012c70b80171b360694074921101e6343a01cce19001e12441a48c8d022e004605687a0801338640048349191a124470d8217001e004407f8e128023386405f80098012387c0088e11040e386470d804b1c2e02240078d69068a00e4646803301aa018407e40398012387c0088e111c360d1406c805d0072018667882e880bb386c0308e1500ba366c2c28e19001e35a481484ad207a384c9078555128100e60088e11040e012c70b8089068a1e8c44c88070faa00e46878043011e072405082c1060e3832047c2070096385c04488990faa06fa01cc207001e35a400b81d1028d00260088e11040e386470d82170096385c044800f1ad2005c17880091c26023c687803901a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6d63b789c8834b1d6462341999cf631320cbc67d0e79000e06f800283270394a0140578bce015a0bfccdd038905ee0b08c7a82eb01fc3c6416d8e5e31aa0b4c3db1505058e6738d0282bf043429b81af0cde36ac8794159872639720a8c107263100e667c8601037a00e46fe414d8cca0e040a88015291a1b4c0a6415187023a9c1c183850d6219941c089d1029f52349dd814d939a01ec55c4129a1460042092cf1715ba04944ce8ad7112211e2092c06b1e2e2b72035c12500d62b5c508802480d701ac366948c80d7053407d869d00d60494507812915b21c6c39d8a510a520ef40a788d90e8a27a4376414f9166209430c871b007a2844672829f0766233434981ad035e14cc25990bb15a50536528869d01f604945078ac11dfa4b3c04683bd007a50747d34149a59e051e04683a308ea00f4a0e8d1a80d7049409483810cca02e45528ad7070e269c0a3806b0d623de43c6951919c501ae07d8665154a0e1c4d3873b01722b5c1c086b7291a01ac7bc95190c4a4c146718e771cd60a140308ea90715051e36680b9291a2b5a092c147029228440924149a0a2173c020414795ae04c65088478825353d456b86c108f104965288111007a11e456b8aa50d3a0494a7a8ad8824b1c4c38f86190d6229b4a9f907b158200447a38ad282030a7c39886032a721da435e83dd283e0c844148613116e396c348955d1ca902de74894e2815f467c8dd941e807b284401e8131167100f65088ae5029a0e6c55693d5020200f459f80b7029d00f65088ae5029a0e6c55681010e3e3d74950881311c600f405d80af0e8a14bc66b85fc807b2844572839b155a053408094f51eba4a8440988e304963de40088a1115ca1c7c1cd8aad1382098c479803d0e89046e1258004820304940808665028e2b92080c1011e2e2cfc58f811b00222c8c0948b3b0cfe1c6c3a288d910160e6c55686ef14360f5445c92cd15c904de24488d10c464512094d4f502b1046e08d824b0082056208dc1250496286c08d8b3f0202004459181290b2e1cac59941298202004450d810d0496046c59f8159025219342169191072a4f52094c6b102b1046e080801102b22c7c1cd90210dde2ab2080cf17167e04040ac8b2307362ab45088ae50e3e0e14a7a8b3b0cfe1d1446c880b2542274c081906a820304dc0ac8713164616ec2d189c11666052429e8efd020243f43e785630236375422488c5047a49a2080c15929ea057c0ac81491dfa040412d81288203179478f853d0052046c0a881010e0e10a4a2941298a7a04a47b78713194a188c9ca4129865204a4495856682bf05a43ac863a82b32c8c59c815902be2cfc23c816d1382058c58f85a30bd62ccc0b4c241138d058e1cd8b39155a057c59f847916461a040b4816314c905b60af8b3f164616ec1cd8b3908f21a045568169002629920b4c66508d6236436087450e362cea0b1cb3902be2cfc009847882bf2ce41ca813082b304dc5918b39165210cc1cd84790cca3abc50d8005002629949678773011a0e44696414f9aba270205bc0b70e56004496a8b32829b0e6c5568147870a04de78b8b3e82633c5c23c8b3e824b0e6c556411787a63dc2089c53f0bca17842758f4a821316646a440ff9fc228e207ec99f14a6042c54340f791d200944c840f38cca3152075ca53151603ac530407180e22982075c30d070605041988809102220543c08f191dba0622074d3930e91039e04681d881b3186406ac9db0d1227cc047853902c63a0c35e8881279a32bc4dd40c5a116028205fc337066a199418689ba8173199423c40b189aa0012057c44f1e6102b6a5193068143280403a808f1452347a04ac9a71e2e3bb2048cb45143e2c72047d013140101d64ed94a5132901c65178b1880d71ac41e48713150901760b0805d0736199455583810bf6315423a870d15c600c44e6806101c2335c568815d0282168403586b3030a036c79e8c270772149ca89406b8e1a546415d8da280c3103c206845705fa1d7c0718e00801b1994006405d802a4b440268383070e0e6c56e404d8cca27ec993839b134d0056332805d002a01349688b14809b19941c4839b154900561c0801500634eec790873e802b1994968839b002a012c1c085fb18aa11d4574870d163a0a7c58c8a2f1556017401089cd00c226c4294852700fa00c406d8cd7184e2c2420385a107aa0bd4690804c80c34ec433e8d3d04ea0f54026404b8cca11e44d4401587363e6c00a866507021ac49ce80e329ea2732018c66515420e2457d401594da017433283811d4e17ec0268529291a11642968015010244044e6866b0c9e3d9c8ec81331366012c2708d8318c636246bb8d8700621fba02ec66507020174332876f1369017675389ba80b723a446a404d809a0e0c1c3839b142901363328a1907120e6c506404b8212041c5514047a42207f2020ca6d1df900f62168f3080730f2415683ed078500de90a80a124be2cb2019c537061500be015801f04d5005e2288d9880233c5c00b8ba100222a0423c899d1735005e00b8a1f165d005e0088a810756004e35a83d307e619e4399879906e24a0c2ff86da802300441b886cd1e2e52345d084791735004678b8ba100222cbc50f8479077a2e6a008c39b158e0c3c5cf829f07560b0407d802f1736284435894f5291a2bfca8c8b9d0d7a) (ReplayFast.packedGroup 6 0x172c29989670be6182c39880dd26f21da40e294b31b8d052678b810912021a0c4968887105a32ec71d893e8213024c03c8f1712da0e6c49680ab0292257c08482190349042603c80931e2e25b41cd892d0292257c0558085010604244b385390bea47b40d2c93b121d052608585ad21c104261cd805d012601e478b896d015624b404187151276037448781d9156624d4118893e81b725d40428083010e042406d8ced1a1a3444ad086551a3104264ba80b1010a020c0438cf71a46568408440db8106195c32c8d410d362562058c089010640fc6894079810a020c1cd80931e2e24b4058893f197620a441587fb10be1f4403c890f21a6075c055895f0206367c06d87150bca3b1448c40db885a02240418087124e2604962845512a901e61cd892d016224fc65d8829116e01e44c090cd11de262203cc3d507361c4c03c40b187360f241f785d720ce259c058890f12d243b43b38cf5247102c64968085010602aca76895f021a4a0486940939e2e25ea03cc0ab246900ee519892f159900c61f68427246d002e23a800980120dc40b08009006201747538d9d0bf627340d287a10efa20d40058149056e04cc07b8d731ada00046bd82c5133100c61ea84070d8e0d44004c0310012432c4e6400982c200ec02e8ea70bf607ac058852901b6024c03e807902c20a240048527184e101c7f283d519ae12b425781b7215e060432c8e5681630584058951300c102c60b0803b80760a42049c02101f6392c6988e39237e0b7c4608a671536200c40082a31f2e1e4c13980090512380c0498fe3039202c20f5c93913b901760f58383070e4b4402e41eb82c200520f1c0951f4a07320eec1e302490376386804f8dca0374027873107a64de4301881f0c0e08ac91c404f81ba1cc41e9853d0e2a07ac12388910a3e07cc222804f0606440a027c44503ba1cc41cd87152946013c3f388c520c507ce0f583d305b107ae35d873107363e3c448853d0e2a1d5435c87cf1d62158a06ec3d31ed63e3c06e923903264de20f2cd0106460f0a06ec3d31ed61cc429e87151b9603740c1c2d51eca0b6206ec7151f1e1cc41e98f6b01ba14f46e586630eaa108206ec3d31ed61cc41cd8f8f0a7a1c5423a8dcb249a08b406e8a7729d61ae46a841798d6a268c92641738e962aba0b8cdd70d4105ae5b081b5157a2c945b48ab3144d048e12c8173024504d61f9839106ed045606088ec81f3166c39881151b7d03d639885452102180c24b953918ea4caca0d847d08fe251c88d91611fde133434b875101f1002e148800b053102d623c8a56807700ec00580b50516101c17c836d01c2091461688ed2076162c13e40b58076115c17d8bf680771d0c005c28b0076002c790840e807700ec13c801d00160a2c20780e111da020201dc00b05164022005c757026a3ddc1e983c9016a0f543ab800b05160e6c1448f17003a08bc66c803b1b2a020201dc77d02d600041d680f51aca35cc6b68d7d0076230440187df04aa18dc2578d7882d71d6407b87a10ad504d613d800b0eb205ac1e983c9016a0a2c1cd8289026905ae2b580491dfd04d63ab929f07a60f543be8f1701ee0eb407a89991af503d602580f280170a2c1cd8045001645d420783d502f21e840db400b808a0e6c75f800b01ea04d42a0802d04f223b2005c00b0eb205e43d0856280170a2c1cd800b2936009c0189008801753dc75f80e1119e158c00582791c09056ea2d840a829315ac02281b6828f3a243e791d30ac9049e299847a824731cc0c18d90807317a401c8cf90c020f1205dc45d08c6013c6c240b988de16940b58db302b6360a01bcc71197a15dc65a40258e760e6c0128171006e19941c283d8806f009439d803711d602ec7b480b90d624eec7bc40bb81720e4c012845101f632bca8184751d2a15ec2d5829f1c7100de1cd873b004a05c422880b901f611e41c9803716e6540c23a857b0e0216aa01bc4790ab602e2012c12308f2009409c876d01710096a9f80b90292167c4ce85a3006e009405d8a20806f17ac1218cab08aa1adc0939315006d009605c81490b3e27642d192cf004a02ec5374025817202ec05c81230292167c01289d9073604941c285a312ee051c5a34149824611e41cd80b90ede2c0c0928baf17660e144ec824b133a02eca7a953f151214ac51b8619087214cc989814916f100960128e7c827307940314123817207ac091866501f61dbc1c983f30f32522423a82bb007a04e411a41eba21619720f2c5b503c902e605c81eb257a0c644ec844f1262476438486230a4e40642b1852f051a1d6471a40b98b7207ac0f986e503e61cec05c80fb0222266c2fe839b05a107ce39d847903e603ec4c6839b0e6626940fc899b0e0217f41fc93ee83f30e6c4d292bd017207e42fe830f2396092c0ffc529000907e639983cd07f2449494c8c9d0ecd07ce0f5873b073a4c542278319262a442c0f98f4b01e210b408185b901f61bc405c88a510260e6c3ce89a5037a3e942fe41f38e7607ac88b839c83d71cec0aa41e5a61a018a0f1cfa5007903a643980e90b8a120202ac055199900960f2870521ae1c9c58a802503c507961d38b1508f2078e05d8b0e83bf36e472e81911b1107762228c10839f0c3495941cd838e3c5c4e141c78ede00f20dfc53f1e5a273a0dbc1ef0ad506d60da8f1713a1)) (q (ReplayFast.packedGroup 6 0x30444b5400d80ee1d44039899f0e1a28044ed800d011e0e6c04a801f132a23a44f289fb04964b8405f89fd102209a412e886b0a9a44844f7866320ce417203bc073133e0f4c3868a0113b60e6c04a801f132a279403b824b25c2054c4fe407780e6267c03b808901162112044c073133e0f4c3868a0113b6279426f885d02a6227c52789fc80ef01cc4cf89db13ca10dc4cb89fc80e7276c1cd801f132a0b040468c9100b5007e00689e50e1a28041cd809507aa007c4cf8111039a0c3c03989db011e17a4a9e89fd06ea10dc2a380891daa06b48d34073803e1c345008111039a0e6c04a899f07aa17bc35991b113fa09d401cd3bb0a52008433e81b4803f0034386801f28523f2c047401f93fa0f544f286b5003e228c43080390536114c16c89db011610dc26f403993fa007c451886b1136208c00684b313ca27ec386839b012a01cc4ed808f083217a44f7803922fe01dc0e640738d6a114c2f7809f08c219a200fc00d096627943868a01149e276c2f7809f1b1a01cc84e400d93ca1c34500801f01620a6c00680c31cf227f44c1898513b622d444f8a4e801b02c414d801f13ca1c34500839b012a265447480db13fa53d400680210c321a4c45a880d2902078c05589ba81b727ec058829b003e27943868a01073602544c288b5101a227c43380bf149e448412589db13de211404e8cd681871ad44fd870d14023f2ca1489f313b64dbc4e8852f0886009c375852716be39da058c01f097e007c331801f13fa1c34500839b012a22444dd830d11a6097a00fc9e513f61c34500839b012a267c00f80b114520b1c08888e900ea02fc408886b0173448457789ee8163007c4cf839b016202e41ba82c90e1a37fca46937d07524ca471840b9873602543868a010186073418780b901b6030e058870d14020e6c04a811111d204cc6b380bf101e22dc4c2810913f902c600f870d14020e6c04a89e50496030c08888e900ea02fc4078811116e21ac4c2869313fa184c37980b10ab1030e12580c301b70e6c04a81cd061e1c3450094f50042186434988b51176203441680bf065e410c474838107ba3f94a9e40c3873602540e6830f04961c3450080b993fa261445a88bb101a20b405f832f208623a41c083dd2999007e4cf870d14020e6c04a801f0496030c514897f017227f2061c70d0736044402d8953247102e63868a01059a1fdc45886930c320296a7a8020803f0e6c04a899f0e1a280405c81111452007c4bf8a6d13f9007e3868a01017227941cd89db01b6047400f84d10bd254f44fe8375254d007e3868a010222276c0e683d5133e0e6c04a801f2332029406184cf0bd24d9c0d685472a7a27f208ec70d01fe28040888a29073634148c0837481ff044452e82bd0192254206dc70d140202e40888a290736036c6838d1f06ea4d1c15e40db8e1a280405c81111452036c6fc839b06ea40149be40db8222297415e80c1266902e64cf870d14020e6c474813300b602e451480db124a02a4061801f099a359c1618d7481b70e6c09988e901b613c427780ff24b60dd207fcc0323d502e61cd805b11d2267c04a80b901b613b407f8feb017d03fe1cd94df06e9036e1cd813311d2359c1ba83e30fca361a05cc39b026623a4386892501520304061801d003e0ae42668d6e816311343f24089933e28a49e08c56810f2b0c50a808d14a5020e1d18051851a0cec110907500a200dc0998bbf0602052c775931503de1d64041861f0e061d5480c858d010a49f42054085884e0df2041c8350c3e0e041468fc9036a0e8409180fb247205aa01bc33b02661584321830100a204bc078871520ea3b64110810327ee020c322844f08aa09841ce828d02961c541c08905050e1cbc39991b10e1a1e0c8f586eb080a0ffc769875d00ca313c7ed807501fe00840b5846f006e443405c40838c860dfa03cc11d11960ad4016400380f2000c09881488007000c03c948d133a021404180fb14223cc46ce8e9f1d4a40144ba947b0161020e4ce8085291a0224041808701b653a469187791a85036ea4685150d624c144ce80030112021c464870d09a63e1c722408580f2022404190211dfa4df427090051a85000e50881570d621c4c83d80850112020c043899d260a036c3868f871a46000c72240dba91a01e44ce86b10e2603ec8108f310c423674a3d8c65200a25d405884c701b5055e03c847902ad02162948a1100f211e4042815780f205263b78970810b01e4389852f0d623bf483d92b7133a523412d82710052052407d8f310c42367404287e30e6e51ec06d41498112020c0438d4312c6348a098c13100f102163108d5b0e261ac48f580850106021c0ab8149257206640b885d319dd06660a4869b291905266ad81571dfa188435888210d3e25d4a3d88350162556480e4109a5720662055c713257e0c7c1f581e1250627b47e840938bea3a0c29c872108de16742bc4079810a022404180791e2e25b408489010126257c86388870fa602ac49f839b07de24b48699373121d02ae044808500f23c5c4b6809312be431c443882d19760e6c496409380f23c5c084890112da021404480830d0624b4055893b121e024c0ea86f90f9614e4787882312ce172c65d87310be64cac49f4093812601e478b896d0212240434180ab12761c540428089010e085c0a485cd1d06) (q (ReplayFast.packedGroup 6 0x28fc5878011070a1bba0b8d1e923c6053c23c8019073606b43b7815997962a445e6803d19ca3eb20a7c3c907de056481c8111029e253c3b582f7219e39ec002414f82b240e43f5811120ce00940b88019079222e423c8b050736174406d804b0e8a23644058147029d05c61f783c902e105661f783c902b205c615280fa82b30fbca4383c91172419c00c839b060a012c23c8319160a1d1446c880b029f1dbc09289f500224f4458740db874611d200cc7130736006484090672a72125c301894701b63bf48f983d71cb5036e53680da80330064050c70d004900667ed80190d62028407ac3a3029d02863328158803341c400c80a1073604cc00c80f51fb63622050c019014205c207ac73b1a9603d40aa4171873605c200ac05d002905c63b7806b20160042028c0fb02663624723898b13260a7c0e3401993b205c42f289970e260e6c00c83c907de47ac32286ab1b3e0444a70401982e2179429f87130e760e6c8859315262611243218645003224ec3ad90331dee01443ae876111e2103421382ce82ef420443a4171924205c42f2871323d6191498a41718c4a24840b889cf124205c4370892104b6231488541718a7e1c4c83d8645242505ae3b781dc82b742d47bc4157802248cc01e4073867201ca0a9c7211ed9052624591290052178a098ce7104ae39da054c5b50b522e62050cfcb05a5020e1c28c88806f1c340418455089e112405080a9006e33cc41b875d291902a63589088806f028406480830d621c0c32487330e4e1cbc382893b291a27341d1875f006e2fdc0ad40a181061154358893b089e1c341cd87130142284400f8593019253d466b88d101c64c14aab8db50c861522050c70d01061154358893b0892113c38980a10bca3b4c8f581c10262009c375939d0c861b640718a112aad02860a483ef02920fcc04184550e1a4c8406494f50d62113c0a1893b08b602a43899073038a380407181531e1227341d180ed073a01942fc80fb0141054e07183f30ac237bc4e641498106113c22a8a050ed1050e55886ea826311542248ed32aba2432041d31523b21ac449d81310286284466b81490c9a038c0414149a206050ea4686d70d6224ec09891d902860fcc61380e30c9a191c384856701073c2404189cc82873b3c098c7032289032606483f50db24e5a097c5b50021048e5fb945e80ab1c5411f80550cbe159a00fc73107921fac1f790670222207c0e192ef003d04761cd8acd04c21ac49dd95190042047451985cf20a22ea4088861916622684187948d0d7a1b5c19083dd14fd047635893bb00420e6c5668261150e092c508948d077a2c0435e86cd166226841868ba90c321a3c1909187116a22ec1f081af101a1ff498585530fba0b32084c6b104c20724967839b2036016c9dd817514223dd206dd0671fa5000e001913881b3000c3b840d582ce068400640d19cb232a424d81de818b0494262803c81870e8c00640bf957a053403140b9873604945da80110bee2912058c59d10a5027e9d8809f08662df204fd15527622f1204ec5b12745025602e8332811f1c34047809500c6027478b8bc307362b5435a8a8f049e1acc5bf8bc90eae1d545e080b1173210dc62b92e1013e4ab451e8bad0206042c66b8111045207ec0068f39267902c61cd8ad50d6a2a3c1278bc90eaa02c487e9085020610b476a92dd061a199458640b18a4e18247aa85b70ed5027e8b48418813b023c04a86bf00c5025604e852f012a14bc66b8527184e027c73f40ab95aa008451e8bad166e2e644b78721021a11c443188fa813f0e6c38187330e4e37fc4988ad5178228f45868bad04962e641868594813b3c5c5b0408f811e194a04acfa12a79023e7cd8a1108f21dbc5de408982161bda03bc077058e0b246144077983a0b1460f40758ea6102a037c17701a207441048d3700dd01ce6498cb70cb6330200ac015001a0e141cd8094809f04346d7912115d2412c4364039a16e399a00fc1c50386006c0f2400d807227f4006870d14020e6c04a804f06ea007c8859315020610b49ee80be803f1c34500803913fa185c4fd801f0736025404780d500e627ba027c70d140200e44fe861713f6007c006839b012a0c1402780d513dd01ce386800d009e335c039899f007227f43868a01003e00341cd8095011601d479d85ed0452073451a94bc80e70e6c01c870d001a013c1ba899f0a7a28044fe8617003e276c04a897f09ba0a6c514842d07921fac1f7894f2206079c2b1403993f6007c3868a01001a0e6c04a953f00720c14a7a804f004203644f740398736003400f803919221c34039948d077a45148f980c480e71ac484c87f30062422a01cc70d14022654a7a80210c32007c4cf89db001a10b4224845b1fd2216c45881430e1a280414d8a2911960efa00fc00d0bd61c54938899f0e1a28041cd809500d21acc98783d5039a26545df89fd06ea34f401c91a0801b1c341cd8095003e23a4099800d00e6267c359807710da204c05f824b06ea0f8c3f2937d291a11641de8d771dbe453ca948d0880ef27ec006839b003e23a405c89e480e727ec1cd801f11d2279404a8073049602fc408886b224227bc577800c80e700341cd801f11d227944fd80951f6a21144fc8a63013a0e040e68cd71b5e27ba006c00d00ee1d54039899f07a6007c386884514c6) (ReplayFast.packedGroup 6 0x41fc297822901c604dc6a58fb9063606d2032c02f01321d9407d80051dfa010412d8267012e0fcc05a83d50e260e6c8a58ff127ee03c4320875b03ea07b455c840f0a5e1e5c6a58064816b1c4c1cd893b0bda052c32286410ad24fdc9fc4099812e00143b1948c812f0f540178767081608a455c404d9a9606ca020c02f07de4cac3b3804102220fec91c8229025901060028efd005e0fbc3b3932b0e260f2400c839b02fe326c3f58ee3064e1aac8f585f11b6a20d2017c70d0e661cbc3988719000a00641cd80fb004a00dc3b78125005e00f40268c89012e092c020404d800a1ac439d805d01ea013204bc011004a03ec3a286ef11ae26fc5208fd5148500be00280370ede004400c80c90d621cc401280fb0e321c1c23a83bf070242643a2842d17550016017800507aa00641cd8099012e044405d937508f202d43b78125177a2c3c01e801112ca27d205dc39b013202ec04b8019005e11e4002811120e603ec38a848500960314068876f177a2f345c08a91096e334472240d18736408c26840c5812e03ec017847900320e6c38c87310e5e00943b78745024a2ef45878bcd175e2f2c65c88d6817700640648c2c81370f541148ef5013647d447b4097800a02ec2f783d51fda1bec3568e990032025c1f780070452031204bc005017617bc1ea8fed0df61ab474c8019018a08a404d8096818b03e41378283194502ee04c80bb073600bc23c800500321dbc0928bbd161e356c06488ed28f2031c01e920513ea1c544b28010817700bc23c800507aa0e6c37d87310236012c3b7812513ea2ebc6ad91130bda055a04cc70d005e11e4002801901a2046c05d811f025203147c880990452309a04ccf9107ea032c04c80970eaa03dc45740c5873639843b485f30c1203743b780c4825339e4002411f800a39e4002802f023602ec1cd804b01f61c643a288d7102a1cc423c8019023e0f74736411f8ede2c3c4fa803d0cda2eba08dd479000903de1fa8f911eb24d9461340d1800a019e74d86fb0a4a019c4c140c5824a2ef45c089f5179a330c00840bb804a037405a409787aa020e85594bc805f3abc002c02f06e200640028083005e02ec7bc809681771b2c1c740978736012c23c802f000a36747ed81151372335c18c837a805f28441cd80d1003202ec07d8083000a124404784791372031407b81ff0736092c04b8731005d03de23c80bb1372020c002839b0235031623c804b0e7602d407b874511b2202c4328ae70189046e1e98f8f1ed6046c04b40d1942202ec7bc8004812f03ec0128096818b3c6c56440bb945623b4002408381060e6c00c90390fd600140e189c503fd020e002801907de3984297811e806b4bc405d4005806a0f4c35a945f2a321c340358c2d000a20740c1406b87de2892030c061139900d65088479006a018c39d839b1fb601ac041888d027216d4398853d024a2c3c02a8385000a161c93988d119b6040c09d907d031e0342041c06b1fb6284423c839b0ede0494587838507463972035c0351fb6284423c839b1372012c902837a806b3d3c00c803508f23cbc1f78063159653ec03583e5184e020c07d8f3d0da608dc29690a509960da2041c5510d3101aea7d8063159600d479783ef08f200648f486d31b3a182407d8f3d214a14641b440358032478c1f982811d9604d2017c53d00a900661cd8019005e00d4035871501061b343ae87630da62ae4050910b0c621e72050c3a3216d020e0178603014200bc03580c50c0600646578479160a00d40a7839b0ede049401e8b0f147e2ebc04183850906092c3a289e313ea430446f81031e9e018c4288d9f094e2f2a062ca5b01f501ae01a806b000a092c7ed802f0c06053c00c839b018a1b343b186d3004a1dbc092803d0e3a322455c8381216e012a062c019006a01ac002839b04963f6c0178603029e32bc23c8b0511d6025e3b7808381060492035c035005e180c0a78019073601ac65784790ede0494587803d002228fc5d783850c6901ae2968ab880af1d9c2968c26806b0f541cd9479117200bc302806b0452309c10b814f08f2006430188ef004a03ec01a8b050e8a238444b88d9101617a449187670e0a015c2f9839b0aca18440928011011227d2035c39b029e0f5445c8479003201ac017860311de009407d8035160a1d1446c880b0c0a001c613852d02d6040c48b8097221d01ae017860311de009407d803500320e6c1ea88b908f22c143a288d9101618142f4814f018a001c0358c26818b0f542f4802f0c0a08a461389230d6a43c43b3406ba6b6015e081816a806b00641cd9479009500be01788ef23c611e400c802f029e0e6c3b78125161e00d435486cd1f520e14002876507ba092c3818933018900be8f18479029e00641cd80fb005e1dbc0928b0f060a47a41c2801100ae28fc09486ef00c63de452b40578d6a0f4c2f490f10ed21a541fa831d0d4e05a2017d1e3029e00bc02b81ad01f611e400c839b0ede01ac5878a91179a00f48f483850e3e54240ac88270d7a236c80b80250e89015e2f485dd214e177c382854b0a361da464a84cc805f478c0a7839b08f2006407d8057000a092c01789c5038233cc8b98b05004a1dbc0358083961e020c01e40578bce06640b886bd0ed61d94296870500ae309a0ccc39b23c611e400c80fb004631bc012876f00d6)))) (q (q (ReplayFast.packedGroup 6 0x1c43328085002e2eec2fb824b2181021600283a308ea2d145ea839b0d3a056c5e481af03a63e8c1ee803880e3001401283a308ea2d14248839b0d3a057c6d7808f177642040ad400387361a7400280651212292c5ea849100be003402e956f011208643de8189031601c4127824d04a22a7c4488b1d061a076409e8e4f019e10bc001407186e610dc2948b8c80cb0094784405f800a3c5c5d44059864a0ad2028c5af025d010635a83db268a3802012c005004900ce33e8700804b39ec028872700821ccc0128b01162a1c9c3998afb00662c643988b090e5e008438191450e1a10b458e8ee70c32218c0a983bd15d100ce39887270e662c2439780210c66185421b841910d2218c45081530c7a2ba41258a6300e100963938731004a2ed4008872f00421c0c0198bcf228a1c342168bd50c32017a019c727004a1cc45da801100a20c3439780210082185478593a0804b1c9c0288033004a2ddc02c80410e661cbc39887030df6019451985e912d223bca3c83d52a7a43240ae8b31175226840068ba3150e151c0a0824f035a368c1ac8d9680cb2ddc010857f001a3de45a98197174604246ff402580b2014418687270e5e0104399870327c6003401291450d6237fc216824b02ea3b9c4368813065e0e044e6405f8a6a014418680410e3246da012c72700b201449f1800d061a1cbc01080410e661cc4381805f0d9a1aa434f9499004a117403187ff0b4d017e01080b5010e4e8202cc05100661c9c02087310e062e5402f87310e4e2dec3868bbb061a1c9c39780210e661cc438186fb0e0a016451c85e912d22cd48388bb700ca12cc2f081ad0a8e2a2c35a83d32469019618680211ca2297c7bc800d002a4e8a02cccc51c9e1984125805d10d237fc00690c111422edc56d8a5e80670144393872f0042010439987310e321c0c4b7803300b22e54584830d00be46dc30c870d1775017e5bd842d086e45145db405980661c9c398896f00821ccc381805916022c545868afb0bea017c2ab88631e1e2aa43868b1c80bf10b421b91451631016601987270e5e008402f805900ca023c039c19716fd0196393872f0042016430a863300be0144186873112de28c42408063001a0096399802480b31c9c3818059174604746ff40598e4e01645e1808f09221c34358809680b3017c028830d00661c9c398896f0e5e008402087330e321c0c2fa8f03001a01944be80850132187430d86cd00b21aa434f8e85096652640498f1100c6043c082807f01b219ec03940998bea3c0c006830d236e021e7bc87fe810b3edc05a908280cb1c9c028805f0bea3c0c00686b10e6603d202fc05100661c9c398896f0e5e008402087190e0600445c3805f0c321c345ea405f861a46dc2168437228a2f3a019c7270e6225bc028872f0042010439987190e1a019405a80850132004458a8bcf17822f540438033061a1b7c4318a9716d2247c2ac824f001a040c05c807f00bd02164b78b95161202149718a5f10c64bcc2ac800d0206043403f805f14710266393872f00421c3403280b501321ccc5808b19163a1b7c49440b58c2a18645ec409980a20c3403287270e6225bc397802127d621ac04c8a3117323ba45e1409987820196393870d0e6225bc028872f0042010439987190e0618cc35b9357012e2d4c5b880650c320c348a491b6812f1c9c398896f00a21cbc01080410e661c0c6ff91452a3239bc08e842d1206155c431886b10de021c04b8b0925ca2eea04bc46f1e4639cc71285f50ca24fac5864087976a2c545e08cb917a902165848bb7061a281a032cb1926ae2bd2019cb15279a4fac440886b0ab200cca9240518e4e0e6c566873115a21ccc555872f0042010438c870300a22b7c358870d228a1a742168619273e0c4c54a8aae80a30e6c39380650e621cbc02087330e3202140289039155d01461cd87190e4e1cc439787330082019404280210c2a2b3456885351556049418988bd236e2204028911e810b008430a8acd15a214d4555869d0dbe2af40428aaf062646dc294911e810b2b4456680210d3a1b7c55e81110a522b4456680210d3a1b7c55e8c91010e3de402d40658e4e0e6c566873115a21cbc010870329f21ad456f870d0d3a1b7c35f8abc80a31acc398872707362b4438186cd05421a7c6508ad4809b2c745dd89091bd9010639387310e663da40aa80258e5e3de200cc3ef00320f249f840198e1a00940178fd100320fbc9958cf50ecd00be06e801e804b00949bc8e790109009613e8f171cf20574002800d03020fbc1d5839b29ee08b409988e9019a26dc6aa8d7704220b8c1f388330e8d00664b48d44800b00144ce804115de284400c870d004a00bc6758005008229b41cd86b7006e03d402840198e1a00140208a6d005e1c4c00c83c907de4cac3f5817f0ecd01060028041006e0132020c019000a3bf40208f0d005e1c4c1cd86ab0c421a947a9831f2045013607d801900ca17c40028efd259e01040e28f0d07361ac40648a1123624eec07a813311da00143588143009a0ffc03040658032001477e80411e1a00bc389839b012e0fcca3c80650d56188435290231ea5019601780990eca01040028efd04b6099c04b83f3016a0194389839b157245142978b9080cb019401780990eca03ec0028efd0082096c133809707e602d430f86431572) (ReplayFast.packedGroup 6 0x2a641608d5a803b00740684081803a408a03fc01d015901de00e83b480eb007483d4073803a372a038c01d202101be00e80c680d3007491a4063803a08c202fc01d2191014e00e8ce880a30074473404b803a444a024c01d1f89011e3928580806b012c01a4043803a1d6a01ac05d001900ce56f8b19179e2edc2bf8a4680533c5c0028035011e00a4023824b006612441ed86b516cd00d60218bc3011e011c1cd8ad500521b945e08b990152025401a4047803a0124586804707362b540218bc3151e093c0198a1f166e3e7440786670d82023c450809e8093023c023839b15aa010c5e18a8f049e4b7c407885f11420c340198b7f08662b6c5cb84d90042280c5e440478052011602e8034808726740148d5b014a2cdc0198bc116fe00a4047953f0736284438680a917322b545868bc908620c3c3918619273e2eb43618381013a00d6a3c800c806700742338029942200d40148f170066001451e8b0d17862e64186810d1782010c547808f015210d47278661198a0e04436824b249a1f4c4538844808704341278335101e2044450886b011e02a421a832d1c9d00ce002803500523c5c5e180331e2e2f0435a83d3011e03749dd8069175a01cc01040339e2e28f4547824f011e1c345e4861700662dfc21989f10c7900ce04786b3261e4eec59b8033004100d60148005133a00dc01a8f1707361c34a7a8bc9077a008430c8aef015500d678b8bc1133a2a3c3588b0d147a2dfc04681d901ea0032014c39b1e2e001456a401d803a1d3c375401d8052025c1468005012e00a4022801d0516010a00ec035003a00a403f82250ada0312022c01d095a00a201ac01d000a025c0148035051612b4021cc25187e1bf437d8711187619d405d403580521d443a987110e2a1d3c38b803500860b6c023813303fa011453e8d4f00ed011600e80290ea61c5c38a807d2936009c8cc80450e9e0b6c37d8711068e33c403b8998808f1d3c3a9804305b600d43888715008e2662021c711000a00d400687130e2a0124028805f0086300c31b8162808700a4021801d012e1bec38887150e2e4664049949b004e014c1a3815480bf00a400e80970ea21d4c38a874f0e2e0c540498119183605bc60a40518052007404b87150e2e301c0498119182e05bc60740498f4200a201ac035003b025c1d1801c808f300c60282c90001007600e8005012e00a43a887530e221c5438b828d2422011c474805105161cb402f401d800a025c01487530e221c543a7871701c2067c1468ebf0102484400e804905b6017c07e807705ee09bc15c405f8e9e1d4c16d87510e261c4418a8c03180a301c000863705922a62029c76300e9014601487150e2e0674099403580fe00a6014852f0e9e3eba014c6fb006a1c543888f690dfe00a400b80510936017c2c784a500a5017e06787150e221f947b48585017a3022028c03500a22f8406680cf017d014601a87110e2a3da42b68035044a2f7c00b813b00be2fb40288beb0e261c4438a87e5111a066c21a8be30c1e004202fc0350e261bec38887150dfe3da4067858f00be2f7a028c13b006a018c1c081a90cca1d4c38887151ed22bac5fa8407069602e201acbf100521c4c38a803500a230bc61b845d2a4e106c7f984d51802069c9788c13181601c46104051810e005a01acc3b002e127461f40298df61c4438a86ff0052035c00b80350b123da461d849d088100d601480d7002e024407280d901ae00a438987530e2a117427b841b296213540d392f1006a03bc0288c0118161f8403782dd17ea3062077cc21019e300a072c0d7002e00a461784a51861036661e80d7002e00a42528c4081af1bec3b485270a5e1d3c71186ea819f1c4438a8f690ada0892059c529002d01c616480b280531bec37f8bf300522f845f8858d0ae608945ef80c50e261c4438a8071019e066c5f1860b176a0e5c23c40cf8e9e025c375402980522fc4066cbe90ea61c4438a874f0e2e03142b6822517be03bc9d2914b17ba0b6c5f282c913310316388871502a900a60148bf30e221c540ca819117e22f8c5ef860b044a00442b685710aaa3da45f784a917d900a65f5806317e200a42b68225017f02f45ef402997d619945f9802920ae2f7a014cbf12aca2fac33280630e9e040c11281ab1d1a15c4072802917de032ca85848e817b06440c68cca80ef01dc5fe8bf905862fea05cc2f917cd024e0cd81a280a3005c38a80512a2d014e28887510ea61d3c00b8093017a02e42b68053044a0c5205dc659004102e638987150952400a04cc0d7103620ba04bc753067d02460488093894a128461c4091986e021e2518c3e810b00143ff407191d63fda032c00511d1018e38b805d0e261c44025800c80bf014c801404fa222122c2a58148802f3c5c0028063077a005c539899d00c5005e508839b157a02fc59282c1002e2d8457a806329ea1c3401b802116e200945a986190e46057c29b8223144e29b45a440178c7e018c8388063077a284457a830d144e018c5b4814d0e26005c5398b250e1a00dc5b88b530202013c52f40179d0e17a44a5400380be000c78b863300c610d41cd869d000a2f5452589091fea1574434886d1142204c00b805d001a3d3c4898020802f0514a4080908007017c1cd869d000a01945258909000600145ea839b0d3a0e8c23a8b45061e)) (q (ReplayFast.packedGroup 6 0x41cd869d001e292c5ea8003003a008c5a2802f00c62eec58e857f01b60032011c005001e2f54000839b0d3a292c1878023005206bc0168031800a003401a8ab2805b00141d18dcd1e9e3de401c8021002e0f749d891b90761008e002800f0736000400185e500463d3c51593bb11da00b2011c005001e000400183ab037e00141cd869d001e292c0008003061e179429f8021016a4c0c44a8031035a51fc01185f317762f5400b867d0b3a18a40e58610806300141cd869d001e292c0008003061e2f5401883dd0a862eec002853f0bca00047978021016a4c0c3e6889502a200346e683a301423de42068ab9002e085c0194031800a0e6c34e800f0002000c29f85e5061e3e2c1d88035104e4c0c05a8f4f00410076002839b0d3a003c525800100062f541e980dd11222eec58e830d0afe0034a43950f07ba0fd41f780cb168a00741d8882b110a256c1828028803b06b40d78d2b0051003e002800f006200743728ba88063003c372800f044e39e401286b500d24a0c064831d00823d64457400f800a003c5d49479003b00145ea8089003a0e6c34e8e79168a0c3c006919525aa00a40bb8bba801f51e4002839b0d3a2a7ca9f8001049e00c473c8b45003a3e7440788a1001e3cbc3b38d330e0a11ea007c0051cf22d1400e839b0d3a2a7ca9f8001049e3e744048815011200c40068045195e2c742f683dd0ec219b45dd800f0d8614bc2104045800a32bc58e801d1cf22d1480b876b1e522eea018c0051cf22d1400e839b0d3a3e7440788a1101254fc00089230da60fcc0108d33163a049c935401d800a0112009cadb002d00267a58d9e80031c3400e801300322d3c5a08bd900022edc54c839b15be00241c08665006a2c647a780211ef2017c00b88930062016485b8bcf042e2ae4019c59d08d100c6018839b003a002401a8f4f0cca0e042008060806300c41cd801d001200d47a7802117b200045db86651ef2005c2378619148e2b7c00c8b41061e004c5a78a9927e2543c0388bcf1e7a029c5c48a31011a00a40278d1c806300740048665073600d47a78f79002e0e0456f801916820c3c5ec8001176e1d647f280532a1e0c7200ec01307aa00742f7807080132f64000839b00121b047a7803300190026523801300322d3c5a08bd900022edc54c839b15be0084028800913fa373458c8f79002e11bc02f88091f3a51248d48ba3020600c4778824b1c9238dc1648f7b1a5e1df4147405f976e1c845ec8619104622c40a98c9708e22bf43498ba3005214cc0d684b300621782028c39b15be0e8c1c8805080b32edc1cd8adf081a001c52383a304fa01460068b190afe2f3a009c0130033006491c40138e1a004c58c839b15be017c5ec800100a22edca7d803117464f8c7bc89fc80632edc2f28029179e17d4018405180262c6402f839b15be2d041878001176e1a2400b805300a23ed414d8f7b130e01cc124853302da2f3c010859d0c324f3491588270be64cdc1d74053804a1cbc2f2802100522f3c30c8a3080a31ad4a8c8f5907a61ad437a82d880031a24398883119ae030400080531682014404d801d00823d640b4405399ae03049bc837d247101465238689000200a40d780510be600c2028c39b15be0c3c344800100521cc48f1876523d245c458c86bd00420f7439186191f46461c4138a99117a037429b8ba2800320c4398839b000215143019067210247a402891730102458a018cbcf0b820e6c56f805307de00c473d8f2f003e287c7db8021176e2c6405a834080a70e6c56f8b41061e014c0448a47035e01bc01080b500b22bbc5db40598a72016477c406f87362b7c1878f2f0e5e1b4c1ee805702fa20c45db4053979e17040648bd91712014c0108f2f23d21cbc9c8807911da005c9b78ba301ba41cc03740798b824d0418e405387362b7c5a0830f0b8202d40298bb7202a14e402cc7211e09014e05a85c11f6e0e6c56f8b41061e03245ec87311062133c02c86bd195e2c6439190830a6614dc0298ba301ba01be00e81c5137901665c48b6b1e0e14dc0d78ba3148e0374037402d8a7e4c5477b8d51028e13ac85d4001811201a41ea85e900de2d040de811109920164000822703760d6c016400187aa2f3c2f4800d000214fc0438b4102ca06f4088812b26ce132403c4087811201be1d583d5003a012c2f685e9004a01ba00ec39b15be2f3c0438b41169e0c3c00e8bb7011e0244a3c89fd006a024c1148ab9195e2c640ae8141012a1cbc01080b501d200a48859315208e044a04acceb0ece100c6d040938eaa0e6c56f83d5012606b40fd827f020622fc1ee89ca81270e6c56f830f21a2209c40c8eaf16321b240034091979e0f54000937513f9023e5c4839b15be2f6449d8075004a00a47db85f51d0202dc44386bd105a40b43b3401d810e2d3c5e783d50e6233ac047893b00ea00047db89fd0c76089c00e8e410c1e3792047c087169e2d045e7839b15be1d543618cd7070222fc1ee89cb020651e44fe90fd000339ec00040898bde0f54038400182c605845d1839b15be00d40858001010e2d04483923300522edca9c86cd02ed00060b18ba302c20e6c01a8adf153202243de810b1712291c099808d0432039c000818916321df41bc813b0722059a018c3ef1cf24a0c04780310245023e00c8a4c80d30f4c35a8068810f) (q (ReplayFast.packedGroup 6 0x427c4d5401580a6006c0108015085a17ac7e78033146244540144015806e000400d80210cfa1c8c0298f430c7214cc452881318d200341d190410206154c125828f00f6335c0588032802300ac002800f006e000400d8021049e00447bc9479002e19f49d888a3114a218440983350206005402680390e463ae42998d272082014200ac0010e02023c018801e8023001400780370002093c01586890736006c010800d006a4efc1978b970cfa203c40480170ff622dc40a852900220a7c01d8eef233e249c39884d70cae01c40238080801f0014344839b003600840128ceb002a003c006805d00460004127803b008a004497680b28077093c7ce880f101222dc411803a802300f4026801100a1008e358951911da1ac40128f912a325234982800d00360e6c00b87e5026e008c5368a7f07aa14c487f8bf70ec6037c071858903ee37ec18d817b1dca107a011c0931f0a54a49be400f802a006c0108f7928f2005c00780230001003e012824f0cfa4ec444d8823116200ec022800f007100ee18780ae802b00141cd801b0042013c02c8015000200ec01a8f7928f2005c535809b1ff100ee02c8043061e0e6c01f803a808710d421b80170a5201e201fc05900363de4a3c801714d62394037403b80b202744cc9190802b0c3c02c804100a6006c010861907361ac4a4680f50d7a003400a809d13324f4491993b52322203c0198029085a22dc57780750c9a1a3403c94e909ae016a018c001049e1c8c1878619006200a401d880d113e22f42a98a3b02063f0201dc24f053e0c3c3fc8827116a249c1658afd283e4f0c77780d303620f7c7c64031849e0c3c29f85e52606209c45a8afd07963bba015c30f061a0132009c01b004200ec000839b00561aa435a86b3000600c4039806100c600bc189803f07ba0be4a0f8827113e23b4009403f803604840c24031805600c435986a90eae00ec000839b0036008401f8051007a013402180118e460042021c03d003600847bc950f002e335c0cb808c80230c34000824f00061854006803501ce4c2c5cb8039086e0044022403f8076000412786a900061d5c00d8e8500420e6c187829f04ea19f400b8f79001a00d400582ed172e0cbc1458287101e321445b8099233d00c635986b50eae1d541cd803b0002006c010804f00a601e401880911ef2543c00b8cd7032e00ca018c01b00420104391830f073600ec136804307ba102c9f8800d006200cc023803f102d00c6029839b0a86335c0148229006201ba01fc30f0002185440588cd1f4a14cc081803e8087006c01080410e4600ec0008615073609b40e783530206205c44e88cd15b614cc00b8f79007f159404e402b8036546473a803b050a1bac55c802b003614bc07190351fcd00ee00d86b1260a3dda00ec7650ed21af4315401b9ff653ec7978a2b11da0fcc1f786d3291a1efc39791e907364eec00d8f4f0eaa1d5c790800d0a2609148bd80df003a54e4041803b0b0a17e4210813280771cbc210845d1ac50076006839b00ee03b46b1807f0bf1006e3df8f2f23d20e6c753801d0326006caaa8299052e271411c865f211a029200ec8ed05f251c40dc401ba0be45ea008c80f101222843bf81270c79002626a84b3096e00a44a68008801f10d42844005803600141e9899d0d6a061c00687e5001e07240338043010a1174008804903ea07a49088dd28023393401f800b002e0b044228d39051a0a1c6588e2100da0b82007c005007e061c006800b0722006c3f283d3133a1ad41608065026635dc021800f09e63602007c03f0266019401a87e5001a005c0008085086a179c952801100be025400e803b001e0aac09f8d5f03b206b4201808b01a63b24625401b9122012c37283d30d6a006c1d18a4d0456010c7b584f902f2095c3868ffc8037012c002803f001a002c03488452422100c37283d30d6a037c0218f6b1222028c00d8fef0bf101a6025806904763ffca2f4069800a0f4c35a8f6b022d012e372928329120e8c2138122800b0014001804b055e23b2025c11507a60014001804b0d6a09bc2be8a550d4618b403485ef0a4e132a002c52928be1a241e986b50a4e14bc6139283000a268c09882ad00d500161e9804303e2353ca754001800a0002052c00501a90036002800c8077001401d40a1800a05ca04fc00501d5027600280fc80b7001402d409b800a23d2010c0050041025e0029416812b00143a04093800a24f2048c00501e5023e002890a811b001459a4087800a2b42040c00515f501e60028a7a80e700145614071800a2dea037c0051415018e0028aae80c30014555405f800a2c0202cc005150d014e0028a9680a30014595404f800a29a2026c00515d101160028b30808300145304039800a2872019c005151500be0028a52805b001450a401f800a286200ec0051465003e4bc91a8800700141cd869d001e2f5400e8b45005a2ea423a83810006007c031804c80072674001402d80062674002801d168a11d40178bbb17aa003c525839b0d3a018c58e857f018500760028a11003a003400180238d6203d200ec00507361a7418783ab001e2f54525805d020e2acc198802910221f4498c81ad142200145ea800f14960e6c34e8b1d0afe2eec39895390c0645cc8b0851b01021332001c00507361a740008003049e007454f4003800a) (ReplayFast.packedGroup 4 0xc8a111e2e0004386800280030e6c00d80210d1218640028009024a0184031802f012e1c8c1898001004a4a9400e85f3000e00a43018e93010e14d4236922b10e2005c7798f790019001e00d80210e4618641cd8537044647bc25b802d011201ca000c00507360024017806300c20c4c34480970036008430c8013006e000400388310e62002c00e80170c0600a40078e0b00e5003e1cd80630036008430c808900ae00b435e80a1230d001e1cd8005006e0004004806300c20c4c3448097024a006c0108619010e001c00b8a31032e11bc2ce802900e614fc2f285db011238f415e802724da231a003c39b0012021c002806300c20c4c3448097024a006c010861900263de400680e9005206fc2f2853f0a521a2448a800f0a5e23b41e882ff000e03fc0ed85e0801f1af431589228013001400d80210c32004c1cd800f0056004402980410012005c7bc800d001600cc4cd80e90afe00a4037853f07aa027c081891480170e6c01b873119ae14f403e80550525002600280110082014c015800f006e0004009801b00420e6c2488009011251e42f68079001a065c00580330e621082004c49100a6013c01b80010036008430c868900de005403c81971ca212dc00480330052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36065 : (runProg 6 (evenMask 217) (s36065,get4 s36065 0) p36065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h96 h104 h108 h112 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36065 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z704,Z4899,Z704,Z704⟩,⟨(R u96 Z1635 96),(R Z6086 u108 108),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2438,(R (R Z7520 u88 88) u116 116),Z2438,Z2438⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R u84 Z952 84),(R Z5270 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,(R Z6789 u108 108),Z1797,Z1797⟩,Z2680⟩,⟨⟨Z436,Z4043,Z436,Z436⟩,⟨(R (R Z1203 u20 20) u32 32),Z5471,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1977,Z6939,Z1977,Z1977⟩,(R u121 Z2953 121)⟩,⟨⟨Z563,Z4687,Z563,Z563⟩,⟨Z1394,(R Z5732 u112 112),Z1394,Z1394⟩,⟨Z2228,(R Z7148 u108 108),Z2228,Z2228⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z782 u32 32),(R Z4995 u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1695 65),(R Z6386 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z7608 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1038,Z5316,Z1038,Z1038⟩,⟨Z1833,(R (R Z6835 u88 88) u108 108),Z1833,Z1833⟩,(R Z2767 u125 125)⟩,⟨⟨Z478,Z4283,Z478,Z478⟩,⟨(R u121 Z1276 121),Z5523,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),(R Z6978 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z593,Z4787,Z593,Z593⟩,⟨(R u84 Z1434 84),(R Z5772 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2249,Z7228,Z2249,Z2249⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R Z5037 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z6702 u116 116),Z1740,Z1740⟩,⟨Z2593,(R Z7674 u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z321 71),Z3822,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5366 u112 112),Z1076,Z1076⟩,⟨Z1899,(R Z6883 u116 116),Z1899,Z1899⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z503,Z4473,Z503,Z503⟩,⟨Z1339,Z5575,Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z7021,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3090 64)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4819 u112 112),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1496 u125 125),(R Z5821 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z7322,Z2295,Z2295⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z5220,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z6741,Z1761,Z1761⟩,⟨Z2651,(R Z7780 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z3863,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5410,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1951 104),Z6900,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u127 Z2865 127)⟩,⟨⟨Z546,Z4590,Z546,Z546⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨Z2180,Z7083,Z2180,Z2180⟩,(R u127 Z3256 127)⟩,⟨⟨Z682,Z4862,Z682,Z682⟩,⟨Z1565,Z5962,Z1565,Z1565⟩,⟨(R Z2346 u125 125),Z7413,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z714 7),(R Z4930 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6142,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7568,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z5278 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,Z6799,Z1814,Z1814⟩,Z2719⟩,⟨⟨Z453,Z4098,Z453,Z453⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5479,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1995 7),(R Z6955 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z569,Z4715,Z569,Z569⟩,⟨Z1410,Z5741,Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R (R Z7168 u108 108) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z798 96),Z5012,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1703 65),(R Z6450 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z7621 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3793,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1047,Z5322,Z1047,Z1047⟩,⟨(R u104 Z1845 104),(R Z6846 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨Z482,Z4305,Z482,Z482⟩,⟨Z1282,(R Z5535 u112 112),Z1282,Z1282⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z6988 u88 88) u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z597 u108 108),Z4793,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),Z5784,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2253,(R (R Z7246 u88 88) u116 116),Z2253,Z2253⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z6720 u88 88),Z1746,Z1746⟩,⟨(R Z2608 u116 116),(R Z7690 u88 88),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,Z5376,Z1088,Z1088⟩,⟨Z1914,Z6887,Z1914,Z1914⟩,(R Z2851 u63 63)⟩,⟨⟨Z517,Z4505,Z517,Z517⟩,⟨Z1347,Z5661,Z1347,Z1347⟩,⟨(R u121 Z2125 121),(R Z7036 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z652,(R Z4842 u112 112),Z652,Z652⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5833,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7347 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5233,Z909,Z909⟩,⟨Z1765,(R Z6753 u88 88),Z1765,Z1765⟩,⟨Z2657,(R (R Z7813 u108 108) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5429,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1955,Z6910,Z1955,Z1955⟩,(R u120 (R u104 Z2907 104) 120)⟩,⟨⟨Z550,(R Z4622 u112 112),Z550,Z550⟩,⟨Z1379,(R Z5691 u112 112),Z1379,Z1379⟩,⟨Z2187,Z7097,Z2187,Z2187⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z687,(R Z4869 u112 112),Z687,Z687⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5986 u88 88),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u126 Z2384 126),(R Z7435 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4946,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨(R (R Z2476 u40 40) u46 46),Z7588,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩⟩,⟨⟨Z269,Z3757,Z269,Z269⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5292 u112 112),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1818,(R Z6814 u108 108),Z1818,Z1818⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z461,Z4191,Z461,Z461⟩,⟨(R u57 Z1244 57),(R Z5489 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6964,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z575,Z4745,Z575,Z575⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5755,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2240 u108 108),(R Z7200 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R (R Z6526 u88 88) u116 116),Z1723,Z1723⟩,⟨Z2556,(R Z7637 u88 88),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),Z3801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z5352,Z1058,Z1058⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6859 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨Z488,(R Z4342 u112 112),Z488,Z488⟩,⟨(R (R Z1311 u30 30) u58 58),Z5549,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6999 u116 116),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z615,Z4801,Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5797 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,Z7265,Z2257,Z2257⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z884,(R Z5201 u112 112),Z884,Z884⟩,⟨Z1753,Z6731,Z1753,Z1753⟩,⟨Z2617,(R (R Z7716 u88 88) u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z336 7),Z3840,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5388,Z1121,Z1121⟩,⟨(R Z1922 u69 69),Z6891,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u120 Z2855 120)⟩,⟨⟨Z523,Z4539,Z523,Z523⟩,⟨Z1358,Z5668,Z1358,Z1358⟩,⟨Z2138,Z7043,Z2138,Z2138⟩,(R u126 Z3205 126)⟩,⟨⟨Z663,Z4847,Z663,Z663⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5843 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2325,Z7370,Z2325,Z2325⟩,Z3456⟩⟩,⟨⟨⟨Z163,Z3718,Z163,Z163⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1782,(R Z6760 u108 108),Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R Z7827 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5448,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z6925,Z1960,Z1960⟩,(R u57 Z2941 57)⟩,⟨⟨Z554,(R Z4651 u112 112),Z554,Z554⟩,⟨Z1386,Z5703,Z1386,Z1386⟩,⟨Z2194,(R Z7114 u108 108),Z2194,Z2194⟩,Z3317⟩,⟨⟨Z693,(R Z4876 u112 112),Z693,Z693⟩,⟨(R u96 Z1584 96),(R Z6014 u108 108),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2396 u112 112),(R Z7472 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z4964,Z771,Z771⟩,⟨(R u1 Z1678 1),(R Z6334 u108 108),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R Z7593 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5301,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1826,Z6822,Z1826,Z1826⟩,Z2758⟩,⟨⟨Z469,Z4247,Z469,Z469⟩,⟨(R u121 Z1268 121),Z5497,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2018 71),Z6970,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018⟩,⟨⟨Z583,Z4774,Z583,Z583⟩,⟨Z1430,Z5766,Z1430,Z1430⟩,⟨Z2245,(R Z7213 u116 116),Z2245,Z2245⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5027,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,(R Z6622 u116 116),Z1732,Z1732⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7650 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3808,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u69 69),Z5357,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1893,Z6868,Z1893,Z1893⟩,(R u126 Z2816 126)⟩,⟨⟨Z492,Z4386,Z492,Z492⟩,⟨Z1322,(R Z5566 u112 112),Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z7012 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z631,Z4808,Z631,Z631⟩,⟨Z1484,Z5809,Z1484,Z1484⟩,⟨Z2261,(R (R Z7288 u108 108) u116 116),Z2261,Z2261⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u84 Z892 84),Z5212,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z6736,Z1757,Z1757⟩,⟨Z2623,(R Z7752 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u88 88),(R Z5398 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6895,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R Z541 u79 79),Z4558,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1369,Z5675,Z1369,Z1369⟩,⟨(R (R Z2159 u46 46) u58 58),Z7070,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4855,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5858,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z7399,Z2336,Z2336⟩,Z3471⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3727,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z944 84),Z5264,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,Z6781,Z1790,Z1790⟩,⟨Z2665,(R (R Z7849 u108 108) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z4014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5457 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z1965 104),Z6931,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z558,(R Z4666 u112 112),Z558,Z558⟩,⟨Z1390,(R Z5718 u112 112),Z1390,Z1390⟩,⟨Z2210,Z7129,Z2210,Z2210⟩,Z3322⟩,⟨⟨Z700,(R Z4885 u112 112),Z700,Z700⟩,⟨(R u127 Z1592 127),Z6046,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2423,Z7506,Z2423,Z2423⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1638 96),Z6114,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u127 Z2439 127),(R Z7529 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z5271,Z961,Z961⟩,⟨Z1799,(R Z6791 u116 116),Z1799,Z1799⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨Z440,Z4062,Z440,Z440⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R Z5474 u112 112),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1990 7),(R Z6942 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z4702,Z564,Z564⟩,⟨Z1397,(R Z5733 u112 112),Z1397,Z1397⟩,⟨Z2230,(R Z7154 u108 108),Z2230,Z2230⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z783 u32 32),Z4996,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),Z6410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z7612,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3782,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1041,Z5317,Z1041,Z1041⟩,⟨Z1834,(R (R Z6837 u88 88) u116 116),Z1834,Z1834⟩,(R Z2769 u125 125)⟩,⟨⟨Z479,(R Z4286 u112 112),Z479,Z479⟩,⟨(R u121 Z1277 121),(R Z5525 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2057 104),(R Z6980 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z594 u108 108),Z4789,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5777,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2250,(R Z7234 u108 108),Z2250,Z2250⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5038 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6713,Z1741,Z1741⟩,⟨Z2596,Z7675,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨Z1900,Z6884,Z1900,Z1900⟩,(R Z2848 u56 56)⟩,⟨⟨Z509,Z4478,Z509,Z509⟩,⟨Z1340,Z5579,Z1340,Z1340⟩,⟨(R u121 Z2119 121),(R Z7025 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3091⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4824,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1497 u125 125),Z5826,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,Z7333,Z2310,Z2310⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z5225,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,(R Z6744 u108 108),Z1762,Z1762⟩,⟨Z2652,(R (R Z7792 u108 108) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3864,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1137 7),Z5413,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1952 104),Z6903,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u127 Z2866 127)⟩,⟨⟨Z547,(R Z4594 u112 112),Z547,Z547⟩,⟨Z1376,(R Z5687 u112 112),Z1376,Z1376⟩,⟨(R Z2183 u108 108),(R Z7084 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z683,Z4864,Z683,Z683⟩,⟨(R Z1574 u32 32),Z5970,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2347 u125 125),(R Z7423 u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z6154 u108 108),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2461,Z7577,Z2461,Z2461⟩⟩,⟨⟨Z247,Z3752,Z247,Z247⟩,⟨(R u84 Z1004 84),Z5283,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1815,(R Z6804 u116 116),Z1815,Z1815⟩,Z2735⟩,⟨⟨Z456,Z4113,Z456,Z456⟩,⟨Z1235,(R Z5481 u112 112),Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z6957 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z572,Z4734,Z572,Z572⟩,⟨(R (R Z1415 u20 20) u32 32),Z5745,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2237 u108 108),(R Z7191 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z801 96),Z5013,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1704 65),(R Z6478 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7622,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3795,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,Z5325,Z1049,Z1049⟩,⟨Z1848,Z6849,Z1848,Z1848⟩,(R u126 Z2803 126)⟩,⟨⟨Z484,Z4306,Z484,Z484⟩,⟨Z1288,Z5540,Z1288,Z1288⟩,⟨(R u104 Z2069 104),(R (R Z6990 u88 88) u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z598 u108 108),Z4794,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1447,(R Z5789 u112 112),Z1447,Z1447⟩,⟨Z2254,Z7250,Z2254,Z2254⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5052,Z864,Z864⟩,⟨Z1749,Z6724,Z1749,Z1749⟩,⟨Z2611,(R (R Z7695 u88 88) u116 116),Z2611,Z2611⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3833,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5378,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1919 u69 69),Z6888,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u120 Z2852 120)⟩,⟨⟨Z518,Z4506,Z518,Z518⟩,⟨Z1349,Z5663,Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z7038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z653,Z4843,Z653,Z653⟩,⟨(R u126 Z1533 126),(R Z5838 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7356,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z915,Z5248,Z915,Z915⟩,⟨Z1770,Z6754,Z1770,Z1770⟩,⟨Z2658,(R Z7819 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5444,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1956,(R Z6913 u108 108),Z1956,Z1956⟩,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z551,Z4642,Z551,Z551⟩,⟨Z1381,Z5696,Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z7107 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z689,Z4870,Z689,Z689⟩,⟨(R u96 Z1580 96),Z5990,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2391 126),(R (R Z7442 u88 88) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4948,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z6218 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7589,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5293 u112 112),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1820,(R Z6816 u116 116),Z1820,Z1820⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z462,Z4211,Z462,Z462⟩,⟨(R u57 Z1248 57),(R Z5490 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6965,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z577,Z4747,Z577,Z577⟩,⟨(R u96 Z1426 96),Z5757,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2241,Z7203,Z2241,Z2241⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5019,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z6594 u116 116),Z1724,Z1724⟩,⟨Z2560,(R (R Z7639 u88 88) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z3803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1064,Z5353,Z1064,Z1064⟩,⟨Z1871,(R Z6861 u116 116),Z1871,Z1871⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨Z489,Z4362,Z489,Z489⟩,⟨(R Z1312 u58 58),(R Z5552 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2083,(R Z7005 u108 108),Z2083,Z2083⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z620,Z4803,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5798 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2258,(R Z7274 u108 108),Z2258,Z2258⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1754,Z6733,Z1754,Z1754⟩,⟨Z2618,(R (R (R Z7728 u88 88) u108 108) u116 116),Z2618,Z2618⟩⟩,⟨⟨(R u7 Z337 7),Z3841,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u88 88),(R Z5390 u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z1923 u69 69),Z6892,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z529,Z4546,Z529,Z529⟩,⟨Z1363,Z5670,Z1363,Z1363⟩,⟨Z2145,Z7044,Z2145,Z2145⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4849,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5845 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2330,(R Z7373 u108 108),Z2330,Z2330⟩,Z3458⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3719,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),Z5256,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,(R Z6762 u116 116),Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R (R Z7828 u108 108) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4002,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5449,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1961 104),Z6926,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z555,(R Z4654 u112 112),Z555,Z555⟩,⟨Z1387,Z5708,Z1387,Z1387⟩,⟨Z2196,(R Z7118 u88 88),Z2196,Z2196⟩,Z3318⟩,⟨⟨Z695,Z4881,Z695,Z695⟩,⟨(R u127 (R u96 Z1586 96) 127),Z6018,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2401,(R (R Z7484 u108 108) u116 116),Z2401,Z2401⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,(R Z4972 u112 112),Z773,Z773⟩,⟨(R u65 Z1689 65),(R Z6342 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z7594,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z288,Z3775,Z288,Z288⟩,⟨Z1023,Z5303,Z1023,Z1023⟩,⟨Z1827,Z6823,Z1827,Z1827⟩,Z2761⟩,⟨⟨Z470,Z4254,Z470,Z470⟩,⟨(R u121 Z1270 121),Z5501,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),Z6972,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z584,Z4775,Z584,Z584⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5768 u112 112),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2246,Z7217,Z2246,Z2246⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z6638 u108 108),Z1734,Z1734⟩,⟨(R (R Z2582 u54 54) u58 58),Z7661,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3809,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u69 69),Z5358,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1894,(R Z6870 u108 108),Z1894,Z1894⟩,(R u126 Z2818 126)⟩,⟨⟨Z493,(R Z4394 u112 112),Z493,Z493⟩,⟨Z1328,(R Z5567 u112 112),Z1328,Z1328⟩,⟨(R u57 Z2097 57),Z7016,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3071⟩,⟨⟨Z632,Z4811,Z632,Z632⟩,⟨Z1487,Z5812,Z1487,Z1487⟩,⟨Z2262,Z7293,Z2262,Z2262⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3671,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5213,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z6737 u88 88),Z1758,Z1758⟩,⟨Z2632,Z7753,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u88 88),(R Z5399 u112 112),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6897 u108 108),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u127 Z2862 127)⟩,⟨⟨Z543,(R Z4562 u112 112),Z543,Z543⟩,⟨Z1370,Z5676,Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7071 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z679,Z4857,Z679,Z679⟩,⟨(R u126 Z1546 126),Z5864,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),(R Z7400 u88 88),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3729,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),Z5266,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6782 u88 88),Z1791,Z1791⟩,⟨Z2668,(R (R Z7851 u108 108) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R Z4022 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5462,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z1966 104),Z6932,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2949 121)⟩,⟨⟨Z559,(R Z4667 u112 112),Z559,Z559⟩,⟨Z1391,Z5723,Z1391,Z1391⟩,⟨Z2212,(R Z7133 u108 108),Z2212,Z2212⟩,Z3323⟩,⟨⟨Z701,(R Z4887 u112 112),Z701,Z701⟩,⟨(R u127 Z1594 127),Z6054,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2424 u63 63),(R Z7508 u108 108),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z4922,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1644 96),(R Z6126 u88 88),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 Z2441 127),(R Z7548 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5272,Z969,Z969⟩,⟨Z1805,Z6794,Z1805,Z1805⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨Z450,Z4082,Z450,Z450⟩,⟨(R (R Z1205 u20 20) u56 56),Z5475,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1992 7),Z6947,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z565,Z4703,Z565,Z565⟩,⟨Z1398,(R Z5734 u112 112),Z1398,Z1398⟩,⟨Z2233,(R Z7156 u116 116),Z2233,Z2233⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,Z4997,Z795,Z795⟩,⟨(R u65 Z1700 65),(R Z6434 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7614 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,(R Z5320 u112 112),Z1044,Z1044⟩,⟨Z1838,Z6841,Z1838,Z1838⟩,(R Z2770 u125 125)⟩,⟨⟨Z480,Z4291,Z480,Z480⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6981,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z595 u108 108),Z4790,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5779,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2251,(R Z7236 u116 116),Z2251,Z2251⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5040 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6717,Z1743,Z1743⟩,⟨Z2605,(R Z7676 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z328 71),Z3824,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5373,Z1079,Z1079⟩,⟨Z1903,Z6885,Z1903,Z1903⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z514,(R Z4486 u112 112),Z514,Z514⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z7026,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3095 u58 58)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4839,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1498 u125 125),Z5828,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2313,Z7337,Z2313,Z2313⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z5228 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R Z6746 u116 116),Z1763,Z1763⟩,⟨Z2655,(R Z7799 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3866,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1139 7),(R Z5424 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1953 104),Z6905,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u127 Z2868 127)⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨Z1377,(R Z5688 u112 112),Z1377,Z1377⟩,⟨(R Z2185 u108 108),Z7085,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z684,Z4866,Z684,Z684⟩,⟨(R (R Z1576 u32 32) u63 63),Z5974,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u126 Z2380 126),Z7428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4937,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z6162 u116 116),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R u64 Z2464 64),(R Z7578 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z267,Z3754,Z267,Z267⟩,⟨(R u84 Z1010 84),(R Z5285 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1816,Z6808,Z1816,Z1816⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),Z6959,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z573,Z4742,Z573,Z573⟩,⟨(R (R Z1419 u20 20) u32 32),Z5748,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R Z2238 u108 108),Z7192,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z806 u79 79) u112 112),(R Z5014 u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1712,(R Z6486 u116 116),Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z5333 u112 112),Z1051,Z1051⟩,⟨(R u104 Z1851 104),(R Z6852 u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 Z2806 126)⟩,⟨⟨Z485,Z4307,Z485,Z485⟩,⟨Z1302,Z5542,Z1302,Z1302⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6993,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u121 Z3048 121)⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨Z1461,Z5794,Z1461,Z1461⟩,⟨Z2255,(R Z7253 u108 108),Z2255,Z2255⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5193,Z873,Z873⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨(R Z2612 u116 116),(R (R Z7708 u88 88) u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z5380,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1920 u69 69),Z6889,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z519,Z4507,Z519,Z519⟩,⟨Z1352,(R Z5665 u112 112),Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z7040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z654,Z4844,Z654,Z654⟩,⟨(R u126 Z1535 126),(R Z5839 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7360 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨Z156,Z3715,Z156,Z156⟩,⟨Z917,Z5249,Z917,Z917⟩,⟨Z1771,Z6755,Z1771,Z1771⟩,⟨Z2659,(R Z7821 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),(R Z3947 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5445,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z6919,Z1957,Z1957⟩,(R u57 Z2939 57)⟩,⟨⟨Z552,Z4643,Z552,Z552⟩,⟨Z1384,Z5698,Z1384,Z1384⟩,⟨Z2189,Z7108,Z2189,Z2189⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z691,Z4872,Z691,Z691⟩,⟨(R u96 Z1581 96),Z5998,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2393 126),(R Z7464 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z6226 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7590,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z271,Z3760,Z271,Z271⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5294 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1821,Z6817,Z1821,Z1821⟩,Z2748⟩,⟨⟨Z464,(R Z4226 u112 112),Z464,Z464⟩,⟨(R u57 Z1250 57),(R Z5492 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6967 u108 108),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z578,Z4749,Z578,Z578⟩,⟨(R u96 Z1427 96),Z5759,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2243,(R Z7204 u88 88),Z2243,Z2243⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5021,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z6602,Z1726,Z1726⟩,⟨Z2563,(R (R Z7641 u88 88) u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z309 7),Z3805,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,Z5354,Z1067,Z1067⟩,⟨Z1874,(R Z6865 u108 108),Z1874,Z1874⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨Z490,Z4363,Z490,Z490⟩,⟨(R (R Z1313 u30 30) u58 58),Z5557,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z7009,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z621,(R Z4806 u112 112),Z621,Z621⟩,⟨Z1475,(R Z5800 u112 112),Z1475,Z1475⟩,⟨Z2259,(R Z7276 u116 116),Z2259,Z2259⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z5208,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z6734,Z1755,Z1755⟩,⟨Z2619,(R Z7739 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u88 88),Z5395,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1924,Z6893,Z1924,Z1924⟩,(R u120 Z2858 120)⟩,⟨⟨Z535,Z4547,Z535,Z535⟩,⟨Z1364,(R Z5673 u112 112),Z1364,Z1364⟩,⟨Z2151,(R Z7049 u108 108),Z2151,Z2151⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4850,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5848 u112 112),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2332,(R Z7386 u116 116),Z2332,Z2332⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3722,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),Z5258,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z6772,Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R (R Z7838 u108 108) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4006,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5452,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1962 104),(R Z6928 u108 108),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z556,(R Z4655 u112 112),Z556,Z556⟩,⟨Z1388,Z5713,Z1388,Z1388⟩,⟨Z2198,(R Z7122 u88 88),Z2198,Z2198⟩,Z3319⟩,⟨⟨Z696,(R Z4883 u112 112),Z696,Z696⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z6022 u116 116),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2402,Z7491,Z2402,Z2402⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u32 32),Z4977,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R Z7595 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z1027,Z5305,Z1027,Z1027⟩,⟨Z1828,(R Z6827 u116 116),Z1828,Z1828⟩,Z2764⟩,⟨⟨Z473,Z4271,Z473,Z473⟩,⟨(R u121 Z1271 121),Z5504,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2021 71),Z6975,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z586,(R Z4777 u112 112),Z586,Z586⟩,⟨(R u96 Z1432 96),(R Z5769 u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2247,(R Z7223 u108 108),Z2247,Z2247⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z6690 u108 108),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7669 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u69 69),Z5361,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1895,(R Z6878 u108 108),Z1895,Z1895⟩,Z2825⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨Z1336,(R Z5568 u112 112),Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R Z7018 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3088 64)⟩,⟨⟨Z635,Z4816,Z635,Z635⟩,⟨Z1490,(R Z5817 u112 112),Z1490,Z1490⟩,⟨Z2264,(R Z7296 u88 88),Z2264,Z2264⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3674,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5214,Z897,Z897⟩,⟨Z1759,Z6738,Z1759,Z1759⟩,⟨Z2634,(R (R Z7764 u108 108) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5401 u112 112),Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),Z6898,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2863⟩,⟨⟨(R Z544 u79 79),Z4582,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1372,Z5678,Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),Z7072,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u127 Z3254 127)⟩,⟨⟨Z680,Z4859,Z680,Z680⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z7402,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3732,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z5268,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1793,Z6783,Z1793,Z1793⟩,Z2669⟩,⟨⟨(R u65 Z430 65),Z4030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5464,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1969,Z6934,Z1969,Z1969⟩,(R u121 Z2951 121)⟩,⟨⟨Z560,Z4685,Z560,Z560⟩,⟨Z1392,Z5727,Z1392,Z1392⟩,⟨Z2214,(R Z7135 u116 116),Z2214,Z2214⟩,Z3326⟩,⟨⟨Z702,Z4892,Z702,Z702⟩,⟨(R u127 Z1597 127),(R Z6058 u88 88),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2426 u63 63),(R Z7510 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6138,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u127 Z2444 127),(R (R Z7562 u108 108) u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z5275,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,(R Z6795 u88 88),Z1813,Z1813⟩,(R (R Z2692 u20 20) u56 56)⟩,⟨⟨Z452,Z4086,Z452,Z452⟩,⟨(R (R Z1206 u32 32) u56 56),Z5476,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1993 7),Z6953,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z566,Z4714,Z566,Z566⟩,⟨Z1404,(R Z5736 u112 112),Z1404,Z1404⟩,⟨Z2235,(R Z7159 u108 108),Z2235,Z2235⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z796 96),Z5000,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1701 65),(R Z6442 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z7616 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3786,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1046,Z5321,Z1046,Z1046⟩,⟨(R Z1839 u40 40),(R Z6844 u108 108),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2771 u125 125)⟩,⟨⟨Z481,Z4299,Z481,Z481⟩,⟨(R u121 Z1280 121),Z5532,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6986 u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z596 u108 108),(R Z4792 u112 112),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1439 96),Z5781,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2252,(R (R Z7244 u88 88) u108 108),Z2252,Z2252⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6719,Z1744,Z1744⟩,⟨(R Z2607 u116 116),(R (R Z7683 u108 108) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3825,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5375 u112 112),Z1082,Z1082⟩,⟨Z1905,Z6886,Z1905,Z1905⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z515,Z4494,Z515,Z515⟩,⟨Z1346,(R Z5656 u112 112),Z1346,Z1346⟩,⟨(R u121 Z2123 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4840,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1499 u125 125),Z5830,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7339 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z5230,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z6749,Z1764,Z1764⟩,⟨Z2656,(R Z7801 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5425,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1954 104),(R Z6906 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 Z2869 127)⟩,⟨⟨Z549,Z4615,Z549,Z549⟩,⟨Z1378,(R Z5689 u112 112),Z1378,Z1378⟩,⟨(R Z2186 u108 108),Z7089,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z685,Z4868,Z685,Z685⟩,⟨(R (R Z1577 u32 32) u63 63),Z5978,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2382 126),(R Z7432 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R Z4945 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6202,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2473 64),(R Z7587 u88 88),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨(R (R u84 Z1017 84) u88 88),Z5290,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1817,Z6811,Z1817,Z1817⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z5488 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6961,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z574,(R Z4744 u112 112),Z574,Z574⟩,⟨(R u96 Z1421 96),(R Z5754 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2239 u108 108),(R Z7198 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨Z1720,(R (R Z6518 u88 88) u108 108),Z1720,Z1720⟩,⟨(R u121 Z2551 121),(R Z7633 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3800,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,Z5338,Z1053,Z1053⟩,⟨(R u104 Z1857 104),Z6856,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 Z2807 126)⟩,⟨⟨Z487,Z4330,Z487,Z487⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5544 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6994,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z609,Z4797,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5796 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R Z7261 u108 108),Z2256,Z2256⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5198,Z882,Z882⟩,⟨Z1752,(R Z6727 u108 108),Z1752,Z1752⟩,⟨Z2613,(R (R Z7714 u88 88) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3837,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1107,(R Z5383 u112 112),Z1107,Z1107⟩,⟨(R Z1921 u69 69),(R Z6890 u88 88),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u120 Z2854 120)⟩,⟨⟨Z522,Z4531,Z522,Z522⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨Z2136,(R Z7042 u88 88),Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨Z657,Z4845,Z657,Z657⟩,⟨(R u126 Z1536 126),(R Z5841 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2323,(R Z7366 u108 108),Z2323,Z2323⟩,Z3455⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3716,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z928,(R Z5251 u112 112),Z928,Z928⟩,⟨Z1773,Z6757,Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z7822,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5447 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1959,Z6920,Z1959,Z1959⟩,(R u57 Z2940 57)⟩,⟨⟨Z553,(R Z4650 u112 112),Z553,Z553⟩,⟨Z1385,Z5700,Z1385,Z1385⟩,⟨Z2191,Z7112,Z2191,Z2191⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z692,Z4874,Z692,Z692⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6002,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u126 Z2394 126),(R Z7470 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z4959 u112 112),Z758,Z758⟩,⟨(R u1 Z1672 1),Z6318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7591,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5296 u112 112),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1822,(R Z6818 u88 88),Z1822,Z1822⟩,Z2757⟩,⟨⟨Z467,Z4246,Z467,Z467⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R Z6969 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z580,Z4768,Z580,Z580⟩,⟨(R u84 Z1428 84),(R Z5761 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2244,(R Z7211 u108 108),Z2244,Z2244⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R Z5022 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R Z6614 u108 108),Z1729,Z1729⟩,⟨Z2576,Z7645,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),(R Z5356 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1879,(R Z6867 u116 116),Z1879,Z1879⟩,(R u126 Z2815 126)⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),Z5564,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z7010,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z625,Z4807,Z625,Z625⟩,⟨Z1481,Z5805,Z1481,Z1481⟩,⟨Z2260,(R Z7287 u108 108),Z2260,Z2260⟩,Z3427⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨(R u84 Z891 84),Z5210,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6735,Z1756,Z1756⟩,⟨Z2620,(R Z7750 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u88 88),(R Z5397 u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨(R Z540 u79 79),Z4554,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1365,Z5674,Z1365,Z1365⟩,⟨(R (R Z2157 u46 46) u58 58),Z7068,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4852 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5855,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,(R (R Z7393 u108 108) u116 116),Z2334,Z2334⟩,Z3470⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3725,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z943,(R Z5261 u112 112),Z943,Z943⟩,⟨Z1789,Z6779,Z1789,Z1789⟩,⟨(R Z2664 u116 116),(R Z7842 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5454,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z1963 104),(R Z6930 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z557,(R Z4658 u112 112),Z557,Z557⟩,⟨Z1389,Z5715,Z1389,Z1389⟩,⟨Z2207,(R (R Z7124 u88 88) u108 108),Z2207,Z2207⟩,Z3321⟩,⟨⟨Z699,(R Z4884 u112 112),Z699,Z699⟩,⟨Z1590,Z6030,Z1590,Z1590⟩,⟨Z2405,Z7502,Z2405,Z2405⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4994,Z780,Z780⟩,⟨(R u65 Z1694 65),(R Z6358 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z7596,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z1032,Z5308,Z1032,Z1032⟩,⟨Z1832,(R Z6832 u88 88),Z1832,Z1832⟩,(R Z2766 u125 125)⟩,⟨⟨Z476,Z4275,Z476,Z476⟩,⟨(R u121 Z1274 121),Z5522,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z6976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z589,Z4782,Z589,Z589⟩,⟨(R u96 Z1433 96),(R Z5770 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2248,(R Z7227 u88 88),Z2248,Z2248⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R Z5036 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R (R Z6694 u108 108) u116 116),Z1736,Z1736⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7671 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3821,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z5363,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1897,(R (R Z6879 u108 108) u116 116),Z1897,Z1897⟩,Z2837⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨Z1337,(R Z5570 u112 112),Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z7020 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3089 64)⟩,⟨⟨Z644,Z4817,Z644,Z644⟩,⟨(R Z1495 u125 125),(R Z5818 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2266,Z7300,Z2266,Z2266⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z5215 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,Z6739,Z1760,Z1760⟩,⟨Z2637,(R Z7778 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3862,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1132 7),Z5406,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6899 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2864⟩,⟨⟨(R Z545 u79 79),Z4583,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1373,(R Z5680 u112 112),Z1373,Z1373⟩,⟨Z2171,(R Z7078 u108 108),Z2171,Z2171⟩,(R u127 Z3255 127)⟩,⟨⟨Z681,(R Z4861 u112 112),Z681,Z681⟩,⟨Z1564,Z5958,Z1564,Z1564⟩,⟨(R Z2345 u125 125),(R Z7409 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3733,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),Z5269,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1796,Z6786,Z1796,Z1796⟩,Z2674⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1177 u88 88),(R Z5466 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1975,(R Z6935 u88 88),Z1975,Z1975⟩,(R u121 Z2952 121)⟩,⟨⟨Z561,Z4686,Z561,Z561⟩,⟨Z1393,Z5730,Z1393,Z1393⟩,⟨Z2226,(R Z7141 u108 108),Z2226,Z2226⟩,Z3327⟩,⟨⟨Z703,Z4896,Z703,Z703⟩,⟨(R u96 Z1633 96),Z6074,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2427 u63 63),(R (R Z7518 u88 88) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36065 ok36065)
