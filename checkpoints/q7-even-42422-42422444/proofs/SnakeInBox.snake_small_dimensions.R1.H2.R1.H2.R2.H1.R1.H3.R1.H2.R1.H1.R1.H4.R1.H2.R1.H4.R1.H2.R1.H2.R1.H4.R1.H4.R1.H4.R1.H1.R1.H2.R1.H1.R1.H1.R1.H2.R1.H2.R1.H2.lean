import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144000075715657756) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 9371864823832450269238) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 1144046255204073578) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453))) (node (node (lf 112160656171140) (lf 918826691014000680) (lf 112160656171140) (lf 112160656171140)) (node (lf 16510279858) (lf 1144016568390025274) (lf 16510279858) (lf 16510279858)) (node (lf 69825364451407) (lf 134701180551190) (lf 69825364451407) (lf 69825364451407)) (lf 3424597)) (node (node (lf 118757524668552) (lf 1008900881242652716) (lf 118757524668552) (lf 118757524668552)) (node (lf 55531042086981) (lf 1144026463994478664) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129453998121) (lf 1130512369530224682) (lf 62129453998121) (lf 62129453998121)) (lf 112158239719435)) (node (node (lf 127004935774371) (lf 8486466143189543338036) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082885) (lf 116555346903124) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 138004279394398) (lf 2007219) (lf 2007219)) (lf 83570937364504))) (node (node (node (lf 1089541) (lf 7896017203845363302440) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 981884782378696758) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1103478674856214536) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 936857579513495574) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 1008898683561574440) (lf 12013707411) (lf 12013707411)) (node (lf 8120705077) (lf 7822338327135587500096) (lf 8120705077) (lf 8120705077)) (node (lf 6778806341) (lf 16845094934) (lf 6778806341) (lf 6778806341)) (lf 3375457)) (node (node (lf 1843393) (lf 7822239241346715402292) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 1080983764853276744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 1130531061630828592) (lf 7181262891) (lf 7181262891)) (lf 756688306993168408)) (node (node (lf 2751782921) (lf 1035926877456089140) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 117655798054998) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495)) (lf 9371909843336049639448))) (node (node (node (lf 13221666949) (lf 8855256902879259574312) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685160) (lf 100063612059702) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709622509721) (lf 1103509461182251016) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391797) (lf 1044926379995152422) (lf 3391797) (lf 3391797))) (node (node (lf 99516071190661) (lf 6863008545114027376684) (lf 99516071190661) (lf 99516071190661)) (node (lf 137451504287914) (lf 8486466149786613104704) (lf 137451504287914) (lf 137451504287914)) (node (lf 135805324288199) (lf 138004682096666) (lf 135805324288199) (lf 135805324288199)) (lf 3359091)) (node (node (lf 15235080355) (lf 8043645206227906461748) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 8053932104) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 134703328510020) (lf 69826572574799) (lf 69826572574799)) (lf 8855247886883911794712)) (node (node (lf 128104447402121) (lf 8486340043499488362550) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 1035947769116541018) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264484952) (lf 7453367386077380771848) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 756690504137375772))) (node (node (node (lf 92919001325701) (lf 864783495485456424) (lf 92919001325701) (lf 92919001325701)) (node (lf 3557187605) (lf 102261695512634) (lf 3557187605) (lf 3557187605)) (node (lf 14832853205) (lf 1103500665357533196) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))) (node (node (lf 84023517546404981246148614) (lf 864785693569187884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 105561170149440) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1130500274633703462) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 99517413531813) (lf 98964100153396) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979607107) (lf 1035940072535146572) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192074449) (lf 1130522267282505802) (lf 132507192074449) (lf 132507192074449)) (lf 7822284261949826400280)) (node (node (lf 90068884532267569981440010) (lf 9371810780636921724982) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522515988) (lf 1144037459111116896) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075)) (lf 85768618442780)))) (node (node (node (node (lf 548875) (lf 7895981175048344272936) (lf 548875) (lf 548875)) (node (lf 96768634470564) (lf 954863184614424630) (lf 96768634470564) (lf 96768634470564)) (node (lf 135254427492562) (lf 1130480481410842632) (lf 135254427492562) (lf 135254427492562)) (node (lf 3260687) (lf 882786895388655636) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 954855487093506088) (lf 647215) (lf 647215)) (node (lf 4362526773) (lf 1080966173204283450) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401457315920) (lf 138000118136854) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063)) (node (node (lf 1286173) (lf 1080958476085919788) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 116555346772040) (lf 116561924366530) (lf 116561924366530)) (node (lf 108807751488355205487591464) (lf 138000118562858) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 7822122132363240767512)) (node (node (lf 126455112851618) (lf 9371909858729212428340) (lf 126455112851618) (lf 126455112851618)) (node (lf 121510062301381) (lf 1080980466318524500) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603)) (lf 7896161310237346398232))) (node (node (node (lf 4630585349) (lf 810740299017388072) (lf 4630585349) (lf 4630585349)) (node (lf 91880723694654925561987088) (lf 1008906380142968886) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 1044953867785797658) (lf 3162407) (lf 3162407))) (node (node (lf 29139004497941) (lf 92367030616104) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362412057) (lf 8855355995265201438784) (lf 4362412057) (lf 4362412057)) (node (lf 13134550210374361710628) (lf 137999715434522) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3514795)) (node (node (lf 15101075609) (lf 819754094939258932) (lf 15101075609) (lf 15101075609)) (node (lf 126458200121538) (lf 123153356161096) (lf 126458200121538) (lf 126458200121538)) (node (lf 876621) (lf 138001997414462) (lf 876621) (lf 876621)) (lf 6715389545532692463640)) (node (node (lf 26940786647049) (lf 98964100431924) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 117655798104150) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 6494001586253917896712) (lf 8523800663) (lf 8523800663)) (lf 1008889886126374936))) (node (node (node (lf 188423) (lf 837761896781660200) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 1144014369366933558) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905638552) (lf 1103463281961631756) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3309881) (lf 1044928579018407978) (lf 3309881) (lf 3309881))) (node (node (lf 117110136348821) (lf 819749697295401004) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576148527) (lf 9371909865326282195008) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941383) (lf 134701180764196) (lf 135805726941383) (lf 135805726941383)) (lf 3539315)) (node (node (lf 1351717) (lf 864790091615698996) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 139646433427528) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332299202606) (lf 1130534361507938372) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 819738699897421848)) (node (node (lf 128104984289417) (lf 9371783759039157452854) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107619411) (lf 1144034160576118874) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 7674737322161552801800) (lf 2056413) (lf 2056413)) (lf 7896017197248293535772))) (node (node (node (lf 11275534473) (lf 963862685005971496) (lf 11275534473) (lf 11275534473)) (node (lf 134152566751396) (lf 8855355991966666555450) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3293511) (lf 8560262135479863541828) (lf 3293511) (lf 3293511))) (node (node (lf 13745439023113) (lf 1035922479140896812) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1080969471202246720) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 1130512369261789222) (lf 62129454243913) (lf 62129454243913)) (lf 3506559)) (node (node (lf 810742502202319010) (lf 918833286741590068) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291233317385788735498) (lf 1144026463994724428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124957392) (lf 1103500669920936016) (lf 132507124957392) (lf 132507124957392)) (lf 8486367048604578218008)) (node (node (lf 12483657899) (lf 1008906378532159542) (lf 12483657899) (lf 12483657899)) (node (lf 121510330671253) (lf 1144040757645852772) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 666609714825691148) (lf 3260675) (lf 3260675)) (lf 954848889621086236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711501998358568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 963870382929657910) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 134699301421064) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7969786154746709934100) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 8265105207707556298792) (lf 5435957261) (lf 5435957261)) (node (lf 4362526761) (lf 963875879145504832) (lf 4362526761) (lf 4362526761)) (node (lf 15101305041) (lf 134703328296982) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 10537312397) (lf 1080958476085968940) (lf 10537312397) (lf 10537312397)) (node (lf 116561924366468) (lf 1008923970718318664) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957033582760) (lf 1103489672657010736) (lf 131957033582760) (lf 131957033582760)) (lf 6346436649659320827928)) (node (node (lf 1384489) (lf 1008905279289163828) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 981902373625217110) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 7231754255613330292744) (lf 1859795) (lf 1859795)) (lf 8855392002071987912728))) (node (node (node (lf 9463472261) (lf 6863008542915004121128) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491159056) (lf 1080963973644058678) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865689) (lf 1103492968507588616) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 8560262117887677497380) (lf 3309863) (lf 3309863))) (node (node (lf 46732801187861) (lf 1144006672785424424) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056562061215858712) (lf 954868680830386240) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 57731273252903) (lf 16844832794) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 2885984291) (lf 9371765743541136310324) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 131948912345160) (lf 48933166964805) (lf 48933166964805)) (node (lf 925741) (lf 16845094974) (lf 925741) (lf 925741)) (lf 774702706844860440)) (node (node (lf 7046832169) (lf 7084387493895012302902) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 1144031961552978006) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 7969759126551875895304) (lf 7986667575) (lf 7986667575)) (lf 83569998069784))) (node (node (node (lf 40133852274697) (lf 7822284270745919422504) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170899) (lf 864793389747929146) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162431) (lf 972885277557686334) (lf 3162431) (lf 3162431))) (node (node (lf 7822230220957885309074) (lf 7084387488397454164012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11732696719620923932718) (lf 981890279936835648) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 9076870068535266394310) (lf 1130514568150859812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633)) (node (node (lf 55528894308389) (lf 918833285130944564) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 9371927886321861476428) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108085478) (lf 1103500669249847366) (lf 16108085478) (lf 16108085478)) (lf 819738703118647320)) (node (node (lf 1044928033423917192) (lf 7896071254737473241142) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916691) (lf 1035951066443448416) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 7969930263337716285448) (lf 69826438225983) (lf 69826438225983)) (lf 7896026204447548293148))) (node (node (node (lf 614411) (lf 1035920280117641256) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 9371909862027747311674) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 1130496974890811412) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 8560262136579375169606) (lf 3195211) (lf 3195211))) (node (node (lf 5972893719) (lf 918828889097732140) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 9372026958916594040896) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1103500667102363686) (lf 66528037642341) (lf 66528037642341)) (lf 864785690750451719)) (node (node (lf 810742502202318980) (lf 7896161325630509187124) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14631403723) (lf 8265105231896812109908) (lf 14631403723) (lf 14631403723)) (node (lf 132506722107568) (lf 1103509466014089296) (lf 132506722107568) (lf 132506722107568)) (lf 9371810764144247308312)) (node (node (lf 26941055131685) (lf 100063611781174) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 131949449314404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7674512144379207122956) (lf 3514795) (lf 3514795)) (lf 1008892086491807772)))) (node (node (node (node (lf 1335443) (lf 6862999535715749363752) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 981884781036519478) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 1103473177297993736) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 6308741142) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 981877084857778216) (lf 1204243) (lf 1204243)) (node (lf 8120623145) (lf 105560230395968) (lf 8120623145) (lf 8120623145)) (node (lf 7181492323) (lf 138002265882646) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 1581213) (lf 6863008549512073887796) (lf 1581213) (lf 1581213)) (node (lf 98530627489893313900199942) (lf 1144031961552699464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 1103496269726875696) (lf 7449960547) (lf 7449960547)) (lf 756688305114120216)) (node (node (lf 57727112241189) (lf 98963160858676) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 1008923972329013334) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7969660047360073564168) (lf 2007253) (lf 2007253)) (lf 963853889852588056))) (node (node (node (lf 10000375941) (lf 7822239234749645635624) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607913) (lf 8855473083357955145782) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426767385) (lf 1103500665089097736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309867) (lf 91265773846566) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626131) (lf 810742497637990444) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629418) (lf 9371900858127027437632) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108608643271) (lf 138002668584986) (lf 128108608643271) (lf 128108608643271)) (lf 3342697)) (node (node (lf 12013838499) (lf 864790089333997620) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 1080990361923141704) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 1130514570298343492) (lf 1957999) (lf 1957999)) (lf 7822230218754297856024)) (node (node (lf 92919941079177) (lf 7896044233139708969014) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430988) (lf 119853881786458) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781975) (lf 891787497708175368) (lf 16577781975) (lf 16577781975)) (lf 9371981900930087698456))) (node (node (node (lf 79791760533807327459983364) (lf 864783494143279144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550824099) (lf 918836583665827898) (lf 12550824099) (lf 12550824099)) (node (lf 1126020867820241098) (lf 137998105034764) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 1044953867785797694) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 9371783753541599313964) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592305) (lf 1008911877701107776) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 137999715909668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539321)) (node (node (lf 88255274414891845003001860) (lf 98962757976116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527523827993837576) (lf 112157300392012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385)) (lf 837753100688637976)) (node (node (lf 58827831877675) (lf 8486367065097252634678) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 1144037459110953056) (lf 14698569923) (lf 14698569923)) (node (lf 140204511772910) (lf 8781623031379431981064) (lf 140204511772910) (lf 140204511772910)) (lf 7896071240443822080028))) (node (node (node (lf 81000834017446539126980612) (lf 1144006672785145896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691307031) (lf 9371927876426256826426) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701915) (lf 1103500665894404116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244369) (lf 1044953867785846872) (lf 3244369) (lf 3244369))) (node (node (lf 10268876937) (lf 963864885371519020) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 112156897542216) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1130534359494672422) (lf 66527500738601) (lf 66527500738601)) (lf 864791188308672523)) (node (node (lf 88859811120682653817520134) (lf 8855392017465150701620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 1008922871475208276) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 138003205570648) (lf 2023669) (lf 2023669)) (lf 83569595187224)) (node (node (lf 3020251173) (lf 8486421108292781178934) (lf 3020251173) (lf 3020251173)) (node (lf 52232775720983) (lf 1144040757645885542) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449)) (lf 85769960849436))))) (node (node (node (node (node (lf 155653) (lf 1080949680529866780) (lf 155653) (lf 155653)) (node (lf 97318390292621) (lf 7896161326730020814902) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 139646433427562) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 7969759128750899150860) (lf 3162383) (lf 3162383))) (node (node (lf 112161730035853) (lf 7896161319033439420456) (lf 112161730035853) (lf 112161730035853)) (node (lf 135252212596902) (lf 1035930175990972474) (lf 135252212596902) (lf 135252212596902)) (node (lf 12913288357382577635406) (lf 137999715434518) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473749)) (node (node (lf 50031738724379) (lf 1008900881645305900) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 963886874261880904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 1130514568553513002) (lf 66527500509225) (lf 66527500509225)) (lf 8053882891)) (node (node (lf 127005875314855) (lf 963869283418030132) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301387) (lf 1080980466318475348) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056439) (lf 134706147213406) (lf 2056439) (lf 2056439)) (lf 918817893578801176))) (node (node (node (lf 872488965) (lf 8043591156435308150824) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 9371927874227233570870) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 1130500272620437512) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 936859778536783894) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1035920280117870632) (lf 14161191059) (lf 14161191059)) (node (lf 3557105689) (lf 8043699256020504772672) (lf 3557105689) (lf 3557105689)) (node (lf 7047258181) (lf 134705744510998) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 12953297049) (lf 7896026217641687826484) (lf 12953297049) (lf 12953297049)) (node (lf 127008023044291) (lf 1144034160575987784) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459)) (lf 756688307395821592)) (node (node (lf 7046766631) (lf 1035926878395613236) (lf 7046766631) (lf 7046766631)) (node (lf 6375989323) (lf 1035945569153761366) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479)) (lf 8265123213309972791320))) (node (node (node (lf 13221798021) (lf 819747499211669544) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1144014369366818870) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 1130531058946473992) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522869) (lf 7969786166841337839658) (lf 3522869) (lf 3522869))) (node (node (lf 117108257235077) (lf 7084369473998944649260) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244535) (lf 963875880487796800) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608413863) (lf 1103473179177041956) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 139646433312840) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 138001863393348) (lf 69826438324327) (lf 69826438324327)) (lf 810731503863889944)) (node (node (lf 97318121808009) (lf 837769593363054646) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107603027) (lf 9371981937213971415130) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 7674728314962298044424) (lf 2089211) (lf 2089211)) (lf 7895963154052764991516))) (node (node (node (lf 92369178402948) (lf 9371810772940340330536) (lf 92369178402948) (lf 92369178402948)) (node (lf 3557072917) (lf 1080966172667084858) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 134699570413580) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 7969930296323065118788) (lf 3211591) (lf 3211591))) (node (node (lf 10256777044238889312262) (lf 864785694508711980) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5033730115) (lf 1144019866924908608) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 134701314981926) (lf 57731273498697) (lf 57731273498697)) (lf 3383707)) (node (node (lf 95119098552453) (lf 1144013269854912564) (lf 95119098552453) (lf 95119098552453)) (node (lf 99739700883462732043010058) (lf 9371981929517390020684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074417) (lf 138002266046538) (lf 132507192074417) (lf 132507192074417)) (lf 7896071238244798824472)) (node (node (lf 102815948431523) (lf 918834384642572342) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522401300) (lf 126450951569508) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139)) (lf 85769960620060)))) (node (node (node (node (lf 286739) (lf 8043555127638289121320) (lf 286739) (lf 286739)) (node (lf 96768634470540) (lf 9371900852629469298742) (lf 96768634470540) (lf 96768634470540)) (node (lf 1108004270019068102) (lf 1103463281693196296) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293455) (lf 972858889278242836) (lf 3293455) (lf 3293455))) (node (node (lf 9961593105863934033926) (lf 954855488033030184) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3691421737) (lf 1144016568390189114) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818520) (lf 138000520839190) (lf 193520556818520) (lf 193520556818520)) (lf 3408215)) (node (node (lf 15944730714125) (lf 94566053871660) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1080980466318344264) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789404841) (lf 1130531061228175402) (lf 132506789404841) (lf 132506789404841)) (lf 7895909108658213191704)) (node (node (lf 1035927981128999074) (lf 981883681524891700) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724033677) (lf 116556286476372) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 6051162634893771505672) (lf 2056419) (lf 2056419)) (lf 8265096191712208519192))) (node (node (node (lf 1409392645) (lf 8855247895680004816936) (lf 1409392645) (lf 1409392645)) (node (lf 91882494649641645491191848) (lf 9371954895824997842998) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287332377) (lf 1130511267736879112) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 1144006672785375272) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705065) (lf 918839885153534016) (lf 8120705065) (lf 8120705065)) (node (lf 1892455) (lf 137999849668634) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 123158188490904) (lf 819754095341912116) (lf 123158188490904) (lf 123158188490904)) (node (lf 15436792007) (lf 1144037459110920264) (lf 15436792007) (lf 15436792007)) (node (lf 876589) (lf 138002265882686) (lf 876589) (lf 876589)) (lf 774702703623634968)) (node (node (lf 2751766537) (lf 1144013269855191092) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 1144031961552863318) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 7969741112153366380552) (lf 8523800631) (lf 8523800631)) (lf 1008889887468552216))) (node (node (node (lf 319495) (lf 837761897721184296) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 7822284280641524072506) (lf 12282405043) (lf 12282405043)) (node (lf 119311374647448) (lf 1130484879725854732) (lf 119311374647448) (lf 119311374647448)) (node (lf 3359035) (lf 8560262124484747264048) (lf 3359035) (lf 3359035))) (node (node (lf 117110136283269) (lf 8855256905078282829868) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 981890278594658368) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 137999715647524) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 55528894275619) (lf 8855301945472603127860) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 954875279242330188) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735783) (lf 1130514570432561222) (lf 140203907735783) (lf 140203907735783)) (lf 819738701776470040)) (node (node (lf 792726454291169416) (lf 864791188845625398) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 1080983765390327898) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 7969885227341442498568) (lf 2007261) (lf 2007261)) (lf 810733701544968220))) (node (node (node (lf 106507) (lf 981877083783888936) (lf 106507) (lf 106507)) (node (lf 134152566751380) (lf 9371900854828492554298) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101304989) (lf 137998641578004) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 7969930297422576746566) (lf 3342663) (lf 3342663))) (node (node (lf 1677910037) (lf 94565114118188) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 105561170198592) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017)) (lf 819747494782369803)) (node (node (lf 774711505958748292) (lf 918833287144243252) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410282221763) (lf 1080976068808933452) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124957360) (lf 1130522267685158992) (lf 132507124957360) (lf 132507124957360)) (lf 864774698452910104)) (node (node (lf 102266125508770) (lf 100062269603894) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834406084) (lf 131948912394340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443)) (lf 954848890963263516)))) (node (node (node (node (lf 1204357) (lf 774711502937882664) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 963870383869182006) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 137997836304392) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 8560262109091584475156) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 963862685945610280) (lf 3288473609) (lf 3288473609)) (node (lf 4362526745) (lf 1008911876090298432) (lf 4362526745) (lf 4362526745)) (node (lf 15101272273) (lf 138001863180310) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 121506572181645) (lf 94566053920812) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 117654455763016) (lf 1630279) (lf 1630279)) (node (lf 15638249640) (lf 1130512369932877872) (lf 15638249640) (lf 15638249640)) (lf 6641584554839210524696)) (node (node (lf 26940786663461) (lf 1008905279691817012) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 981902374564741206) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 7453115184498247565320) (lf 1859763) (lf 1859763)) (lf 954846691940007960))) (node (node (node (lf 10000343173) (lf 7084369471799921393704) (lf 10000343173) (lf 10000343173)) (node (lf 106114751766697) (lf 100063612010550) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769417) (lf 1130514566271811592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 7969786164642314584102) (lf 3326247) (lf 3326247))) (node (node (lf 83417800140907063963435012) (lf 1080956277599633448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308769138040963096) (lf 954868681233039424) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 61029808136231) (lf 138001863180314) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 2886000675) (lf 8043618184630142189620) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 8053882952) (lf 57729259987013) (lf 57729259987013)) (node (lf 827469) (lf 138004279394366) (lf 827469) (lf 827469)) (lf 6715425574329711493144)) (node (node (lf 57727649128457) (lf 837769591081353270) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901283135817486237712) (lf 1008926170010091610) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783975) (lf 7969786148149640167432) (lf 17114783975) (lf 17114783975)) (lf 1080947480969642008))) (node (node (node (lf 40134926016521) (lf 7896071247040891846696) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550856883) (lf 864793390150582330) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 936857579513495614) (lf 3244351) (lf 3244351))) (node (node (lf 7822230218758660702340) (lf 837764093523214380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11732696719620923899950) (lf 9371927879724791709760) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 9076870068535266394278) (lf 1103496268921569316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)) (node (node (lf 55528894341157) (lf 954862082686779444) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 1008918473428697164) (lf 57729796874249) (lf 57729796874249)) (node (lf 17047617775) (lf 134703462727750) (lf 17047617775) (lf 17047617775)) (lf 9371765728147973521432)) (node (node (lf 1044931881915957384) (lf 8043645207327418089526) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698602707) (lf 123152416669792) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 8560226073697495678984) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 819740900799725596))) (node (node (node (lf 1155085) (lf 92366090862632) (lf 1155085) (lf 1155085)) (node (lf 3691405335) (lf 8265123232001670463546) (lf 3691405335) (lf 3691405335)) (node (lf 8265136760400524181660) (lf 137998641905684) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244363) (lf 8781695123058330501190) (lf 3244363) (lf 3244363))) (node (node (lf 1677893641) (lf 954857685714108460) (lf 1677893641) (lf 1677893641)) (node (lf 15235342531) (lf 1144019866925072448) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 137999850127398) (lf 62129454227529) (lf 62129454227529)) (lf 819754091852234763)) (node (node (lf 1368103) (lf 8265096207105371308084) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 963886875604074580) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 1130531063778312272) (lf 811091) (lf 811091)) (lf 954846689523990552)) (node (node (lf 26941055131661) (lf 1144014369366540342) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1144046255204073572) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761)) (lf 1035913683048103964)))) (node (node (node (node (lf 1597587) (lf 7084360464600666636328) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 8486484158687564480566) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 1130494775062216712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 891820483057057814) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 981877085797302312) (lf 1543675923) (lf 1543675923)) (node (lf 8120623129) (lf 1080969471201968192) (lf 8120623129) (lf 8120623129)) (node (lf 15504007363) (lf 134704133701654) (lf 15504007363) (lf 15504007363)) (lf 3244383)) (node (node (lf 1843357) (lf 7084369478396991160372) (lf 1843357) (lf 1843357)) (node (lf 98531217785703672605851654) (lf 1008926169741606984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 1103500667773452336) (lf 7449960523) (lf 7449960523)) (lf 7527028270378879615000)) (node (node (lf 3288670247) (lf 1080962874132430900) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 1035945568885309526) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 74770951618568) (lf 2007221) (lf 2007221)) (lf 963853890255241240))) (node (node (node (lf 11074117765) (lf 8043600163634562908200) (lf 11074117765) (lf 11074117765)) (node (lf 105564995944616) (lf 1035927977907241014) (lf 105564995944616) (lf 105564995944616)) (node (lf 103972048137830297584074776) (lf 1130522262853320712) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178801) (lf 7969876236634862157862) (lf 3178801) (lf 3178801))) (node (node (lf 117110136283283) (lf 810742498040643628) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 8043744292016778559552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108608643239) (lf 138003205521434) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 126451891093576) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 1103496271069052996) (lf 62129856929895) (lf 62129856929895)) (lf 7896017195049270280216)) (node (node (lf 128104447402149) (lf 8043618185729653817398) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097868) (lf 1080983764853358682) (lf 15034097868) (lf 15034097868)) (node (lf 16577781943) (lf 936823494652968968) (lf 16577781943) (lf 16577781943)) (lf 83570937643032))) (node (node (node (lf 79791760605864921497911300) (lf 8486367057400671240232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550824083) (lf 963872580610621498) (lf 12550824083) (lf 12550824083)) (node (lf 137453719216338) (lf 1130511268005314572) (lf 137453719216338) (lf 137453719216338)) (node (lf 3522881) (lf 1071984262045827134) (lf 3522881) (lf 3522881))) (node (node (lf 10256632912558071889926) (lf 864785691287486508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926223028272) (lf 1035933474257403968) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 1103509463061299236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 95119098552483) (lf 1035926877187407924) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 1080976068271964236) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489)) (lf 9371783742546483036184)) (node (node (lf 90067113590792198824411146) (lf 864791191127326774) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1035951067651424352) (lf 14698569875) (lf 14698569875)) (node (lf 140204511772910) (lf 1044909887320735752) (lf 140204511772910) (lf 140204511772910)) (lf 864776897073512476))) (node (node (node (lf 112711552835717) (lf 7822338313941447966760) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 1035930175722520634) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 137998642167828) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342673) (lf 8781695132953935151192) (lf 3342673) (lf 3342673))) (node (node (lf 14563877013) (lf 981879283478380588) (lf 14563877013) (lf 14563877013)) (node (lf 46734412161093) (lf 1035940071326974024) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 1130500274902138922) (lf 57731139051561) (lf 57731139051561)) (lf 100062269456395)) (node (node (lf 88859811120685952419553286) (lf 954862085102796852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 1008922871877861460) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1103509466550960216) (lf 2056437) (lf 2056437)) (lf 1035911484024619032)) (node (node (lf 26941055082509) (lf 918834386655871030) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1080990362460094566) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 882782497342144524) (lf 3326217) (lf 3326217)) (lf 1035913684256079900))))) (node (node (node (node (node (lf 286725) (lf 1144000075715772444) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 954863183272247350) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 1144046255204139120) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535))) (node (node (lf 385041) (lf 8265096200508301541416) (lf 385041) (lf 385041)) (node (lf 16510279846) (lf 102262635315258) (lf 16510279846) (lf 16510279846)) (node (lf 1843297) (lf 134701314785302) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 10404224881745549475850) (lf 1035922479141126188) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 117111747289283) (lf 1008922871206674504) (lf 117111747289283) (lf 117111747289283)) (node (lf 108807456308923179341512744) (lf 1130517867088445482) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 8053932043)) (node (node (lf 127005875298467) (lf 8855401024664405458996) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 116556286427220) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 138004682096734) (lf 2023651) (lf 2023651)) (lf 8855355973274968883224))) (node (node (node (lf 1409359877) (lf 810740298614734888) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1008906378800791606) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 134699301715976) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522845) (lf 1044953867785797654) (lf 3522845) (lf 3522845))) (node (node (lf 115460667506835) (lf 92366091092008) (lf 115460667506835) (lf 115460667506835)) (node (lf 8120606761) (lf 918839883811356736) (lf 8120606761) (lf 8120606761)) (node (lf 57731139018789) (lf 138004279394326) (lf 57731139018789) (lf 57731139018789)) (lf 3440993)) (node (node (lf 15100780697) (lf 8043600170231632674868) (lf 15100780697) (lf 15100780697)) (node (lf 14362927298) (lf 123152013983816) (lf 14362927298) (lf 14362927298)) (node (lf 925803) (lf 134703328297022) (lf 925803) (lf 925803)) (lf 8855193843688383250456)) (node (node (lf 57727112241161) (lf 9371981916323250487348) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 1035945570093285462) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447)) (lf 981868288362102808))) (node (node (node (lf 7231862348606289805445) (lf 9371765736944066543656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 1080963974181027894) (lf 3691421747) (lf 3691421747)) (node (lf 123159866687700) (lf 1103512759717183496) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178809) (lf 7969885246033140170794) (lf 3178809) (lf 3178809))) (node (node (lf 117110136316053) (lf 819749695013699628) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956091) (lf 8855401031261475225664) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526567) (lf 1130496975964553252) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 15235113123) (lf 864790091213045812) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 131949449314376) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 1103509465208782916) (lf 69826438324303) (lf 69826438324303)) (lf 6863008534118911098904)) (node (node (lf 128104984289445) (lf 8855274924974350483510) (lf 128104984289445) (lf 128104984289445)) (node (lf 5704933443) (lf 1080983764853407834) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 7969876220142187741192) (lf 2056411) (lf 2056411)) (lf 756690506419077148))) (node (node (node (lf 10201669764) (lf 918826688061177896) (lf 10201669764) (lf 10201669764)) (node (lf 1387137825643986964) (lf 1144016568389795898) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853149) (lf 137998105296908) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 8560226106682844512324) (lf 3227975) (lf 3227975))) (node (node (lf 10256777044238822162438) (lf 9371810775139363586092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033746499) (lf 1035933474525855808) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 137999849865254) (lf 57731273498665) (lf 57731273498665)) (lf 3408255)) (node (node (lf 99517145063557) (lf 7822338320538517733428) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 1080976068272013388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507191877809) (lf 1130531063375659082) (lf 132507191877809) (lf 132507191877809)) (lf 8265006119719660945432)) (node (node (lf 102266125508770) (lf 954863182198407222) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510330785941) (lf 1080990361923141732) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907)) (lf 918820092602056732)))) (node (node (node (node (lf 548883) (lf 8264916056523206393896) (lf 548883) (lf 548883)) (node (lf 95119165653132) (lf 8043744286519220420662) (lf 95119165653132) (lf 95119165653132)) (node (lf 135254427492550) (lf 134699301388296) (lf 135254427492550) (lf 135254427492550)) (node (lf 3326223) (lf 7969732111551181389844) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 9371900844932887904296) (lf 1140957193) (lf 1140957193)) (node (lf 3691421721) (lf 918839882200711232) (lf 3691421721) (lf 3691421721)) (node (lf 193520556769360) (lf 16442179606) (lf 193520556769360) (lf 193520556769360)) (lf 3490135)) (node (node (lf 156132597514260) (lf 1144008871808630828) (lf 156132597514260) (lf 156132597514260)) (node (lf 112163408068740) (lf 116556286296136) (lf 112163408068740) (lf 112163408068740)) (node (lf 16108036326) (lf 1130534359763107882) (lf 16108036326) (lf 16108036326)) (lf 702645111464624152)) (node (node (lf 126456052383911) (lf 981883681927544884) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793800333) (lf 1080980466855444564) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403)) (lf 954846690597830680))) (node (node (node (lf 2483134469) (lf 810740299956912168) (lf 2483134469) (lf 2483134469)) (node (lf 91882494582086001678942224) (lf 1035927976699265078) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865737) (lf 1103490769484300296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 7969759141945038684196) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 1035920281325846568) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705049) (lf 7896161332227578953792) (lf 8120705049) (lf 8120705049)) (node (lf 61029942616135) (lf 138000118136858) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 126458200121538) (lf 126450683117640) (lf 126458200121538) (lf 126458200121538)) (node (lf 925797) (lf 138002668585022) (lf 925797) (lf 925797)) (lf 774702705502683160)) (node (node (lf 7046766629) (lf 1080962874669400116) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 1080981566367072342) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 8560036922513145774088) (lf 7986798679) (lf 7986798679)) (lf 9371954879332323426328))) (node (node (node (lf 581639) (lf 864783492264230952) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 7896071256936496496698) (lf 12550840499) (lf 12550840499)) (node (lf 123159866687640) (lf 137998104707084) (lf 123159866687640) (lf 123159866687640)) (node (lf 3391803) (lf 891820483057057854) (lf 3391803) (lf 3391803))) (node (node (lf 6641530511650192507012) (lf 819749698234925100) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823216672815) (lf 981890278997311552) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1130511269615927332) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 29140078370853) (lf 864790092555223092) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 963882477154910284) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654084813030) (lf 1103496271203270726) (lf 139654084813030) (lf 139654084813030)) (lf 819738702179123224)) (node (node (lf 1044931881915957412) (lf 7527136373262611120182) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698586323) (lf 9372026973210245202010) (lf 14698586323) (lf 14698586323)) (node (lf 16779215068) (lf 8560181037701221892104) (lf 16779215068) (lf 16779215068)) (lf 810733702887145500))) (node (node (node (lf 221195) (lf 1008898681950765096) (lf 221195) (lf 221195)) (node (lf 1098977826827436180) (lf 8043744288718243676218) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 137998641610772) (lf 14832804045) (lf 14832804045)) (node (lf 3408201) (lf 8560226107782356140102) (lf 3408201) (lf 3408201))) (node (node (lf 1677910025) (lf 1080958476085690412) (lf 1677910025) (lf 1677910025)) (node (lf 15235326147) (lf 1144019866924957760) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 1103496269055787046) (lf 66527500754985) (lf 66527500754985)) (lf 864783491727163403)) (node (node (lf 810740302977712260) (lf 8855355988668131672116) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 119860459299010) (lf 9372026965513663807564) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507124760752) (lf 134704133816400) (lf 132507124760752) (lf 132507124760752)) (lf 8855301930079440338968)) (node (node (lf 12483649698) (lf 100062672257078) (lf 12483649698) (lf 12483649698)) (node (lf 9003002018649834406036) (lf 8053932132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163)) (lf 963856090218020892)))) (node (node (node (node (lf 1335429) (lf 9371720700947792756776) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 9371909859828724056118) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1103472077786349576) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 972868784883023894) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 963862687287787560) (lf 5435957257) (lf 5435957257)) (node (lf 8120705079) (lf 105559827742784) (lf 8120705079) (lf 8120705079)) (node (lf 123709823844560) (lf 134703462531094) (lf 123709823844560) (lf 123709823844560)) (lf 3440987)) (node (node (lf 120956816359564) (lf 1144008871808679980) (lf 120956816359564) (lf 120956816359564)) (node (lf 56630687899719) (lf 117654858416200) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582760) (lf 1103492971191943216) (lf 131957033582760) (lf 131957033582760)) (lf 6715371531134182948888)) (node (node (lf 2751782949) (lf 1008905280631341108) (lf 2751782949) (lf 2751782949)) (node (lf 990904631520952460) (lf 9371927891819419615318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 7674476113383164837896) (lf 1728691) (lf 1728691)) (lf 8043744270026546003992))) (node (node (node (lf 11074084997) (lf 819747495990444072) (lf 11074084997) (lf 11074084997)) (node (lf 132503030833321) (lf 1144014369366769718) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287234073) (lf 1103496267042521096) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195179) (lf 8560081975002093977638) (lf 3195179) (lf 3195179))) (node (node (lf 99516071190675) (lf 1144006672785539112) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 8855392024062220468288) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 138001997414426) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178857)) (node (node (lf 11208532131) (lf 837768493851426868) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 139646433263688) (lf 40136939708425) (lf 40136939708425)) (node (lf 827437) (lf 138004682096702) (lf 827437) (lf 827437)) (lf 7084360455804573614104)) (node (node (lf 7046766601) (lf 7527109351664846848054) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298487312) (lf 1008926171352268890) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783959) (lf 8560081958509419560968) (lf 17114783959) (lf 17114783959)) (lf 83570937593880))) (node (node (node (lf 40134926082057) (lf 8043645199630836695080) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388643) (lf 864793391090106426) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 1130496974353940492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 972886377069330494) (lf 3277119) (lf 3277119))) (node (node (lf 7822230220957683957892) (lf 8043618180232095678508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719070832541742) (lf 1008911876358930496) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 8781695141208057757862) (lf 1103500666968145956) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473785)) (node (node (lf 55528894275589) (lf 963869282075738164) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 8855446073854818779212) (lf 57730333745161) (lf 57730333745161)) (node (lf 139654084813030) (lf 138001997611078) (lf 139654084813030) (lf 139654084813030)) (lf 7084387477402337886232)) (node (node (lf 1044931881915941000) (lf 8265006136212335362102) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430134467) (lf 1080987063388242016) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 972852292611670024) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 819740902141902876))) (node (node (node (lf 42334217805837) (lf 1080956277062434856) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309031) (lf 981886980462428218) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 1103489670777962516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 1044946171204452426) (lf 3342667) (lf 3342667))) (node (node (lf 5972893717) (lf 954857686116761644) (lf 5972893717) (lf 5972893717)) (node (lf 14161633475) (lf 963882476215304264) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 1103509463195516966) (lf 62129454227497) (lf 62129454227497)) (lf 864790088797028363)) (node (node (lf 88858040197222780681601030) (lf 954862083760619572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14631395522) (lf 963886876543598676) (lf 14631395522) (lf 14631395522)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987)) (lf 963853888912949272)) (node (node (lf 3288703019) (lf 8043699250522946633782) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 139646433427556) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 666609716973174796) (lf 3227913) (lf 3227913)) (lf 85769021325340)))) (node (node (node (node (lf 1597603) (lf 810740296735686696) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 981884781439172662) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1103475376321282056) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 909834881834975254) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 1008898682219397160) (lf 1812111379) (lf 1812111379)) (node (lf 4362510377) (lf 105561169920064) (lf 4362510377) (lf 4362510377)) (node (lf 15504007331) (lf 138002668584982) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 1581209) (lf 819754093060210740) (lf 1581209) (lf 1581209)) (node (lf 98531217821732469624815622) (lf 119853479051336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 134701986332720) (lf 7449960491) (lf 7449960491)) (lf 7895963151853741735960)) (node (node (lf 26940786663433) (lf 98964100382772) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 117654858530902) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 882780298318888968) (lf 2023543) (lf 2023543)) (lf 8855401009271242670104))) (node (node (node (lf 13221601413) (lf 819747497869492264) (lf 13221601413) (lf 13221601413)) (node (lf 131953275011240) (lf 9371981917422762115126) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709622509781) (lf 134699301978120) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244337) (lf 7969930279830390702118) (lf 3244337) (lf 3244337))) (node (node (lf 99516339658901) (lf 8855247897879028072492) (lf 99516339658901) (lf 99516339658901)) (node (lf 16778748082) (lf 8265105220901695832128) (lf 16778748082) (lf 16778748082)) (node (lf 131407277777095) (lf 16845094938) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1144040757645852744) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574827) (lf 1130517868833275972) (lf 69826572574827) (lf 69826572574827)) (lf 810731502521712664)) (node (node (lf 97318121824393) (lf 8264979114614571089974) (lf 97318121824393) (lf 97318121824393)) (node (lf 16107839692) (lf 119854821310554) (lf 16107839692) (lf 16107839692)) (node (lf 16577650871) (lf 972852292208803848) (lf 16577650871) (lf 16577650871)) (lf 1143997876692402200))) (node (node (node (lf 79791760605869319544422404) (lf 864783494545932328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 981886979388538938) (lf 1482805) (lf 1482805)) (node (lf 137453652033738) (lf 1130512367516958732) (lf 137453652033738) (lf 137453652033738)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 10256777027746147745798) (lf 8043645201829859950636) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1581232) (lf 105560230625344) (lf 1581232) (lf 1581232)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 99517145063587) (lf 98963160629300) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 112158239916108) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 1103496271471706186) (lf 62129856913457) (lf 62129856913457)) (lf 864774696171208728)) (node (node (lf 90068884478223274941366282) (lf 8855301946572114755638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1080987063388291168) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114808566) (lf 666609712141336588) (lf 17114808566) (lf 17114808566)) (lf 864776897476165660))) (node (node (node (lf 112711552966797) (lf 918826689671823400) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282380454) (lf 102261695742010) (lf 12282380454) (lf 12282380454)) (node (lf 52232909938767) (lf 1130534358286712852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375445) (lf 1071984262045827166) (lf 3375445) (lf 3375445))) (node (node (lf 119307280490633) (lf 981879283881033772) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530505183301) (lf 112157300195400) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 138000118300714) (lf 66528037642313) (lf 66528037642313)) (lf 1144014369366392843)) (node (node (lf 88859811120685952352403462) (lf 8265105214304626065460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1008922872817385556) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1130534362850115672) (lf 2007267) (lf 2007267)) (lf 83569997840408)) (node (node (lf 3288703013) (lf 8855355989767643299894) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 1144040757646000230) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 909804095509020684) (lf 3195149) (lf 3195149)) (lf 1080949679992946716))))) (node (node (node (node (node (lf 548869) (lf 6715389554328785485864) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 954863183674900534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761685926086) (lf 1103458883646619656) (lf 118761685926086) (lf 118761685926086)) (node (lf 3244303) (lf 8560262104693537964044) (lf 3244303) (lf 3244303))) (node (node (lf 647185) (lf 954855486690852904) (lf 647185) (lf 647185)) (node (lf 135252212596902) (lf 1144016568390074426) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332690018385) (lf 137999849668630) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 10404369013426299748362) (lf 94565114347564) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 117111747289221) (lf 116554944118856) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751456828358694338600) (lf 1130522265135022122) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 702645109585575960)) (node (node (lf 100066833784994) (lf 963869284357554228) (lf 100066833784994) (lf 100066833784994)) (node (lf 121509793849485) (lf 1035944470581657684) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 1130534363923857512) (lf 2023635) (lf 2023635)) (lf 918817894920978456))) (node (node (node (lf 2483101701) (lf 8486313014205142695976) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446929) (lf 1008906379203444790) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332425) (lf 137997836599304) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 1071984262045827094) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 1080956277062664232) (lf 1220629) (lf 1220629)) (node (lf 8120606745) (lf 918839884214009920) (lf 8120606745) (lf 8120606745)) (node (lf 6778560549) (lf 138004682096662) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 15101075613) (lf 8264961099116549947444) (lf 15101075613) (lf 15101075613)) (node (lf 15436669122) (lf 1080987063388209224) (lf 15436669122) (lf 15436669122)) (node (lf 876645) (lf 138001863180350) (lf 876645) (lf 876645)) (lf 756688308335345688)) (node (node (lf 3288670245) (lf 1080962874132480052) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 9371981935014948159574) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 8560027915313891016712) (lf 8523800679) (lf 8523800679)) (lf 9371927857734559154200))) (node (node (node (lf 73735) (lf 837761894499958824) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 9372026953419035902006) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905638552) (lf 1130534357481406472) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277113) (lf 8560262121186212380714) (lf 3277113) (lf 3277113))) (node (node (lf 99516339626117) (lf 819749696892747820) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 963875881427320896) (lf 69823350956087) (lf 69823350956087)) (node (lf 127008828350631) (lf 1130500274499485732) (lf 127008828350631) (lf 127008828350631)) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 8486367063997741006900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1144046255204073544) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 1103512763743715396) (lf 69826438291503) (lf 69826438291503)) (lf 7084369463003828371480)) (node (node (lf 128104447385737) (lf 837769594302578742) (lf 128104447385737) (lf 128104447385737)) (node (lf 5704933395) (lf 119854821359706) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 8560172030501967134728) (lf 2056379) (lf 2056379)) (lf 756690507358601244))) (node (node (node (lf 11275411588) (lf 954855485617012776) (lf 11275411588) (lf 11275411588)) (node (lf 99517816152213) (lf 8043699252721969889338) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 1103509461450686476) (lf 15101305045) (lf 15101305045)) (node (lf 3260743) (lf 972885277960503364) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 94564711465004) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 1103489671985922086) (lf 66528037642343) (lf 66528037642343)) (lf 3441023)) (node (node (lf 99517413499013) (lf 8043699249423435006004) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 112158239965260) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506789224625) (lf 1130534361910591562) (lf 132506789224625) (lf 132506789224625)) (lf 864774698050256920)) (node (node (lf 11544125602) (lf 963870381587365942) (lf 11544125602) (lf 11544125602)) (node (lf 119311307415701) (lf 126451891093604) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619)) (lf 918820093944234012)))) (node (node (node (node (lf 548899) (lf 774711501595705384) (lf 548899) (lf 548899)) (node (lf 96768634421388) (lf 8265105215404137693238) (lf 96768634421388) (lf 96768634421388)) (node (lf 135254360342726) (lf 137997836271624) (lf 135254360342726) (lf 135254360342726)) (node (lf 3227925) (lf 7969759133148945661972) (lf 3227925) (lf 3227925))) (node (node (lf 3288473613) (lf 8043744278822639026216) (lf 3288473613) (lf 3288473613)) (node (lf 8120623157) (lf 954868679756546112) (lf 8120623157) (lf 8120623157)) (node (lf 15101305049) (lf 16844832790) (lf 15101305049) (lf 15101305049)) (lf 3342681)) (node (node (lf 156132597465100) (lf 1035922479409578028) (lf 156132597465100) (lf 156132597465100)) (node (lf 116561454579844) (lf 981902372551442504) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 138000520953904) (lf 131957033582760) (lf 131957033582760)) (lf 702645112806801432)) (node (node (lf 126456052375714) (lf 981883682867068980) (lf 126456052375714) (lf 126456052375714)) (node (lf 990906280989769924) (lf 981902373222563926) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056371) (lf 6493884492663606050824) (lf 2056371) (lf 2056371)) (lf 954846691000483864))) (node (node (node (lf 4630814725) (lf 9371756729744811786280) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 100062672486454) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972287513) (lf 1130512367248523272) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711))) (node (node (lf 46731190509573) (lf 92367030665256) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120508441) (lf 8265096213702441074752) (lf 8120508441) (lf 8120508441)) (node (lf 61029942616103) (lf 138000520839194) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 2617548835) (lf 819754096281436212) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 7114358856) (lf 44535120453701) (lf 44535120453701)) (node (lf 925773) (lf 138003205521470) (lf 925773) (lf 925773)) (lf 774702705905336344)) (node (node (lf 3288670217) (lf 1144013269855305780) (lf 3288670217) (lf 3288670217)) (node (lf 53331750395977) (lf 9372026971011221946454) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 6494019600652427411464) (lf 7986798647) (lf 7986798647)) (lf 1035911484024848408))) (node (node (node (lf 1122313) (lf 7527136365566029725736) (lf 1122313) (lf 1122313)) (node (lf 12148170915) (lf 8043645209526441345082) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671256) (lf 137998104739852) (lf 123159866671256) (lf 123159866671256)) (node (lf 3522875) (lf 936856480001851454) (lf 3522875) (lf 3522875))) (node (node (lf 7822122132367603810436) (lf 9371765739143089799212) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11732417495893935570990) (lf 8855419045659984740416) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 135805189808295) (lf 1130512369127571492) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 55528357437477) (lf 9371810779537410097204) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333810761) (lf 981896877006602316) (lf 57730333810761) (lf 57730333810761)) (node (lf 139654084813030) (lf 1130517868967493702) (lf 139654084813030) (lf 139654084813030)) (lf 8855256894083166552088)) (node (node (lf 8560081976655523119240) (lf 7822284278442500816950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14295916739) (lf 1144034160576233562) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 7674755336560062316552) (lf 2089087) (lf 2089087)) (lf 819740898920677404))) (node (node (node (lf 352267) (lf 92365688209448) (lf 352267) (lf 352267)) (node (lf 134152566636692) (lf 963872581550260282) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803997) (lf 1130493676355878932) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 972886377472131142) (lf 3457353) (lf 3457353))) (node (node (lf 48929945346057) (lf 918828888695078956) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 1080969471739166784) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 1130517866820010022) (lf 57731273269289) (lf 57731273269289)) (lf 837764092583575559)) (node (node (lf 810742502000967812) (lf 918833288083767348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13691871426) (lf 1144026463994839116) (lf 13691871426) (lf 13691871426)) (node (lf 1085498367650955440) (lf 138002668699728) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 864774699392434200)) (node (node (lf 1417261) (lf 1080963973643829302) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 139646433312868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935)) (lf 981870487788011548)))) (node (node (node (node (lf 1597573) (lf 6715425583125804515368) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 8265123229802647207990) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130493675550572552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 118753161887766) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 9371909852132142661672) (lf 5436219409) (lf 5436219409)) (node (lf 3691323417) (lf 1035933474257174592) (lf 3691323417) (lf 3691323417)) (node (lf 6913040483) (lf 138001997414422) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 1286297) (lf 1080958476622889004) (lf 1286297) (lf 1286297)) (node (lf 56630687883331) (lf 117655797940296) (lf 56630687883331) (lf 56630687883331)) (node (lf 16108036264) (lf 1130514568956166192) (lf 16108036264) (lf 16108036264)) (lf 7084306412609045069848)) (node (node (lf 22542605918217) (lf 1035926877187637300) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 1008923970986836054) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9224480056518695862450) (lf 666607513118081032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8265105198911463276568))) (node (node (node (lf 13221568645) (lf 7527091329569755938856) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 1035927976967716918) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 1130517864806744072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244331) (lf 972868784883220518) (lf 3244331) (lf 3244331))) (node (node (lf 117108257235091) (lf 8043591158634331406380) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 954868682172563520) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214755541699262988326) (lf 138002265882650) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309929)) (node (node (lf 11476967587) (lf 837768494790950964) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 126450951569480) (lf 48933703852103) (lf 48933703852103)) (node (lf 630829) (lf 1130512371275055172) (lf 630829) (lf 630829)) (lf 810731500642664472)) (node (node (lf 97318121824421) (lf 7822257256844736544822) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353741) (lf 1035947767908565082) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783927) (lf 882780298319216648) (lf 17114783927) (lf 17114783927)) (lf 1143997876692353048))) (node (node (node (lf 79790579942186610048679940) (lf 8265006128515753967656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 9371810782835944980538) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 118753564753982) (lf 3309887) (lf 3309887))) (node (node (lf 7822230220957885309060) (lf 837764095804915756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581121) (lf 1008911876761583680) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 134701181026340) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 1008905279020531764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 1035940071327170636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17047609574) (lf 1103509465343000646) (lf 17047609574) (lf 17047609574)) (lf 8043618169236979400728)) (node (node (lf 1400875) (lf 864791190724673590) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 123153356193888) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 8560262102494514708488) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9371765730346996776988))) (node (node (node (lf 80999653353768227677749252) (lf 92367030386728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228309015) (lf 981886981401952314) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034767) (lf 1103496267847827476) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178833) (lf 8560262142076933308496) (lf 3178833) (lf 3178833))) (node (node (lf 5972893705) (lf 963864884968865836) (lf 5972893705) (lf 5972893705)) (node (lf 8338874188302428700867) (lf 981896874993221704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 1130531060959739942) (lf 66527500738633) (lf 66527500738633)) (lf 98962757812235)) (node (node (lf 88859811084653856798556166) (lf 954862084163272756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 981901275053113428) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 134704670687320) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008889885857742872)) (node (node (lf 24741897609229) (lf 918834386253217846) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 126451891126374) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 8559955859918876213260) (lf 3260681) (lf 3260681)) (lf 1080949679992897564)))) (node (node (node (node (lf 106663500726404) (lf 7822230227550390878248) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243495) (lf 8855419040162426601526) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 1130496974085505032) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 936856480001851414) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 1008898682622050344) (lf 1812127763) (lf 1812127763)) (node (lf 4362510361) (lf 1144019866924679232) (lf 4362510361) (lf 4362510361)) (node (lf 7047258211) (lf 134704670638102) (lf 7047258211) (lf 7047258211)) (lf 3318163)) (node (node (lf 1843353) (lf 7527091336166825705524) (lf 1843353) (lf 1843353)) (node (lf 98531217821735768226848774) (lf 119853881704520) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181459499) (lf 138000521216048) (lf 7181459499) (lf 7181459499)) (lf 8264898033328603856920)) (node (node (lf 57727649128487) (lf 1144013269855141940) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 1080981565830103126) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 972852292208476168) (lf 8523817079) (lf 8523817079)) (lf 963853891194765336))) (node (node (node (lf 11074183301) (lf 819747498272145448) (lf 11074183301) (lf 11074183301)) (node (lf 131954281685164) (lf 1080963973644107830) (lf 131954281685164) (lf 131954281685164)) (node (lf 119311441764505) (lf 137997836861448) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309873) (lf 8560262118987189125158) (lf 3309873) (lf 3309873))) (node (node (lf 117108525703317) (lf 810742498980167724) (lf 117108525703317) (lf 117108525703317)) (node (lf 16778748074) (lf 963875880085143616) (lf 16778748074) (lf 16778748074)) (node (lf 131407277777063) (lf 138004279394330) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 12013854883) (lf 7896071253637961613364) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 131948912394312) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 1103500669115629636) (lf 69826572574823) (lf 69826572574823)) (lf 810731502924365848)) (node (node (lf 128104984289447) (lf 837769592960401462) (lf 128104984289447) (lf 128104984289447)) (node (lf 16107962577) (lf 8855473103149164445786) (lf 16107962577) (lf 16107962577)) (node (lf 8121032793) (lf 7305793433487435923464) (lf 8121032793) (lf 8121032793)) (lf 1080947481506611224))) (node (node (node (lf 79791760605869320014209030) (lf 8855301938875533361192) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3557187621) (lf 102261292859450) (lf 3557187621) (lf 3557187621)) (node (lf 15101305051) (lf 1130514566540247052) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 7969885260326791331908) (lf 3195205) (lf 3195205))) (node (node (lf 10256777044238889312274) (lf 864785693166534700) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1597507) (lf 1080969471202197568) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 1130496976098770982) (lf 62129454243941) (lf 62129454243941)) (lf 3416479)) (node (node (lf 99517413499043) (lf 1080962874132201524) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 1144026463994675276) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454063665) (lf 1130517869235929162) (lf 62129454063665) (lf 62129454063665)) (lf 7527136356769936703512)) (node (node (lf 90068884532267570048622602) (lf 864791192066850870) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531272257522516036) (lf 123153356243040) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114808558) (lf 666609712409772044) (lf 17114808558) (lf 17114808558)) (lf 864776898415689756))) (node (node (node (lf 94568470126724) (lf 918826690074476584) (lf 94568470126724) (lf 94568470126724)) (node (lf 135252212596902) (lf 102262635266106) (lf 135252212596902) (lf 135252212596902)) (node (lf 69825364451415) (lf 16844537878) (lf 69825364451415) (lf 69825364451415)) (lf 3391829)) (node (node (lf 14563877001) (lf 981879284820557868) (lf 14563877001) (lf 14563877001)) (node (lf 55531042054213) (lf 112158239719496) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 1130511270018580522) (lf 66528037642281) (lf 66528037642281)) (lf 112158239719431)) (node (node (lf 100616656707747) (lf 963869283015376948) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388872717) (lf 1035944469373681748) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 134705744511070) (lf 2007251) (lf 2007251)) (lf 1080947480969412632)) (node (node (lf 3288702989) (lf 918834387595395126) (lf 3288702989) (lf 3288702989)) (node (lf 103367511432038939215151174) (lf 131949449314410) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 936825693675896844) (lf 3244301) (lf 3244301)) (lf 85769960898588))))))
set_option maxRecDepth 524288 in
private def p23131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154a7b2c5c7138609dc65845f18be21a127b0c6a509153d7e76e8caa9ebb115437286938dbe1a4a465c5c7119621242e188b10b1e160c65882cb1eb927164e28c128cff1b7c33f4f5d850220fa7abc1ed19f93ca61408bf985ae171c7b08f57150d2b9e2e38bf8921f170c2e388d7122a0b1447048cb921e232c7948ae719553ca665885c30b8e3c2479481831eba235c48a82c505ba23827aeccaf196208240dd82dd197e0b6456e8f5d15c93ca66578cb10b8e0b7416c8bf99ec2294a573c90f02e60b744878caf1962171c7af8cb10b1e160c13f8f609343012c2e38ee702ea3ca4656490f919626842c785830b8632c4487823504663d8457382c5180209fc0df8183197e2fe426f8bee95cf2684658890f04663d8411a858f0b062b9c7b1c18304fd2b9e2e1854f15ce3302487ccb11342163c2c185c3122a0b1416588e1119208e4488827f037e060c65f890f09be241a7b0c5c31ec20b0c1658aec9ec3170c52182c513b526862e388d7046626845294f5b8aa6134a4d0cf631961232e7b088cb13413d5e16389c2934332c42e381ef0af6163c7b18a5303d232b44d08f57195209a40fb89351eb6313a4d0c1ef0b8e07a4656858f0b06270c4d081b704fd3d8e543857b0b1e160c2e382c7138609fc0db8269126a0a845424f619196171c6588caf05ba3d7e16c8a529eb30edc2b64f558b5211ec2eb48cb9962232c0f785c703d232b2465cf591eaa0b144d081ef0b1e160c46582dd13b609fc56e818303762b9465f8f5d89c22baa465c58f0b0606dc0e2827f197e276c5208239119613c451749a183de15ec2c78583195207c40fb8caf189e09a47ae827f030606fc65f8f5b1332268427089a89eb707bc7ad4f5d92563d6e1318f0d18d93d562e18a431eaa163c2c185c304fe06dc65782dd05b22bb27acc5c305960b0c5768f551eaf0b740db827519553d562c785c319523ac44d5815317dd1a66327865d0d3211527a9c527101d3d466568523196d3d3e0cd8caa9e9b3a4c6094f4b836236027a2c58b0b06170c2ab85530a16135a7a1c3a707463d0a77cc08b1df218d2628cf4518a231527a4c5c51a063acc6804f478326067460b4f4583f607cc66245f58d9617d27a1cceb1d6633a27a0c04901163c54072464b8dc6192a79fc4af0966356279ec279146d0e162e28eb306e231741c28d4e95cf170c5728ae70a7e2bb279dc3f9172131460f88c509dc733ac2598d4a8bfb1b742fe422d9dc608b279cc03b00fd3c4e789862c9e4f012c7934f37806201fa79ac5c9006200cc08a4f33874a0ea46a54f118cd617be04585ef0c19179e303808a8bc3022c30186070bc2179c2f986651e22016a798c6cb0cc93cbe68585bf1a0d3cb6318869f0cd13cae025804d19d13ca609681ec9e4f04cc0bb4eef8b8a3bba792c2e507fa0c82791c5c5074a0ea468b8eb31a253aa60198ea89e433acc6aa4f1f8092024c0d780ed0116180c30385e10bce17cc30a8f1d80ae000c06d4e99806a3a62117c22f01153c6e01a8066938b00cc03148cb8b8e271446581d9147d3c6678a808a8c7f18fc0454f178d961852573c5c315e22ba42a18ae69e2b1854789c6cb0c0d18fe3048ea701b508be305822f0bdb17b431f4f11800e0c6a787c06d00de32b2786c1111dbd3c2e024826301d60ac406d86450c231b6c3084ee180ae022c77085f2999b333460b8335199d3c262e38f049e0f0824782c13d03d93c0e25583209e033b9440a8d849dff06e40334efd8db618a277dc13703d93be636e86049def00c40334ef58c2e1aec3174ef381b6015c778c6110db617ca777c38506e13bb630c813302ea3bae2f686309dd33acc20741718c62022c2f6860a82d305a400a81709dcf04cc0ba4ee584523b8e045863b1dc31b6c3014edf807201fa40ac5c5074e0e8c406cd5b1d66359a405c5c50b8616342c1881510161c4423f84791012203422084089dbb04d40c34e89826a06222eac59f0baa3a242e04edb806e019a2edc5c30aad05062a585da827f04fc0a085968be317c436b4ed98b32173276bc5a109d61702086c10302193b562cf85d68c831b7c3204ed3817a3b3e2cd8ece9da316b418a83fe9d9f092c1354ecd9d8a122a765c68107c13b262d585d69d8f1224762c67f0dbe1a8a761c599079610fc23780bf07d93b062cc824d018a09aa75fc3c307c11b1636285768d031b4c34046918dc61a4275ec6910dc61b32368c4550aee1a5436986c48d130ffc33e86e30d111a9636886d30d493aee20a8eb987820f7a75bc13703cd3ad60e180629d670bbc1ba4eb18b3609a2757ceaf1ba20ce46e54eaf9b9a374c19e8dc89d5b18a436d863a8583171c16046518db61942755c5c30b9937361a783371b993aa607c80649d4f1aec30b4ea5849a09a209cc1390276165a203c5b9064e101a751c46907253a8607f80649d3f03ec2274e9d88d20e5a543c5c30b8e2a1a74dc1c300cd3a660e380669d2f02d40af801e881b10342c384069d2b12442e64e939866114461f436d85d20db2748c2e7064d0db61c0836c9d1f11c42e64e8d827a0792355c6df0d553a2e23485cc9d131b34370c6e30dc13a1e1e783d1003d3a1609e818e9d0711d41e484529cff106c1d78e7e9d033a0420e842115253a0654884331579283e4f489e70866283a4f4c41d084227a273fc31506ad) (q (ReplayFast.packedGroup 6 0x68400085450c76023413d821f008e120468f8c6501da3de47b78eed1a11120604f827b043e011c2e185c709020adc361817b02ea12ac096812f0aae07b46638cc51a1a31542e88c6d02322782361c5c50c6218b434f86cb0c32194c07282d308f611fc52b8121142d18ee13d81a1043e18a60768ef28a8b08bc1cf847d04f6163c2c182870342000410f8047012618a431d8d8500da087c2e285c30b8e1b0c68482b7137627244e1854510611b0e2e285c703da07a400e81ef06ea3b941d28d628c77011c10f827b0342024c314800100da120431d85d107563e2a31dc5c71e023df40f781e88c53170c2ab855309561564361817a8003087c2e18cbd134218c4314862d0d3e1b6c365860b0bf218ec32982d30ba233042a98559000232bc04982308003170c2a980470aca158c65c8cbf012a0e741a9808b0002016a240c5c50b8e12044dd447d845e068423e8cb08d873ab4118439f873e32c411781a1073e11f6698822f0b1e160c143827908f9180636f86c30aed11f67ab809f00da011c2e285c308fa05d4318869f0c1618647b780e501de0ff46978d291d6634ac1d184510116288c04a847b1a5a124c50b447d8b9217142e185c7042608641108d0f19fa34d40f681e91ef2154c00e8c590aca08d41ba8d2d072634ac1bd8836873f0b5c11780470b1e160c2e185c7043e09ec1438f8d17f211f465e806d073e21143008d1f01263bcc0748c7b0a8a272415b81031a121f5c0f681e9022204dc10745458b8a26f40bd86310d3e182c045835f0a8a358c6c28eb31e8926f62e189f28c030e7c13d821f008e170c2e38601139226f434f863102f627ce25585430aae36124dec0470c3203b47b7460180da087c02385c7056e040c68481ed03d23de409681ef18ca05d4046802300ee180431848458b86171c42282c510610e7e036821f008e06440ce8197034a347c66c8d81047609047b98c6f0ac607bc2b38d0918ca36146b78133056e02341cf8ef903b51bf60f781da88fb2fe413d8f8d043e0b5c2c185c30b8e16344f9847d0ba20b1423c847f198226f44dc85570812103c25e8493197e26cc1a98cb888fb011c2e285c30dfa3ebc1fc83fd08ea11f465d8cb514563acc7a18493196e022c1ae860714021b2c751862d1e7226827d7c5c30dfa011c2e485c50b06163450a8409081e3acc65b83a306ba28047a1808b1e82181c00586cb0c5a05d40be8f3909563a441ca4f438b8a3acc049808d012a32bc6278cb91ef2124c7a883bf0aca33024f9cf8d0b8601b404f8481058a040c3eb811702361d4c515847508ee3d0402889f28903027c03685c30b8e2724240847908fe3d044de811f0e8a01444d9422f8b8a163c2c185c30b8e1634655828719ca33cc1178a4d08a233ac759837519d2103c00e83fd03da337c15b89b9058e29c2526c5c50b86171c7c682c3058e29e2117ccf31e8633942c78583050e32ac03680470b8a170c2e38faf19f2154c2ac8a4d19be07b40f4801d03de0dd4675845114ae08dc6708093042a08ba52bc5c50b86171c4e98ad30596293a526ccf319ca32ac2e285830b86171c2c682b71f62295c527845108fe33ac7748a4c9f6332ac67282b70b1e160c14385c7023a09dc07687449f5f33cc672858f0b060a1c65585c50b86171c2c685d11f5e337c15b89c914ae29e408e84510eb633ac06c8eb3081e29c27d7ccf319ca17442c78583050e32ac2e285c30b8e07b400e837519d6114413b8a229f5b011c0cb802700ad3eae10d82b7059d18f62fa863c9eaf171c09681331ead3ea61c580809f4f0b9c1924fa58956155a7d1cd0d1ee633727d0c5571a453ce60c8819d032e3ce46574211843608446874f9f8b860e841d28d551b0a13342ab4f9d9b0a148c6b14f438b8a3d0a667c2231a19333613b8d2a809f011c02785c519a23acc1ba8ccf05be0ba41fe8ccd06313c0e2e28d2b1d660dd4694801d05be0ff4781818e9f370ff45384f9984ee33f27cbc2771a693e5619a831a9f2712ac0c445498ba21524169855905ae09027c8c5c3097e155a779c0471e3a1a7c3188175001600147794f1d808e17e430c8f1c9f1f0eac40a4f139e2605ea7c6c5c50b86171c51182c513753e2e04582d30c121aec32a4f898ace08f27c3c2d703de08ea7c2cf7918993e0e2e283a3074e32647598c969f03343c13d8c8a9eff2fe452946398c16076c34f86388a9f158c2a74cc78b8e331c77d8cfa9efb3df46604f73826e3dca7bec2b71a193dee1ba8d168cc31b2c330466b8cb219aa7bcc5c7040607a27bbc5630aa53dd667d82b71a1d3dce2e3820103d53dc62fa85fe9edf027c06d4f6d856e076a7b5c3c908ea11527b4c1ed0419193636f864c8bb713342ed4f658066019a7afc58f0b0609fa300c69f0c013ce66548c6f840a08ea4e2c4c306551ef64e287bc98db081479c49c58b1e160c14045ef8bde19ea2f5c63900221a7c2f548cb9942174465347bd8f7a3d9465882cb138a232c2bd858f0b8609ac14589aa8f7b32c45fc8ae7023a27146368cb11eca1ef40798c13138a3d946588bf915ce232c08e81910b9215ec2c7858d0f7a018c01a803704da0fc4517892b140e05440568c6e938b271407c8c13119606440d081ab1ebe32a24e2cf651962232c0c88c7f0f7a03b44e247bd8b861d3416587bc9ecb3d9463f4f678aca) (ReplayFast.packedGroup 6 0xd9408481ef06ee01d40418c64994b011c69b85d11a92359c653833505c60ff418c48d38592182c69082b700023c2478782cd008e19ec04586050dba18742f188d300420104021803d18f634dc2e88d67194e3374172809f0262004263dcca118f6319404f810b0209234e164860b1a420adc0008f091e1e0b34023867b0116181436e863511a604b40f08eed1f39234e164860b1a420adc46980011e123c3c16680470cf6022c30286dd0c3a007c04c8107194a34dc22885d11acd3296164860b1a420adc0008f091e1e0b34023867b0116181436e861d11a6007c04c810502123ea433886351b0a358c63282e51e01234e164860b1a4200047848f0f059a011c33d808b0c0a1b74338863505be329415b8eed1b0a234c6b14f018a46077c03a83649ddb0adc18985c50b06171c2c6840f1a6e17446538d6707fa11445364d378b1a160c189840f0b8a170c2e38a7914e211441fe8c989a4300047848ccf8f7a3d4466043698a460da2652c60b00023c2478782cd008e0b2433d808b0c121aec34e8d0d195a324e68187d7991234241fe85d108a2120a33dc21b199d182e16682c900023c2478780470b8a0d6c1b883750702182c6868cff0446185c045460b803a0b3416480011e123c3c023821b0116182c30b8d491966174415b83130b06170c2e3858d081e3e6c64946178c0e1b2c33286030db617cc16f801d008e00a419a805b063606447c9460b80023c2478782cd008e086c04586070d96199430186db0be6350c3058029066a12ac02d819103110b3616483a9074e3612164c3a50b86154c2b282c9074e0e6c6b742c9874a170c2a985650ab2155c25580011f223c2478780470b8a1f5c1648d0b1ae6086c19d808b0cf6181c1d986cb06ee19941b8831b05ca3592164c7d7074a170c2a985650ab2155c25580011e123c3c02385c5068219ec65282c9063e0c6c1fe82df05ca0dd464c42c99e1e17142e185c70cca199c36586bb0c0e185c045821b195a34141d98c8906ee027c1fe837101ca340c16682c908a229e2652c04700023c2478785c30aae12ac3eb83411a12086c045860d0cd626f6023831b05ca182a33dc5c50cf219ec36586590cca183418d808b05be0b9410d83751a051f5e65880011f2234cc2e185570956011c1a08d31191e027c1fe831f0cce1aec30b80ed01b90e961d28d0f00020e943eb8f231a46176c68983a71a3d1f5e0008f09074a33ec10d8caf056e3c3c02385c50116181436e861d0c6a19c43eb8d131d66345c1b085db1a46234e291881583be14dc1b2436184360adc006800f020e0d840f047d780023c2478783a519f6086c023808b0c0e1b2c33285c50fae34841a0881506360b7c1728f7a902b170c25584ad1f411f5e1d28caf00023c2467d82b71f22348c18985830b86171c2c68c8b081e347c2f0c3fd0ba229c21d2c0011e123c3c02385c50b860e942ab85531f2212ac26685590ae20eb43eb8215102a022c30386cb0cca234c2f08d81194a3c941fe8d6506420b7c1ba45e183660d042f048d380023c247878215008e022c30286dd0c3a32d46aa8d01192e356415b809f0366041c116845103e60e146a548158ae20eb40008f090b8a171c40a8cb51aaa34046ac83a3056e352c1c28eef06da07cc1058d37069a234a40ac57100023c242e383a7074232f46848d811ac60adc1a08eef18ca082c0f988d28bc3011c2f047d7874a00042e18557099a12ac7c88f091e1e011c6478bf91a6634a4698834107fa0e9c788831e874b00047848f0f008e2fe44de8eed00023c245fc88151e020e943eb4f0180023c245fc8eed102a3c3c023808b0c121aec32a8f010ba232f46848ca1056e09dc1674f0180023c247878bf9008e022c30486bb0caa3bb41688f0119120adc63f4f0180023c247878bf9008e022c30486bb0caa3bb413b82d2902b00047848f0f008e3df46538d85102a022c30486bb0caa3e5c1674eed808e00047848bf905b23bb2305c0470b8a358c75983751aaa0b7c174860a8faf17141d583a90fad3be67598d629ddb3c2478789bd996234d467e8d31137a323c045809f0c0a1b7431a86711dda148c2288369001e07d40ee4eed937a022c30386cb0cca17146958f031d6609c469483fd1e813ab67998d5b0742359a663c603011532fe7778d2a97f3084410a8cfc9457170c2a985570b8a162c2c1839f0aca135c6b78eb30732358a50bcf0f195a04cc0b849f3995e0e7c65f49bd8b8a0e8c1d38d2b1d6634a23ebcf211ac5182e7ca8d428903114468b447d8b8a170c67e8d030ba211445e1422f8a4629d2000c001008e171c63f8c87194201b41178f8308fa32240f6801d026e320c0cb8481194e08843058171012602347c28c8a8c1712ac2598327192d12060008c7f1942171c23e8c8903da321c09b8c83032e3e0c117806d008e170c2ab8553095615140b8821f191d05c60b8817688fb00046508f83190e08bc63f806d008e170c10c847d194e155c2a984ab090205dc318869f0c16022c2a2c093012a322c2b28c9c890306740d28c8b073e329223ec001190e08646508f8318fe17142e1847d193211442918bc90ba2323a23ec22f008e17147598375192e0b7c17484b319260cd418d86690d3e18c40d08176873f170c7bb422f8b8e04b409981ed191100062c78583045e0e7c23e827b050e))) (q (ReplayFast.packedGroup 6 0x11c2e285c307ea120c34d8b230d96014430a80dc820f170c2a985db1a2615946a740ef801e023404a804f070a024c0008f090b06170c2e3858d021204140f082b7020e076c0778d630ba207742048d6107f229c20eec04f0002003c049808d012a041c0ed8109070a03bc6b185d118be357c68b8f09020a0adc2e185c7092629941dd83bf0716159c69c834d1ac903be0278001001e024c0468095020e076c784810502120adc0f0858f0b06171c228852303ba35e40778759023a3ca452941dd801e02546b7808d18ca024c68f85c7092629841dd83bf0716159c6a1834d1b01041e2e185530bb6077c6a7404f801e025404680011e1217142c185c30b8e1634189840f020e013c0ee821d056e29d45368a7906d2148c2e8836106ce32821b4cd8507fa329a10ec58d0b060c4c20785c51a62323c69a8d2d18b20ff47778075172107762c685830626103c2e285c319fa32246848d0d07fa17445ca404f820e16342c18313081e003c04a808d0126000478481dd03c2087415b836706c211440278d1e86cf0d9c1b48c651dde35ba1b4c5c30b8e17821b3cc691dde35d21b0cd671ac6174469b404f80023c24007808d012a077410e82b703c2027c08380851e1e0b942288d8518ca148c0278cd9036e31b408c8c6e843b34c46968c5908a232fa0f0c60b189a3bbc64e41dd9a12315468284511dde340a083c58d0b060c4c207800f012a024c0008f090b8a170c2e385530a8a041c0ee821d0aca3dd40f08d1e843b17142e38d2d1ade0adc0f0c3fd14d907760008f09001e024c04a85c30aa6041c04681df1a5a0adc0ee41df8aca315c68f8eef0901077600785c30aa615140008f910b1a160c189840f012a171c6b78d7307fa0d0452d410799f61594682404f808e009c09885eb03c1003e00085c5009e003c65a8eb30bb63482007c04f074a00047848f0f008e179410e81df0116181436e861d0c6a19c430685db0b8a183475986170c120d8404f8107056e34ac291836906ce003c29b81dc8c13329c3048d348c2f17142e18cfd1e92342468685d10a362f22306cc971a0234a4304c09f056e041a1b0cc8f19320d841b446038c1a022a2f2c04f074a00047848f0f008e1714084821d020a077c04586050c121b7435d861d0c6a19c432a85e50c063acc0ed82b70c2e358c2e8851d150d185e15b852306c22052305cca108a232620edcd8508a2076a301cf09020a0adc6ad8d55192e174413b82d48bcb00047848f0f009e087402383a503be022c30186db0cee17142e185531f22176c2ac85651ab235546a7835308a20ecc7808d4a843b179410d821d1a52176c69a45e59e1233f468085db0cf50b461fa8324859b1b2c2f242c99f323dba0efc5c503be3e3c6aa8f9f1df1077e2e185530bb615946aa839d1a9d076e2e2880c821317146948d311d66114469541059e921144684404f80023c24787804705920b340278cc1195a32cc10e808a80eb148c695404f809e0b2418980011e1217142c1858d1a6233f469a8075191e103c1fe8d2b0a4611445c8407580023c2478782cd008e013c1648d3519fa087404585c506ea185c1748d26809f0b3416483a500023c2478780470cf6022c30286070c121b7436586bb0c3a18d4332869d00ea32cc084804f03be0414790800b013a027c0ed8c6b03de3c447868c8303ee31320efc0011e12011c2e28f7d056e1f5c6828c891a12340c19d83fd06ea0b7c18c41099e1e17142e185c7021229e4083809f119504267be82b7191234242e883fd0905013e08480011e123c3c1668047059219ec0458cb300ea182435d86550c0e1b2c33286050dba18d430e83a502063c840ef82d10c161bf404181ef03b6013c0988c82810717242e2807f0106005c01e8375071d1bf62c685830626103c2e185c718f631a42f08c4c8c173c2433d81b718da3b7463d8c6904e2111e2e882d485a316342c18313081e170c2e38073021631ec63e85e118d5077e0008f091e1e0e9416682c90cf6011c0458cb31e42234c03a86070d96199430286dd0c6a17242e28f1105a2324c37e8d49009e07bc76f8c5b0c160e4a027c0011e123c3c0ed81df0262337466c8523009d0b4600083a505923c24788807500e608341688121047608fc0df856885a300041d2831305923c2478782cd0cf63c44039820d00463c84469858d0b06103c03a82d1067e0cec6b58d3d01f60f9c22342d180023c2478782cd008e0b2433d808b0c121aec32a86070d96199430186db0be60e9402c805b01ce06440958ca505ae12ac168831f08fe26f2790c58d0b060c4c20785c30b8e343464485e11a113c462c78583036e3c0e1408edc99670b3416480010b8a34841ba861705d232ca780c37706e13bb601e807e8dfb32246268c831dbe04c437e4d498b8a0dc40408c5f08a23192649c0011e120b2433d82cd074a3c3c020803918aa234c62d460b85d20dd203ac0011e123c3c1668047059219ec04586090d761a743058d2100ea324c6864ca5831a08ec13882d7059d234e023808b0c121aec32a86070d96199430286dd0c6a180c36d85f300520cd4170831b00b612ac0c88189031a04b413881db1f0e0b3a03ac2c90c16348415b80011e123c3c16680470cf6022c30386cb0cca181436e86710c6a18744698ca51a8632846c28d6305c6027c291810503be) (q (ReplayFast.packedGroup 6 0x7b400a8cbd0ba23a841438c7f1976102413d83f91429020e655821f009632dc03882250b86171c240855713e632e4255839901063dcc7bc81ed1952313c096819906d1020e65b848119720e642e18557095608944f98cab0002304c08280910106313a082c21f0096068c50b40878002162c2c185c7010e041461381db021208bc67e4369812205c2084c10503b634d46728d2b010e0c4c2c785830a460a1c64785c5021209e450e41db820a000461385c30b8e154c0ed81e903da08d4166c01500cd076e30f81050b86155c255839f1a6612046968ce51a56000461381db18b2020e0188083022e0192041c0310b86154c240808283b70e647ab804b00da02440d18170820b021c000858f0b16160c2e3810503b630cc6758287193209ec1668d03045f07b400e822e859b359c2e185c7056e27242e88d6283bf148c7bf41db8b1e160c1438105010e0c4c2c585c703b607b400e81df045f0b34269832683bf00042e285c31836303c6238f4d187e09ec33b41db83be0adc11781da83bf343466f8c8904f619ea0edc5c50b8e270c4dd852303b504162c785830b860e7c2ab8553095604146758d65050e326413d81df03af075c6b141df8b8e340c30e81e9033208dc11a88451065075e13d809f043e012c2e285c30b8e0adc09989bb139205f423f86710c6104162e185530b1e160c2e38287020a3dcc7bc81e9046e183422885c30aae12ac1cf848100da336434e8c650d3628ac6798d6f1b020664024821f01221512041c083046a019a082c58f0b060a1c2408087062600042e4858d03be07843068f4d020a1a6c01882b703ae0e3c17383679d42102419241e18b86154c2408119046e020a0efc5c90d3a0e4c0ef82b704ee075a0efc5c51a0a337c62a810506f609ec4fa41d78b8a171c4e189bb06ba26d2043c06d1e56077c75680871a56339469a8d291eae0b942598c8f013e075c2918cfd06ce3dcc665802d0022178c36e86631e4a34c20ebcc8f0b1e160c1438ce503be34d469484b30b16136c79e40878b06077c2c584db0b1e170c2e381e10b1e160c14381d703be162c26d85c7010e18141c2863503d207b41b480150d36183411983a5823a018a0ebc58303be162c26d858f0b86171c0eb81e199d6359c7718287193209ec4e08a37147a0adc162853d1a0627641d28a3883af163c2c1828703be162c26d8f2b0b92171c04383851ef207a40f683930d3a07bc09681e104ee075a1c2c47d1a110b3600a80d883af3de40eb85c3059a17841c284ad19dd0b362e282cd143517862e184b31a9e3174256c37b13f6150c50042cd946e0d744fc41e180da329c6ba81e11f46356c04f82cc86d3160c2c584db0b8a0da467c8ce919e633dc22884ad14350da62c68583081e17142f08a1b141a3cfc1b48d5a8bc311446c28f3f0bc118162c1858b09b600042e285c31836311c6178f4d0c0a30fa166c2e5005a0dec048807900220b342ff469d8b920e4c2e285c30b8e182c64e8c4d06f6299c5a882cb13e919c634f861901c908be34d822f0bca19c234dc4510c1609ec67940d98392019a043c2b70b1e160c143858d081e036422880871b0919ee2e285c31a12041433bc5d11445178628d8a368a4332dc65685210f7903662e285c70c1a26ec53685e102521d5c06c8275190d17862e285c713761784679827b194118262c78583050e00042e285c71836303c6138f4d0c1119c613a8cf8810f148c04346358392159c288447d9a1a162c2c18d0109b618d423e461f8c3e086c10c8ce48c3f187c67e46559a2e33ec2918d22842308445fc8cfa8c6b34342598cde8c3f087c66f461d9a063dcc66846179ebe0b74306ca4d14ad182615b827b137518162e884b3178517ae2e285c3179a2f142a18bbe8bcb17142e185c7056e174453c422f8b8a171c6aa8d091b0a3acc15b822f1ac517862e285c30b8e29e4539847b14d91516789808a8907086477344818b863d9a1d2c23703d10e1666f8f7918a50d9e62c8f7919f90d860458f1501b908762e2837483c334347bc8c6883bf162c2c185c30aa6155c2b184d683bb09ec7794107820e352c6808399001e353a083c31307420e6c681800f1abd03be10a821f19c1021e6798d850b16160c2e38d5509b612cc54140758a762d0a028c02300f1013e13a8cea801f162c2c185c31e12154c2ab856109ad00062e1800f0126023404a8001195e313c65c8eef1ece3482000c00f012a023404980010b8a171c027838501de041c04380511a62358c6c282b7045d014604380ef001e023404a804f070a17142e185c703ba29d453c80510ba201d2028c5c301de171c2e281dd14f200040078093012a013c0838ca71aea014453683f908f635f42498a7280a300047848f0f01de021c0078093012a013c08386090c3e1b2c30a8ca7013e011c2e285c707ea03740288a5c83bb021c000800f01260254027810701de02341c285c50b06163415b8c8f1a6a34ac29181dd08123cec69741dd8002003c0498095009e041c04382b71a6a02341c28d2b0a4631646968f091eea03bc2e28493163e0eec1df838b0ace349c1a68d32810f00040078093012a013c08380ef1e1217142e18cfd1a02342468685d1010e2c8c192832b05ce130c67f834d1a15021e000800f0126025402781071e12343467e8d090ba2322404f80ef010e) (ReplayFast.packedGroup 6 0x12b604f80db8092036a240c03100c505062e1814084db166c136447d8b86177a15ec5c7057911762e185d888b7170c2ee43ed8b320fb222cc5c508b511462e2845887e716641f943ef8b320fba1f5c59907d50fc62cc83f084d7166c135426f8b3609ba15fc5c7057d0e962e2845c873f0d6c00743858b363a921b3c2ef06490d7e01b8ea08003000461f42c9800230ea143c001186d09a60008c32845f00046174227800230aa108c001184d07860008c4283bf00c403241db809609ec7b74199803a05ba0c6c493077d04c60ce813082e31a7c32b4131812618a2084c2791de5041e31686cb0ca5037e32c8674812300d475a408b81363c2a043c0351d35003e0078f090a42003c78480010af617142c78087184e34ac67e808b1a1e02440dc82dd1996082413481f101be114469840df916e23fc15088dc8123021c007808b0b1e160c1408d0f0002309c7848cfd030e005409a80631996082407381f1034e202c698408b800205c46134087801e3c24048808b056e021c06f81b905ba082408385c71a2e04c466841078b1e15ec13482b70212041c2e38cd902630b640f888d08213347c083c4510331021e04582b70122003c784858f0b06171c0838281021208bc0c68087026232620c6c5c7194e0b6413b89b08213163c2c185c7050218340c684bf0c16042468b8131999a076a084c5c708a2078468f8f4b1061041e04882dc81bf022c15b8091000217142e38c2305ba037c16c8a4e81bf0004749408b801e3c2404882111e1e00042bd858f183e33ec681808b032207040dc82dd0412331413482d901be00c47868c7104c625347508f2e81bf171462a8c51011e243c46e86f106be3b92045c001001e3c2460f809119f615ec2c7858305ba0b64045803100c6322414080f91f3209ac4ef8833054a246a045c00f1e12024467d82d905ba340c62a808f0116343406f8d08811702440078f0904223c3c2c785830bb63404083804d0116181c365861503be00047848c1f00c6322407382c88123003c0488f09044e06f409881091dee0832084c1bd0b1e160c11d81df0211089e784800106ce311a084c1bd074902460078001012205c46194091801e04240b8809083c309dc3054171837a163c2c1817103bf0054140818682e306f40334131837a163c2c18f0281230adc2ed8481012200042bd858f185e05c41728131036e09a40f08f4d033317142e38a4f14ee0a8449941318bb600046178481186e06646218339009a086c7848f0f0b86078411d8c6f03de305c0988f6d0c6e1b2c3328fa5063506662e184bf0a9d05c60008481186e17242e285c718120e4c1bd8f4d14cd0426240800f1e1200042e48c1f1a0a06f40848015006600d40188f35006e06246388cc50726315467f84bf06f6042c68584a50fc904260008f09183e06f42ed8d010b1e160c2c68063191203fc7cc8d0708160a041fd818d142612fc7974105826a05aa06fc5c50b86114406f40ef802a061a048c3a10732353a041c271009f0b340c3400f801e32dc0388083197a32bc6558cb10b1e160c2e1858d009e0b7413f861705b209d44f0847f08f227444ea84930811013e65e8cb11956012c0778caf1972066430386cb0c5a32ac6588f4f04ea2682007c083009e34ac0078001184e33942bd85c50b1e160c6988451021209fc74c8ea9199609a46398263050e2492007c001184e343c67285c30b8e34c416e81df012233f400781ed0aae12f400a8137020902462c7858304fe11441d18ce50002309c03685c5026605c4048808f18b200c47508d2f044e158469985bf050e2882113ca1f159e0a545e54091833611441d18213009601b42bd85c50b1e022c048822d0c0e07bc0f986cb18b218b47868ee704d60a2414a898e82e333940cd8213009617142e185590a9a12ac0b8822713a60a1e13c8c8e83bf066c6988213009601b469681990c0e1b2c3168c8f04f23d5c0ba41d7806e0192084cd351a1e162c2c1856b09a634cc2ae85ea812301b42e285c7074611447728a4f159a07bc0ec81e919f9021e2e382b703bd013e04880830b1e160c2e18287010e345c6b38d630ba209fc02782d913c1021e14380910106163c2c18087021209fc0eb43678002307c7a685e5187d0a1e04182dc83af0b640eb422f8b8e19547ba8f7e83af146c5734087810e361206fc5d115a5024604180910b8e07a40f68137041e04b400e801501de163c2c585830b8616342ab8553050e12ac06f81d706d20d9c26b41d78002306c7a68c3f1e8e303c0258a4d02ee027c13d86c2820b073403340df895604b400e801501de00042c58583184633846458f81045e012c04f817d09ae18c4192869f00ca0fd430c80e701bd02462c785830b86155c255809119d6340c14381d7193102462e185530aae020c2c785830b8e16341438091020a0adc30480311d421024032811d023e1834228869b1af2271c4f489b8820b12ac0778001183e33ec66f8d0919120da40258451013e09ec6858a4d0d86067c0bd409181060414048810886d300c4117c50b00cd076e16c89b08333025c1ce808a81230adc04180ef00da17142e3820b012207cc04788d50dde235c228835f19e6022c09986388213021c68f4105810e3422048cc65010f114430b40838002163c2c185c30b8e16340438cb1182632ac0418ccf1982)))) (q (q (ReplayFast.packedGroup 6 0x9e4076809b01b600940d086191d4e3bac2fb817b010a0bb25b2c59505052d6e12682bc96a306dc76e4b3d85c20c720bac12f032a05d23f4c7e9167a14bc2968b58967b1fa45f5853316c91fa629287e88e1302c439b842d0e851c1e3848707085a1c3a59bc46707d92c7e2d685a30b522ff23c8c0f51b2d1e163d9878506021e42280c4f30a012b9e27984e909fa2f9a03aca2b00ea2cf2515c53f0a7a2cda035ca2b00d528e651c8939054e1d7251cc2a1055a1cda1b2ca2b1ba60d946eb4a2b947228aa340c0b10d0113fe2808b3309fe21ba280c50109fa22a2569c30105fe219226fc4df09e613c459d47e596661f94596408981122a1c0ba4acf896205e4543c62f15073a9c0714a79825e087c0ba4a77826e05aa53ac59705d629ce24e801e94e312f41934a6d826a063a533cd9901da382a532c419083e10945be4a5d802e0c9252dc46d07e1295e2bf8579081d0e061e183de86db19fc351848c86170e041b686bd061517be227844d08da0f2c1f8407983f601e21dac5ef076917c62f885c0949f1624207461781260674109861706c217cc0018056949b293472f83551cc129361a5834d1ce128f619a8341067e39a251cc33f06760d0473b421984323c9a0a2c5bd02890e7e006832084d30e7c134437d9b9e0df46ca4a2b94560d441a98e70945739ac1aa8e6c944716442c2840a89b3166c74741dd843e077226ac4d90b0a135250fc2630951286e2318656942f11b432b4a1588c21732316c5ad0c5a3b420acc12f0cc619a42a78eeb0bb205640bc828f0a0d28360e4806881df06f40778062940317dc333833b0632001c02c410981da042233cc1ed04a60af2339c2e106620c620bbc12f044205da2fac5f50cf119863308672827f04fc0c344478446111a072c09f01c927e604d80eb0cb927d60508015049e03324f9c13d03cd2616154829f10591fa6294852716b51e3615089848e1b27cc3c6870d015a1fa23c6c0a901621e324f9c73d0f9602ac4ba46d18492040c36849e98b8e17324f0c5a10b8127262de8450938716dc22d445187a61144188840e9383167c2e0445388f2114a4dec07d041526ee07c826e828316cc0a049b9937237fc1bc8dfa93730dec1be8e1e936b386413c8e3893630c044d0c5210bd20f7a1aec35d1d0524ce233843d0d4d182e30586868047008c02b46e78be20f8230fc61f0dcd243e09e818891ff04d40db818890f7221c43d82fd10cd05161e583eb1d22102a0a1c143028a165a46ece83083a11d446bc6930d46122a46ac13503760622469c46301ad232e060826e916f0804422c13703c920c600d86ef1d0e033a406c80d1b6a068471a4815806a018a406c1b1033606bc6d6480b89ee13c459c47e589ce13ac2708b308faf13ac73d8e3f096639c23dec497093228ba3acc4cd031d1d5e04a8fac8dfb026c04f8dde86c301241b046f18086007a377c49b0b76165a083c21b026609ec0be810705a51b8e78c80e2847b06f411e46df84a60b0236ec2771c291b6e1e0841307c11a061e086808da70f04209847b1d9a0f82365c41308f63d54364c48b0c0e1ba2340c4131eaa0f8434086e68d8f031413546c588ce173206bc3d308b1034606b801301a11b0e2e284650b991b061e683ea86230bbc19343098612005c18846bf88f2122a35ec461079a0fb235dc3cd07e11ae62e285cc8d6f093413546b38b7a103a356c24b0d391aa61e583ee8d4f0f2c1f6469f849609b234ec5bd05011a6e2de843f08111a5e1e186959d961a52347c46508b11a360b086468d0b0eb4246467b8afe1732325c5991d55188632586208cef0934160467584660b7222bc3c308ad19c6231845085ab0adc16a466f86e20dd41748e9c8ccb00a404981b3069a016a018c0310101197e0e28f888cbb09dc06d40d9806e036232dc16902d6093c135465987f2039232bc59b0b9919562368ed88c9f11bc2e642f185e60bc42cb464988d20e3a0edc27b03b63bd40ba464784963ac21f4c3e90b99190e2da845a8c1f11ac2e645ff819e035c0508eb081670bac187407780ee02cc30785fe8c730f0c2a246358c6a120a15cc2470571004675380108c1b0ff407245458c1a15122fac5f500b518d6317857b056118c613c84831dea12b2316c5eb0a4118a6173830e85db03cc02b42eb85da0bac2cb4285806a019213ec27d0b120a12313c17b1e5a0c6a159c5bf056515261d585488333005c0cc4407880e1022312c0c11d2d188e0378f6c80d71374757405180d601421b2c3511b99016e023805a80af011c02b405d808e017202cc04700b1017e023805e82eb012c0ba407980d601e218ec04d06390c6e026831a80ef01ac03b407180e20d9218cc04d06310c860268320863f013418f4179809605e20bec04b02f905de025817682f7012c0bd40e58092039206ec04901b9038602480e081c70124071436380e20d8a30fc6d30d89187636f86228c1f1b2c30746178db6331a30ac65d0cb5183632e864e8c17197432146098cba1892303c6a90d4d181635486968bd71aa434645e98d521a122f2c6bf0d65178e35f866e8bc31afc356451b8dc6146a2efc6590d71177632c868e8bb71a7c35e45d98d3e1ada2c5c69f0c9115ee35d86468aef1b7432f454f8dba189a2a2c6c90aed148636385768a371b042bb40118bd20042241c04b0905) (q (ReplayFast.packedGroup 6 0x5c08d807e8d2b150c2d385d28a3327cc65a8d0b19c233e41ad852711f6146429589008a330f0c2cf845308f21a5430282610dd2146429048fb8a5623ea5acc18316b1344e41282991251237e29388de905f0aac4174d0f803a079a686c3b706e124565f7853512292da62998b68944b10a45124d0b8a4e14ac4864d0985422162679c46919e5341e1fe8df49a0b0bf44a94d0388f6174a680c6d519ff179425a4cfb8932150c64948f391e614ac29a8b8099ef08e416e48f391e6149c47a45eb8866254a1ebc6070bd617a42d483c108f60f5a4f9c8f1196a266467b89f319cb2fb429a891293e733ec4f9853519c91a5e34b826499fb16f42044cfb93e60a3c5174cf7996a33dc67cc5270a56242a67bccb5133233dc293852b051e231a67bccb511e227ce23189f291bf14ac46f499999c222ee45d8535133133ce1db8494977f0edc2b449f38dbe27a44f98579177d33862938ce099df0eb429c856899d70a544a24ce985421f6a672c28f1191338629588b891e332d4477c8ef11e12d662dd8bbe91e32d6429a853311e12d66483853716b132ce47789130a6e2d9a477c5290a4e14ac4774c4d854225925ddcbbb12f632cc55b4bbb989a2eea66fc2891451337627089e099b332fc5f64cc5998a2b72668c5290a4e2d7265dc527197530ae2d18ac8983f307c6154ccf851227fa666c2991035315e1508c56996b154465a4ccb829201cc1074aa785422a9a660c2a115b532e61508aa4996b32d41018cc11971331e20b842d162933062938cc1198b14cc5534cc18a4e0a8465fc53316cd32e665a820319722b7465ec2a117d932e665c8cbb8a522a9265cc2a10a522d724aec99909ee257265ac203196932de2938948996b32d44b5c9990a6625aa65ac5290a4e25a2659c289141132c61448a20979320b4148892e857f2f2422d420384060afa657c52717ad32b629389749147140c27588a28c9711b43254cab88da16644f44ca9851e0a944204ca7854a20fa64cc4f109ee257a63fcc4718fd304e6098aea8d4b122c35285c0985f30bc5754b8f88f62e3a64bc4f109e62d02638c28f1461319613e8c46989f2a5414a89ea985730fc4a44bc598562f145ee8b8a8feb0aac40f42038d72080c3fa486385420a944314c4d85420a3c4e74c478542311a4e9c28f13a530de56e8295145d30ce119820e985f0a7c3dd4c2387aa007a101ca4d040530061508ae297bb149c5c24bc58542313a5ddc93d052a2482593cc71128911f623e8942924b0a544924a4d8b8e11c45264801855a1cf23fec2ad0e7d080e35c82030fe91fde2dd827e8feb07b400e837489cf139c4f047ef885210b459346978aea0f8233cc289148911f614a89268407080c35c835b08fa19e42348c968cf30bb433c8c33186e14943fb80b118b6149c2148bf30d2e2eea33ccc2f17ba1ff45e287ef10021ffc33c87f4978b02c42968c1b17721a545f747fd98022f143fe8bff0d2b114c1e184290d2919e62cf842909e219e25c4c2a115bd1a5e34b84528ffb1ff40588b88967314f42a18b38923310742198b028cf317041e18ca688a70f0c22943ff8786114c2148ebd13810f5e1ef83ff065e12221b2c3d70b2d01ae03583648707010c18742038d7215441c18203046a326433c8918949f308c6328c4c91bb32a45ef467986ea0bd40f18eb306b619e46558a4f18ca2372655c1e30cf2308e6098c2298cb149c144829d10790e0e0f186b906ea005c632816d0706325a527ca4f057932a623c8bc687070e0c2b685710a16155c5e1cbc308b531961078387192d237646e8c64994f3af42294c4d8a4e313246ec52715962b8446e8abe98270a7415088ae923324646098527133a0aac4124ca585322172650c52715612b562938ad4993b0bfc69f4c99876e19ba64bc5c7149b17342c082bc926f149c53f4919929229344d44819926e206414c89189907320c5c24c93862a12d2647c47b0915322e1628a7e8a3314642e94989938217042d1898899130bfc75d4c878bd21b5c4e04a2b94562cfa1b6c41301620db436d46b988c611642bf86b898b7149c62d4c8385422ac263fcae1051228ca60fc2a1183d31f65758289148131ee1508abe98d731ac5714c7385422b0a638c295125131be1508bf098d70a845fa4c6997be0a8456b4c658a4e2f5c62fc2a115a92f765e9852d17b931761478a248dc701243714c5b8a4a2fc262cc42708522cca62bc2a510b9315621384291681314e14c873298a30a3c15382a50e29313e5588527156531365708c47851e275a2a8c23705b911f623e845b0b661542621c4270852104c58b4c3f852a24aa61dc94b125a0a544d647f78a4e1fda61bc5250a4e2f52619c5250a4e2e0a617cb890a5a2e02615c9750a4e25da613c7430e6a0a543994c2395d6307e14789da98372ffc2968bec982f267429389a8982725242938944949b0aac4144a01884e10a44b042ed85da2664292899a85db14b429389a685ab02545004109834204220a2c43f0289086e10d82d483b7087c0ed4131842604c203cc02505d900b60168078947b28f45264985855a2612405c4e11015188e10d8622981f03fc03440d788ca035a028c08d00a13026021830c97f300ec0b74bcd8a160c9a5e4c58905812f0e2c482bc977f094c13f418b826a062a5c8c27902e9036e2c984d6810b) (ReplayFast.packedGroup 6 0x65c71f4717930a1cd438b8d6a99cb35bc1558ce49adf24e4152884c9ac704d462f46ef84961bba547ca8f082e10b454843658b720d9268bcd171c8638140fb8e2e9a2f345c0f881fb1c05345e70081f31c59230616382c511811d766ba8d168547272c14d875c852f0a5c151892e94cf299c07980eb1b3d037604d80dc9a6b08dc0f68208843b08740074d2187e22a2e2ca826a9037062462f47358e2e1cd4157881a94932a2c1618a4898bb0ccc6e542bf98ba0afc5bb4d0f877615c24efc8771116109c450480d901a277a672c2a11039310e1738a5484b7339412d48fb912a0a74563485391f624fc428c2a510a51fd642887f512792e4e2de8364960b02e400f4a55849e094400f477784aa095c00f46178c2e1dcc21b8b048c2f10c421487768097012c30b48fb854223ea4efca550596277a431c3af091920be23d8b92885710ac6878d3516f91e8e4178863116a0a7457945eb8bd60a843d14a9399fa10341ea8326940302f413747a78bd61e8c15082891a4228223d1c797153a2adc2138ad88f2f2804216842915251d6e161875a8f2b1e543d1847f0f2d1e863d384750f4126166b18d6f130a310a6b7c86105461dba6b5c98505561c4a666cccd1ad60a4414987269ad71d441548842999b277c43082970edd292e52582cb139d32d6445829d12f5203616382c5138d06c640681b50362068c6d440a18142028c2cb4ba784ae09fa417c82f135d2ad62388394936b0b2c4da4717854e1c5a4a7c5a1174d20ce4198cb5129d20ce4198ccc92f325e455a477d8efa35ca20ccd6f1ad610bc20c8b16953f19bc751496392c62a7a663c42d08721e2258ac527198e2c242108b72951f2a3c2108aac8efb2c543cd84150ef935d62dc84d2962b10bc20c8b149ae72dcc3c78423161135be5ba879308462c326b5c781082a1e7a6b3ceb70ced359670f8d9d0676386a615c28b184f0a343934baf938217041508c2a948f167c2d18bae91e3167c2d28a4688a723c461382ad08a5358e4a689850e85304e60989a882a3054c0a8881297f304dc5fc4d6185ce0ca26afc1d3050a07326adc4e317f5356627b84f909e221d24bcc2a112f12bfe6a48eb086030c0457f446b88d627a2649c53b19253416682896495ff0bfc57f4d558a6a22fa62ec3c307922dd25cbc7a9084a2e5a623cc5d132123f620e8c468ba7174c47e89288ba70a3c2e94d4f851e262a623c4370f312c9e6238b269a9713cc4b04cdf8b72165c539c49b14e52e065c0801e92af25f421089568d1f0c141f8430d80860c3400e816a8aeb15d422a467b8b8e119433d868e9793337c5e44d4982ba059400f485590aa0a5441d49638542258a667c913131d25be4b78aaa98bf16f41414ad198be26424e9c2a112e9263e485852b17d92496568899491c7238c150892491c7274c4a046df91c61b7c45f46798cf226b24b7cccf12dd245648a898e9a8719dc75b8384922714d4293891291c314d446f88e09a7b16c41228520921316a41e4847f1eba175a364c6c90bad241e48385250a56149c484479588f211ec3ca4d3985fe254269bc2f1065934d621a8b0c8ebf0abc3af4d338f1e0aa45594d3187aa165a697c0a71d9d34b617d83af084e3b1c1c045d98bb2141a695c53908b934a61448ac69a4f0f0c22a442b8856343a691c429085a10c43bb4ccd9a460a546664d23902e0aac48d442b885610bc5944d219452109c4f84d1f94120a2c4454839854a0a3c41c4a019a3e2aba2f5c5eb12c22654213897a8bd7348450085ea9a43255c21689729a3f10cc5474cb5996a0a24145886090670a84152828f10651c5e15082a50e2d343e3d58d0d8f02109c3c94c43853a1c9a613ccdf184d2dc6219877290a30a84152885092332dc462189191a19096612c82c094cb2dc46218ce50f2629945ba4b7196e2347c6874b7196e22df42108b049a3f105c2168b109a2f0c9426a4d0f965210545cc4d0d96ea106c5864cef883a25525e4c743125e0a4c4a6494f97922532417c82f129d339621b841d08661dd212dc25b084a10e4588425b8eee10843cb425984b2096c00f4cdf99be0b5c4788289053e1d4266fc8f113be0a343b74cb590860a744ef4cb186ea0e5248bcbdd0a56149448b4cad8b763d8a4eacad1051e0a844ea4c83864a135a5eecbff0a62244a488c91109e213f4597491197d613dc59f4907922214c4296890692232fac29a891097730a9c3b5472f854e1cba5c7c479171d240e2cc8902970316ec24e859695a3337c56c49f388fe11e45cc491599622b42481c46f13d12006400894491f70aac41046e9852a2472101c6e911f6080a47ec2a70e9523ee655837091eb0a3c152883c91e30a8414782a70e8d1816150860489130ebc24447fd88fe2e5a374c2030b3211844f446df85122332302c2a70ecd114e14d891a8407080c2298b81196a14d447a44538dd2080c2298bdd13e6154410187fd0c0a1b7a3fec28f0a4e2812374c5270406320c229c20319590afe1e08b928407114c4f988f104060afc302cd0f06e9174e14d873c88a7114c4f988fa8a331ff44a444538a3227cc65a835b122a23f4672845317a614d448144538b3e114c23c842907fe181434984dd0dd21a8c2e98cef091123f647e85351771342e2e38e8e8a3327cc28c88fb9a1a32d447d4ce18a4e242a47dc3750cde))) (q (ReplayFast.packedGroup 6 0x24a427c8d7118820ec40d5892d02d2336a11ec5790b02166c15b8987047a208414c8281124508f62cd82b7130e16644b880f50af2160422c873b01e602ac156829b0f9224fc49182390466049c13f823d089230e222cc191056e022c07384f101fe11646b8802599463104012809500ae17cc30880dc88b3166c4c3845912fd13c62cd898712fe03d46bd845989ee255215bc599056e2dd4207c0ad0e4e2b1c14483ff14250ade15b808b01ea166415384590e16103c0938239089213c46bd44598b3211641ffc5790b020a0215bc70707fe0adc0588727054a1c7409187c28e4f1e7c09187ec856f23ec15088508117022c2bc85810b360a0415b898712460a6439981bf10410ade2c0857905020adc2cc845914261ccc14581bf1129116614782a11406274405881230fa1103e2cd873b0f3e0a843b143ff8e0e166c0568987055e208215bc0f50af216042cc859b0502114c08c81210e161124075c0eb193d022e2bc85810b32166c15b81bf01161e7413f845306b70484227408b856e07240538101056e06fc07381c503920644399835b05ae08e428684ab0f9e0ffc661808b19090ffe10f875686b70adc0df858118be1ccc22081c901ea172c2bc857f081e117452b81170e4e11641ad83fe8eaf05ec3178efd1d4e17cc4fc8c0d19361d5c64047cf99c632340428c248e671ccc671827919191c9e2cc859b177618f417f8a3318ca24a231ec91d01621f3a1ffcc911852339c6928d3b012a18ea1adc3130b32166c5dd84dd0b960be4184862905ce00f45e6839306b6045c393847d11c60ffc49889630c7a0ec457847278b32166c5dd8d050a5a390a207c5790afe158c28684bd081d0ade2c0859b056e0af634e8832856f0adc2b18516856f160434e82b682d308dc0b442b7856e03cc393811d05791c9e079811d0b361c9c14582990e851c9e2cd871318a21c9a399c27704ea321215ec59b0e661c541528750856f0b5c3ce8c0f184a16042cd82bd1822207c70a8b51183a305415b82631031207e62282231832207c30c89f91819207e13a81711dd63eac0ba8c1d116e30523f5c5990b361fac68f897a8fd7166441c85990b36248414c881e8e7302540498d188e6f026c07047078b32166c4418b75054a25c20b6c59b006a05b409b81691dee021c105442f854a1c8207ac0f50fd61c1c21780ad0e6e10443ce8a488e6f1664686811b0f551c2629387ba885f10bc2cd842d08621cda07ac7eb0b32166c74180f50fd61c242cc8b710f251c263f585990e1203d43c547098fd6166407a8e930f251c1e07a87eb0b32166c3838e970e121ce274bc7eb0e0e02c405485991d2e2dc43c54e978fd61c1c05880a91d27166415081210ec11c1e2cc87069d0703d439c4e6d9a8a39860218c929c8719e45774d058b36267405887f896fb063c0e546798b3619e23f6c59b0fd91fae08f87ea8fc716642cd8b0d12c202c43f149758b32166c68289748fdb261c2cc8b7501621fb23f8c7f101622df23f5c5990fd6246262ccb8518b22f5a5bcc42d16f137ee5928c59160d2de62198b789927166431447eb88221e723ecc52d168913ce2cc8b85171a13cc58647bf8f6a1efc2798780885f166c3a1842f12c11e762bc857f081102a62cc859b12f61e4c05487ea89e31e64278879c8f5b207405887c08f1302b43df470b8b32166c39d870b01621e223d0c5990b362ab449f80b10fb11e563ca87a10f59193e2cc864e97272e4c00f463d86ae37ec1c044e989d2324a0d4c1b3035218f250ac3cb0cc316f420542e38b32171450a407185c601c433083029c730874174800e8d370f2c34d46899d720f043444e3581461162237c46f07e119261db86489c6309d45b2c21f02f5161e2c38b648c4f12c410f862682a7060c0e6414f915220b40a98812829b05340a7899c9c3f13ec5f841b3804e387a02fc1b300bd38be2338ed88c7b18f41144e2d9e2e197270fc1a900ad386e298852d11cd386612482ba9c2b04f40c34e0b82d20414701c24b007e09aa282c4af02ee18cc2ef850482b312c40ac831a939b138425b493b83be072a48fc93b139a0a8448f493b852a0a3c49d4777818a09ba1d9ce030eee317a1ccc3990765381652a801f016a09aa701c49b0646135a6b1c3c1082e321c1f0481b8496358c40d461f81923b3a2ebc61f0bad38062ca858908111bbe2cd86ee9bff060c13e4cdd8daa337250dc5c514350e861d3867285cb0e8417283189bf719fc3364dcf88c63aaa6e6c1031ed536d605883e28dcf1b9c2e04da9846e15aa6cec081041d366626681889b2f3b3c0b642d587360b52098c27902612ad603e8ab4805b023c01646c188c21b02418c01d106115261118548959f0fec5674159835a056231fc0490c7d1c2605587089b2b09d453c4059868e00a402c4d85846a05840ea4d8182c23ac26bec5b308b535d64fd8d738a6628ba6b7c9db055a1d326b5c443166d34c60b0838499fb33f45ff852f16cd33f6292852916d5317623c8ec8947b28f46e28c5d1bad2e4e3bb8b92979333f42ca869c976b16ec0c18c828dd30a84374447d93aa11f2229c453179124c614a82a112612bce2c9858505012926218842d0ee9132e265859681fb03f40e94745858a1d124f9c5bb09ad20be4f9882f176926165248af2929f16f46984735963e253a0cbce311bae) (q (ReplayFast.packedGroup 6 0xb0c46c43b183be1d6c3b841df83be1d4a1ccc80d13090d6e24b89cc856f02542fa82b686730074193432d899a007419642d5846a08dc2cd83ff10650af66848824856f0de41cc403d807a324a11ec2e9061d07de0fb8e2b036a36820fbc1ab035a36b20efc7450e8d05a629a88da8237282c53582c3157103ce1e0841707c103ae0c181d2815302a40758d8b03e2363a075c1f303ee369206dc58901b502ae6f084a51bd502a66c68da303f636ba04dc3d30749022e0b08a00810b0f64338407982c2082202ccd55133900962cc859b0116009402c81df00f226744bd874301e602ac3e68085186a075c4b082ff1a7502162cd811b132a0ec42cd896080b3009402c808b0b3202a40428b8d0162200c0918aef013619e2042c08b00b208f401280a904c603ac07f84410136143428b84ab010a0af409189d5056e0ec40b442bd8b321f8c1d887f0810b30d46698c9b0376021467642b78a5a2b82075c79d047901467b88050815b14b44ce40a98b36267429689ac804b0164045802500f202a408e80250116016411e8079056e142c2cd899d0b021a7449787331d0a29b41048d54815316642cd897b0e8603cc05587cd0232253438b84530af2160413f81c118420b646124079811603d42cc8079015a1e4c054829f156e049c22780ea815b01e408e80e704c6016404580250af216042cc859b156e2eec144829d057a32d203cc0b1015a022c16a870f02321dbc16b807885ab02c40568263004a016404585790b02045c08e87df05120a743ea87c7057b0a0c0dd81c105a908f604585990b362dd4207898680b3022c012857100b22eb42968ba083bf16642cd89ad0f122e3202cc0250ae2022c07a81df04c60af407383391af635c466d80ff1882016411e82890fc6048c54e43398ae2077c15e82630af215fc279833901fe35a468d840b19aa157c01a8b4517e2324c64e433984c615c419c845906a60d6c66944598ae2098c19c81b5057a2d1459987e310ee137c09181d303062a7414484f086b70d341a983411a7639846a6433989e630d46108c150abe2d145f882ff067230a47308c2c857b098c15e87bf015a13ca15ecd7119b60a1462080f30f0208f619d834708b1077e2cc859b133a0af44bd408b804a03d42cd808b03be08f41ad893f1272251427b863d0ae235ec6b8894b08820ec44a1463d847a166c045835b127e009407a85810d3a0adc2cd89450a5a252c285859b1236169449c894509ee166449e82ff0b9615e42e086cf08a219fc1c088e286b708f42cd835b12fe149c4c1435b852a08f42cd863d1252149c49542d5982a1ce41ad8c14856f15e42c0859b1066144c28b8283097e15b211ec2b70542022c012823d09ba15c456f84f7153508f6150828f011616042cc823d155a1a744e7423d847a0adc150826303be022c01280f505aa18f408b87a085ab0a84147859b1066272c4ee82ff0ae2142c16a89d88c7b160434e423d85420a3c045858104790ade150828f01161604296823d957e1a744eb409b8af2160404d828283bf022c01280f50b3608f40ef82a7055a32da0efc59b1472077c2cd823d0a4e1cfa0efc1df047a166c38b859904c60a843b082ff056e1db42b8850b0ed20b5624b84a90bc2337215bc52d047b166c11e876705421cf211ec59b054e0ab44a241df8b32166c26e84f709fa15c45c187b3015a266a04dc51703061432045c02505b901e62bc85810b360a042294025847a00943ce859903be01e407380ad053e113c55b8127015101e6012826300f209c43998b51190209dc664407983be022c11e80250f3a098c2bc8581056e03fc02c807901360a0c278409b8b020b5203ccc1519a632040da809500f2026c77880e089e3166450480b1022e1f5216ac69d16a101666b88cdb1946310404d80e1012a3a9c2fb82d500b211667368d56856f16643c9844f0162046c38741df811608f4012879d04c60a9c14782a103be03fc0348087037a0adc66d41df804a0a9414782a70116077c6b88c41012a01e42f986110e6e328a0efc025054a0a8414782a7047a098c0ef82b7036e3054669809506b701e42f986110e6e320215bc5810b32166c15b835b18be27944e581230c790d6e2bc858104fe1d2215bc5790b0213dc27e827f146208e44eb41df8b02077c27b869d1079077e2cc859b10ce213438c81230f5905a614489f0804b08f43ce82b7011608f40b485790b02166c01281df12b213f44cd8239128a0a54140892883bf05a42c085990b3613dc64c8953047228e449c8117052a1a7431e4025811635c411e81690322077c07380ff0049077e0458d71047a05a40c885cb0b360d6c620835f03be3514633839712ea0dfc69c896886b703cc04a80790be6184406e8ca2856f03d4045823d0b32166c4ce897b056e0af64d682bd06b635c44b082ff076235144ca835f08823104079874286b7166c6a5899c857b166c4ce8d4b1af50ade2cd899d011608f40b482351aa905a62cd8169105a26743ce82b7088203fc4b0899509f635c462083b10356068419d89ad19b633d46ab8569026a366215bc5990b3625ec38b8743015604643e6416982d21e742cd87170b320d6a0b4c79d0b02166c15e80ff088216042cc859b02461a743f5816905321ccc412881d030e13dc17f8015003a0c3c6a241698fd6166c40b89270c7a) (ReplayFast.packedGroup 6 0x5d430d866b074237d202dc00b006a1c3a010c021006f06440278df7035a3c6c6f040219bea002c6f48ddd004237e411185d1006e06f402d8de70c8a09dc16c865105a500de6ee80211bd237e42e880368043002c01086190b16016c1668d9880b7002c6f4804f1bee06f46f3827705b201bc6f980f1056500de6078df307f2303c00582cd0312061c267845d1792225a010cde91bbe1bf413b830a8017013c6fb8de300b6064401b80631be603fc1af8df5001637b409b8ea1050a379400b80211bc202ac0998327095608646ee862b0a9e055c0f88de704f20392005cddd1bc6016c0c8804f1bee12c40318df306be37ac19982e11bea0e9c18d86691dd6199c753827902f2002c306406380b606446f1804f1bee018c6f5834900ce37b41708de91bea37741d3827b0c4d019e6ee804f1bee018c6f5834900ce0a1405580f10ef1019e6f18037026e379402d819101ce18c46ef4063809e37dc2df8de31bba09e40318ded09620cf41fd8b3b13e22c5c06d8c5e80c700dc0eb8ddd00b6039c0c88de3026e3a447d38de509560fd40d38218806f016c0c88de3009e37dc6258c491bf212bc031835f006e37cc0eb80e71bba09e4033819d067a18bc6f68ea71d223e9c17385b90eba0fd42c8859301c2026453a4067809e37dc031835f1be6075c2df8de31bba09e402d80e7006e37e4257819100ce378409781770c66177c56785091bda15642ad82e71be20c3c1928933077d019e031835f1be6013c6fb8de31bf212bc02d81910386379c2ae806880c7013c6fb8de31bf212bc02d81911bd6019c0318df3069201a62df85090d6a3bf47188de880c737e40338deb009e37dc6f1805b032203fc0348063068a37c424985ef077501a607f828480cf37ac0278df71bc612bc02d81910ab2156c2ae8df11bce070c6f080ab02ee18cc2ef8067031a37ca033c3490b7e141a031cde10156141202dcc0f1bc609f40278df31bee37a413a81a30b7e210a027c0631bda013c6fc8de900b6379c0e480d90ac6303c6f582411be60cc416b80671bc6087c13a8ddd07f605d430c861b02e219ac1698b3d0b9e0562033c563097e143a031c0631bc607040be801700cd018e74c8de100c606446f48d950c5e3a9c0e48de704ea37740378df301e2038c1fc8df480c701a403380e7002e064c6ee8a711bf20884192405b80c6378c172805b01063772026c04d062e17d2072cde901fe02445068df71bc206b40bd8ded01ca3a841fa8a5c82f703fc5068df706be37ac1d382e10666189c03481bd1bc503965068df7012237840d680e500d218640de8eeb14f2378a037c21505b205ec6c48093021203b40d78de31e3a05c42f682d3059e08a411885cf056a07bc2ac8e8d1bca01bc78f85411bf213342aa417b85b2085411280ff050a01940348df5002e05ec32982d30ba20c9c6fc84bd099a07320bdcf1705a203960728dde82eb0fec07880e2826f37a410f8ddd1bea377c13d86fd061618640b885ed1dd605d46f081370476379c0cd82d902f60b4c16784ab0b9e0ad42aa81e50ab207bc115423b8122070c100811d04750c2e072865907ea37cc52e8ea085cb3a646f081911b2a18bc753827500b6377c0728ddc84430fd411081a7033a12bc6fb8e99172237820d3c62f1d4e09e4071419d844209e40bd4193806a157a0bec4c3064d056625584b10aaa158c6fb40ef85d61bc2044c0f102b203bc04441599506199a044c0891bc603c40ac8d89012606cc2f9861101c50566078815907360cdc04b831900121b8a0accdf102b20e9c6fa4159882219cc6f580371db607046fb833d05ca0c646f782df06150226078821304f22a1c0ba408380c6378c6078edb1be637ac109819b01063a646f0408384f203c40978175011218cc335867280c708940278df9062612fc0e0890f11aa303c6f28de1040e37cc0f88ddd034e0fec2068808809f016c6ee804f1bce018c07381591bc6070402d8ddd009e379c03180e702b2378c07f8df307523b6c6f586730cce3a9c04180e282b3085c1d4819d096609e40bd862f0c663a9c335839f01c1013e02d83a901b207246f58c0f1be619cc33386691d4e3bac50680e7009e378c11084b304f205f400580e0809f038c138804e80c701940eb8deb00b600d46f080631bc607040344063832613cc25986691dd605da026c2e10c2e0e6c026831900b7341c6ee404d805e19ac2fd861700b63624031804d1bcd016e04a805a809b3cc41cd804d012e067c2f380ef842a37a2031c3171be60d7c6f582e101fe185c1cd80911bc202ac01781ad02b2378c0de80ef00c61a7c00a818909560c6c41287210cd20a9c2ec43178c2e1c2c33c8707062e37746fa84870c7a186c2df80f10bba10ea383c61707361c1c18f470f826a365a385c617073619e418c870787f6377233cc6671d4e18f66fa8de91bba1bf413b860c8c2f0cec19b832f1b1217d66f9835f1bd5067e0368dde809f06f4027419d833e064c0ce8df71bc23a646c4455f832a3782279c4b305c20ea419044398872371419d8e6288730cbc19a8dd0885710ac30b8d23087210cc3c544f19d623b3c252c03f019d1166635899e80f308d403c440f99162b82202ca3515c60b0c54044038806275c1658a5088070b1c16289be87ff1014201859687c30f8446188d1059623921f0c8c1119e))))) (q (q (q (ReplayFast.packedGroup 6 0x81a159c91f12dd09963058264853f2b7c637899a845708ac13dc605100109de201840484832a544ac82a1166508ee56e8cbd013508ae57087b5053e2672006c5890b020032114cc71133508962c4800d8b1e16540064223995e2f7a110c82f179d087e05b80c3003d086e20a83d6843316a4681408586d6021210ac5a106b5080e23480e4813f16e404f41f988da1a3a0a1c43f14290446088814283ef167c39a41f1835a10620f2c28f1855077e27b88a283bb2c3c591847b1635070e4718914819b033406880410d8101a60348439067e0cdc1988dc280d301a40e1834b068637220e1ce5d06a236fa034c0691cbd019e0628066813726a44ae89a90386264c04d8983083a07744d5847b03e107764d481dd12920a544e1892a8137026c32189aa813707944d381c3132607744a481f703e211e44c681df058a24d4101809a83bf070c4c981dd129226a40fb81f108f2263414a892b13821b6430a86d70c0e07944d385d505b614e40de8225091a0eb42b781df0a1627220fbc9a903ba25240e18993085210dc4bb873f0d3630fa0f8c9a90386264c7b089c083cb156417641dd83ba0bb20efc46312d507762a888ba83b706140a341d788d23aaa0e4c3291ce1070e4d48121023e14620e0c49709c612d2034c0691cd506f66098c5710520aac4a441b9987606e44ee82a1148906e6144828f15dd06de0db8bfb0a862ffa0dbc53d0a7e2fda0dacbfd180a14ec60141b39c0a030476741ad835a108466341ad835a10942188b02835b1dcc20b8774835711b41f541a989260eea0d3c52711d506960818e1883470924300419f9036191a080c2c51ea9038e0718100833b3b540cac6e50c9a1a4c2ba82ba8327370c1bd8dc082fb26e470e417982f205f443e418d85e20c9200ac0150032033a0bec87b02f20bec437417b808202ca0bccad310f505de1cb846306ea0e420bac0a3184505c621083151a023b5a0acc467018a0fb42ca83cf07a23524136415784961bbc5c041438072020209ec87909f22cd209bc47d124904ce23c88d708a904be4178be081c7068c0fb405380a62b9c07184f709d62f92071cae701c62fc2096ca9d13e20a244b0410183ee06840ca8da681cb15e42c185cc81c72b9c6ad40138032004c0b540db84a60a0206cc30714b502ae70186468133092c060826c811311040418183030a191c04483d50646102a044c0990111027e24d832309a1026601f80350201022600f80b51b2d020e1258c5e80df0a943a0406d9baa37642e88dbc80d310e41a38dca80cf10fc353406394ce03c407b879080bf077c1d882c705961d5202dc3911d66118c1cb40538fca202c26f8b44809f0a3c4ac404d883a10a4556403780520d1c15b402f9c162d42005c2e714e1002626384cf0b2d001e26284ca800b00146f88009000e378c0058d891bba18ec6f44009812a0022002c0050011009e1df8e8b077900166f48ddd00ce001c6f1827b006e001c6f186191dd606840038de304f600146fb81dd14f2120c0498de11bca379c100865e800b001c6f181a51bba377c6f4827b00ce00dc0ed86191d4e001477585f700c612ac5b240218aca0efa006c14303d9001e00380210019001e00386111bd2013401b40078be6001c004c0211b11001e00380091bee06fc0dd8de71bc2024c0d94009800e00240178de7036e3784013806300ba0d040278dec805f00bc003809300be06cc1a08de11bda29b4027c4cd1bf2013c6ee402f800e060c0108d89005e06dc0dd8de71bee024c02985f30cca016c02f402f80423624003818300123784013802f1bce06fc6fb806300a617ca031c05d069a016e1a08deb1d2237b2029c2710c2200de6ee84ad1bbd00be0108d89004e09c4004809300ae17cc3288de901260b6410a81a9059e07bc0f88de5056a3a32003c0211bba36240768de91bea377c004802f0312061c00384ab04e237e425683ab0446186401b81710bb6024c031402f9bd21bf46ef812d026a04f46f08de503f2188c7168636801337740c880211b1203b4004400d80ce3622004cd8900d237dc00488d5005d00266ee80691bee12fc6fc84c31bda0ea46c4800d001237d2006cd89030e04d401740099bda0ff46fc84ab04e2038c30d866b00b60c840298009001a18fc1118de880d306d46c44007831212fc6cc8ded1bba341c0c38ddd1bee09c40c484ab01c6186c753866b0bee00846c4834100ba001c18e406781da3772031c5491bcd016e1fe831e809f00840cf8d8901da36246f482231bbe37d41d5804f004e37840db80370126379a027cdf50ba20eac37e8ddf044606440248ee1012602546f38df1037e37dc13b865d0c323a9c0b885f70436111c02e8de5056a0d5409e81e51be608d40c64037813e01b413b863e805f06ac6f04021809e37dc0058de9004237b402d81b9005e00dc6f580ab066627ac026c2771bb900de005805b037a379c0dc8de1004237b46f4835f1be6377413b83fb011100be0108ded009e37dc6fa802f06be37cc5e4833d0b7e0fdc58b402f9bba002c02d81b91bc237ac01780211bda0b840278df7066602ac01b804d1be237d41d3827100c60ff46f983190926198c2bb830306ee0eea02dc04f1bee00846f68037181e37cc19e8de900b6377413b883480b7013c6fb8037181e37cc2df8edb00b602ac454406387f6) (q (ReplayFast.packedGroup 6 0xab442c45438b76092c7b145418f320a9c4bf453f98f625fa29ecce90f9514ee600899e8a13270c1bd8053030616ec2848593050514261bd8053030616ec26e8f5a840f081c3d7430b82060c2a04cc165013113fe125828289e72b6c150899689db13b44e58299109913b614a82ab1069115e6988d4287530ea422b44e587aa337a258ce87095d0ea61bf83a913de0a3c14c895f1a6221d21d4c52d13d60dfc147829912b221bc1268d8108ad06561658c5d08f2040c0ca437f82d2067e2748b3282d313cc1bf819f051e0a640b48cf7103905a6258819f05320dfc0b484f3009e13941d484ed09fe0b2c67b886d033a21ac2998a1b10c913fe67b887889db33dc3e043a999ee0ea2272c4f306fe067c14c8cf710dd12c6090837e833f0dfc27989eb0aa2067a099c10302650dfe272837f052a12c21bfc4ff09c9056622181588547171422f865680e30f0c038416989e605a40918cf706fd05a627282a3025a13b414a8299109a022c0b444ed854604b44e582ab106a022c0cf44df83ba11e423f8b10893f08cc49d8c32890f11d41e486d0809f121c2e1804f0caa137a243c5c3009e195424f43d789da2cb21d3c0c507ae0e9a1bfc37f05360a6438c437f8e920abc41a40cd9c6a03321bec0c51d9d0a8e24382a31539064e3bb826b02ce057c2ca81f91c0904b6284812c82fb05f4076819306fa0de41bf8d928a330a9c38c450f9bae03b471245018a021de2284c6e913960a3c49c404f9786013a136c01504d9141e27c84e110e11406153895889ff149c4f644f5838a15b2272cc4f16650c7e18f8a9a8963149c54c404f809e139423185c30962195c27a84e9034e149c04d82a50cea21ca27ac4f309622cbc295855111cd12c602784e509ea286c25844f5809e139450d824089df12cc54c44df8a6613ba24fc4df15f1068e2d183c10492068c24f84a31341068e2d183c10b821b3c33f81a309423ae2279c50109ea149c59f44cf899e2a3223bc59b04960632185c47506150b4e2a282d2833f14d4462404f83de013c2a8819f0a122c1a0cfc19f03df069c1de419f89e611dc02784e5033e07bc25844b58b863a3c16a84191df626f20f7c19f03de149c5a08a99052a27b415584fe833f2c745998a95164a12d421485c309b21f84081830b08ea0504589829513d61a340cf44f389ca13cc258824089e7170c22341a78a6a069a258c527096111de52f852714c1115e22b852d0a6a23b222bce1b1661013e283804f1afa014a057c5c309b1013e02787d909ca013c057852d12be0a3c4e189ee815f13cc2cd852d1642270c4f781d70b4a0f0c3f785c10d9e19fc038c1a309420e02027c4e5163a297c5998b310a4a01c402789c313d501c61e183770b86166c4e184d903ae27ac3f08b250b4a040c21486e70b8202bc367867f0d260e04693845708ee01c2283c507161514262938b088a0f14b4583450580fa0832280c52d09e913fe439868d11d513d65988525165d13ce2968a6289cb139457c84ef8a4e2bf2274c5271681139629984df8a522cba267c2a112a1132e0b0823304de3aa40ea44c58b86195a180cb0d06022cca25ac2a112b112ce150809a89632a6404d82a116810c7605a8afe836f06dc18e44af860a06aa256c0c71609045603e84710229121e2438781052627c2243c295055a1d22241c8a9054e20920c9c1931b2111f624785cc88e71264274446f854e026a22ac4670cad111e23486568877033c13644398b2a2cda218c4610d75106603e820e81930324545846e87e3105c75c43d78d8e09bc1288d4902161b1c2ca81f911dd0e9e1d386c70b2a0314137841907ae0fc220cc3a708da23ba201c40308322f9c27d8b3a883313bc2728b32880721dc45484e311590f5e021865a874f1b1c2ca80c504a20e9c1378167003e07e408583d7080636a43f44405836a396a201c6c70b1215441fbc45b0aa50f6e2c985890b1e165409f84d687af154428b43bd965e14ac47343b1821632ca1d4c847053226ca1d3c24f0d8d0e96152880e87430a94452439f903a0aac49c439b851e266a1c9c91117da325c5ff437b86f6356427f8b310a06229a1bdc37b168a387c459437b8a0213fc27a887686eb2ef423c8bd686d700d477f42659b6a02c413240318062082a1afc10312110d6e2de840b144616342ca894f17250d061d28472867b17142cb833787b60f6400f4331866228cc41e82ab13ad0cc619888a905222b82198c299052a2162161ca4515de0b0c54442f585ea1bba0bec9b902fa37f41bf8e228643105c2148890863f0a844af41f3854e266a085c16104dd02763fe8bd8811f11e423a8b1880ef233445f828d0e6100ae015808f03e602740858076836f0fd412d8b29083e1e020dac1b703690c7612d879f162e10d45cc431b8b12164c269431987263bb41c7425788360f2423a862c814b095c05242198a72086218bc49705fe2682189c10305a50b6616c86ce8617235c693419d88f20672181c2c305b5035600d801701a90b9627c850315290b8642c84f710990b6e08183c30d3238620cec103033902360ad8163003d008e046802285b319fc75f42d385863862168c52d12d90b3e65c8968853b22a4570829d13390b361db857085770a84554423b8a5a149411d42b79462149c51f42b595be149c5744207855a2b6a0dfc1bf1e0a) (ReplayFast.packedGroup 6 0x4de2938330817f05a409280be8193149c26940bf8b4a05a409680bf009a0a6409b85c10d9e19fc06482f8826f05a409b8857017a042c25242f98a4e179c46f40c9814e02f4147893d0db624fa05fce8115aa04b42d285c10d9e1b542f1869302d202fc06481f90a4e134c159c0d904d503261478169017e15d42f782f9086203244a082b306ba24fa2f7c12d0a4e2afc2698331154a0ad473f8ada8bcf134c08583308aeb149c54a4483862a12da0b4c1691ade05a4293848282d315d429381688bbf2f8c18a8b2e841308d4104820f1d0a24ea201c74d0a561ca206cc59501b10c76126831c83bf077c201402f846e00ba2eec3b71d3913ae0278b3483f30f3c0fc40898b7202221d9c5bd0765011e0238ee082e313ac0b841578b36055a278c24b09e100be0e2802e88e716b423942b7856e14b42928a2e8bab01042ff44e18216032c69882330ba9135656b8ab30db62b0a15ac4e10d1a089426a82b50a5a149461b45db8b3e1694478852d14690ad615a8295056d176601c8033037e072a26dc5b90b26136c52a450583da14122eac16104123c140b08065039517462c78d8089c3150c4838cf709c10ef624e83bc89b70c8c26d45bf818a2a2c6b545918a9e352413740d9849e153c06c8a548b17391c31a8e3e805700ac7254575852a0a6c3b5401994aa00622a2c3cf15fd078e14c8544830306040f1456f957e03cc558455b91fa2e5a2a2cca912590066702801915fd073e4838d3102c208cc0e745378a8a0a6c29b454590820abc3a7453785321c9228cc907044b166c0b082331a6236041128208863b0c7435b450982ca232a0f1c1e3028d141e05880f28a0710a420b897c89fb16542c4813f063513e675f80f3172902765c7809c89db16942d08a2c839f3c1c0e743db8b020f6a270c4a5052a12ca21dc01d0036005c0b5843a818f031c0b2815d09c1031e758826f018e2952270ca55095a09aa268c2a113a112ce25984cb918e149c46444b38a5614d451744a591c2156a23bceb104d6004e00984a484db093c136439b87360a3c14d871287e729541dec54f04d50e6e40b82a70e29069e458889f10921f140ca8898825b001c26e812d07520dec27b84fd1462069c2598a3109960e6a0d3c12d120d05a614a829b0ecd04b60d3812d0aa2001c0b484e109a505a600384d113ae0a8426a8928825b069c1de816902590ef62a881a7834e0ef40d383f308ee0a542ad43f3834e140c67b83f2834f13dc0d3412d89ee001c09644e1866213562cd81611a6201e41128eb082d3001c27b83a902d2154469884ec89a70a3c67544d1800e20f428189ea89670a5456f448393ae0ab43a54477800e231c2958a2e885f29cc26943f3914a14ac40743d985361c82190c0a1019d0b961738c8284ff3a1c0ce41b3864206ca0cec21f1ad501360268abd082e2aba003c00705ca067402784f708ee13ac5f183f304fd0f562e38446833b10bc1ec84eb000e0b940ce827f0a121374120868d11ce0f5424143d9800e0b9421784770a12067413f84dd0542265c346890507aa0f62241c53715f111de56d84eb152910be284819d000e137427084f70a662bec1eac557177d081e2598ae4833b067410383d5009e09fc00384eb17c60fce15089970d1a14ac48243d585ca081c0ce800715b613ac0274207833a13dc027419d833a13ac1ea82e504fe2a5415089590d1a0ef20cec3f307aa001c0ce8a7b05ca081c76084f287e70f54003819d14f62fa45e882e516fe33044cb86b7014e1ab43698b9a833b0f5400382e515b60ab43d7819d06fa13ca0cec3d5000e0b9456d8be917a20ab43d782c504fe2dfc66089970d1a3b4c48287f3033a1b2c5db8b9b1392118c1ecc53716ad0f5e150898087ab13dc270800705ca2a5c13f82a112b6092c6c0853511d10e9615785448743007400b816a873f269415387b886670e8429583a4813b02745d942e58a120b7411c827f800e077e0ef850703be0f5c4374007800e04746ff85090b76001c2a882e50496191c705827e85d73a1c2cb42e585ca13dc27c851910390b9617282af09061c82172c42f0e790b862cc85c5079a165a0d9c883083a221209ec0171061001e1cf824b000e1b1c17240079bfe0f541f984d5073e092c268859b0a12152c2dd847705ca162c00381851da611142b782e10b220aac0d9813d05d60f642ba8e6f1cce0ccc423886d0f8221ac162819c8b2316ec06d458b89ba27cc24e858a89a337fc1ea83f309aa0e7c26882e489ab170c2c844d18496166c2dd84dd09aa06140d9849b05e2134226ac24b0b3616ec26e84d509a60bc424e81b28b2311142b785c50aea35e22a7c0cb0a9d162e24d81b287e7047c17243ed88da0fcc1f683eb060a087a1f9c46d079e3a1c10f830707e515de24e85910936087c1f64575827a137c28184f7171e22722b7c56f0aea13e45898417160d15d6434841710cd0b966ff82e487ab37fc1cf85750106061426686b307aa15da2bac4dd013e0e7c6ff8575030a15de0d982e585ca0b822bac083073d04f609e85030ae90e7e6ff82e105560a841cf84f7104915d627b88aa85cb0aac156872109ee1c62170c2e505c115be28184f7085a221a2afc11d0509157626984d509360c922adc8df15b913fe2dd84fe8aab1e34562454f8176007a0f9c1f30f6515265c4899a8a8b))) (q (ReplayFast.packedGroup 6 0x16540d182c90c8e09b40f582d70b36158c2b385cd0936017420182250a260dfc234845f0956066c1b9806d02fa068441b404180820c3a13acf530325004e08e82850025073e21d83248027009c67b81cf023a004c139802f1d6e19dc23b824f049605ac1bf8017064a01aa0e7c11d002609cc01781f10592009c2cd86571d2a359c1dd82dd071215940f882c90b3611dc12584fd039d09ce2a880268027004c16e402f823a112a009c11d004e08e411b802f04fa112c0f8805d0806004c031422582ee0dbc1a041cf81420dfa0e3c367064a132413482f0835f3ac41278b7c8337066c6d541a787120c220cdce3b068e38f20c9c1a7107d021e043819b034236ca043cdab035e38ca02ec05d04f209d470b405d8dba38da013c05d004e0a1428d402780ba26ec013805d0326071c0b0808717b9071e78d84de832701740c981c71375064e02e84df1e3601760c981cf00b9064e013822518350176013811d0efa017428b83930a1e1eec3cd878f0e460f042d182990dce34bc3a640f98e4605f443f40cf8ffe2e2c54282db178d017602e84450a2e04b420b405d804e306a015c39706e1009e2cd811d004e0a14758826f0b1e16242c980330641009e07c811d03e2112c09682d704ba140c0138191056a3894287805d1ac20a1c0d1815d02c20c241878d430852006c0f5806b019e391c2b7838b1c2638a447f802b1c0d01760f8844b1bae39a401480a10ef601743ba87730efe168424c84e70bee0f04367857b0c0209cc15840a1865628f2013c50301f2047422581f1025a064c05082c90b4a013c6eb82c90b3639a41a380271ced02860c9811d089607c416480a10b4b111c18440a181f20474225812d03e2140c73481931bae0b2405083a9147a3894192801b002e033c709844701d214943c240a1815602820c9c0f9023a07c4096844b0a06064c02785a5034607c422581068b4b013c2cd810700860c2418782e700d60e24755419381f204740f8812d0896140c0c986470752068c083458b8036005c06745378bfe09ba0c9c0f90a0604740f8844b025a028405580430752041e6eb8e69068e064a050c0f9023a041c278801b061e0474278801b0a0603e40f8844b025a02842a683291cf628f403a41078a4a14da050c1f108960b2457980a080db36c46d58d9f1b7a01b4083408781ce04b416b825d010e0dac0948919088a38fc725819b1e36058472c8ea904ea1adc422858a8a33063c0e84503844a03e220bc1e1082d089628682b50a2d03e607c851904de04742ff844b03e200cc281850f06f6089448b456f9c4a38fc13c858a87ef16241fb831a8a330474142811d0a0607c422580f90a1e14641bd4193877e39da07cc0f90a2e064c48b40f98a2e15bc13783850b4a04a448c844501f2072c782822519c23c3468b45a58a2e08cc48b456f8a2e058448344df9eca09ba050c59b0141077622581f10591023e26f81dd011e2caa2aec26b0b1e173220bc4470fd10d76292835c80eb01d420b4523831e074a28dc26f006617fa21ac0ed1aca0d1c19a8e20850f0104021826e845f39f472485231ce9089e1438227065e08ba032c28500ca032c13742b387ce0c141594423884610d420d879e88471eac2118b9881b3036457f449b96a2061c75889f504dd0ef62c9849b0779028676784f10b760282281c5270f6910a639585350ef1105e59c8b4686bb149c45342f989c2145a0d1c5d504dd064e119810b1a6205842ec85fe82d328ac5a141379562105c55f4115876e2a7a064ca8114be29bc67d8a7a817f16842d18ac08117168c09b40718b6e060c2a5850b0ab9019e04580710192019c4ed80bd02d20aac41f84b306ba0ada033c071096601c40458a2702d2276c08a80c900ce281c214812d055620fc08582b51b02030451b824314aa16844f087bd010a1b3428d83c31439019e513812d00ce02fc2368a110b461a9423d84c51485045604580711ae902f6038808b032627ec045807102d228bc06480bd0a6a0454464419380e2022c6b940c98116307a040c0811ed1022e045811f02d102fe0338a0e811701c4259816900e202fc0c981a30a4e0cc4064810b011634c46c086cf014e03043e989bf0c3a043452a80851431068e0c9807102d20be425941938a4e2c9a064c071025a0cc406482b513c228b2064ca25140902fe03885270a5227da038c295094a0a5405f80c900e2140c0b485d115b901c614a80bf019215bc2d28169025a2b7456b85e314a6064c55984290346170456186cf00e2234c56640718cfe01c20c9c0c50325178e05f80c91a6232922b7c2950add174614c885d06ba15d62968ae88adf02fc6624503852a02fc0b480c901163292064cc1f017f0a542528169023e05a405f85030192019c2d28169025a32843cb85c10a4e1b3c198867f0216029c0608ebf00320214565406788da019a281c2951975134e5508381154502fe14a80be86bb174426941d783ae10b4210897083af255420b895282e3140c4b8841d12e504de24c8170817f149c064835d15622afc09b80bf03ad134e2cd810b02c208d474580c11b39075e20b85a5025a1704367864d0fb6166c1518acb19760f540eb8277034a29421aec0c9026e16fc0b441378b4a03241ae812d026e129474085c10d9e19fc08580a70a4e15ba1aec0c902d2129417cc0c50216) (q (ReplayFast.packedGroup 6 0x123c2ae808f0b36123c249805e807700ec0478d810b1e115201dc08f008600ec21c826a8077010c0478467001202ec05083eb00da019c01d83990152385c0768dbc815303c407b8d9a814316542a2406d860a0362021c08f08ce010c69082b311dd017e786806c804f0dfc0ea81cb0a1a3a34261802700be0f8421a80a880870f9c047843d120e023c2cd837f008623ba047c0090255021e03387310a561eea03ac7090f6901b600985cc80b70584104850b1b0900ee3dd85290f0d00be042801e805720bc097822108ea2ec2004c0090abe00bc004c11902420022009c5c90b8a003c71c802a8013002400985c50b061634774800e8013004c004824b01563b3c32381070b36195474f80a08013002416e402199f2300c52088dd019d00260108009046e08e408a8135001208dc11c80210026190c0838a1b070a144c07181930a5609d2010c187002616e4010826b0b2a047422784088043002411c8237022a061c0838edf0042099c08e84768043004c19185b90472166c75885950b2603e409f81770ace00843ae4009822a061c083805b00120c441df806d04de1adc135858901f20e4401d8a55010a051c28a818b036205a2036c0750a2a023c0c581b1007e18a4043806c811f01d428a83851d6203e41bf83bf010f3a7c02a4075827206ba004c115030e004c191800904de1adc135825101f2352428b837f077e02ca004c013022a016c0c3808f00ea00fc31483bf04ce00fc04783230b36145c082815f0c4a05d40be842b00120154043806c820b145c082816b036204ec03683ff00a901d60098323077e01d2047c59b02f200fc133815d011e12e426381d282f3075426181ca80b704540c38107077e016c13786b704d631b412880f907220bbc6a4851706fe02ce0bc805480b7041c0c38115077e016c18880b318da00fc3148390816702cc28a8311070a3ac407185950b1219c40b4c45b032d02ce18882331dbe05a40b286290319016e08a8187020e004c2cd85b906460efc0bd807518da00fc13380b300b501d61c28eb101f22954060851700e905ee08a80130b72061c2cd845704660dfc76f81a11d6205ec0ae8165038a05f402a41a18026041c08a80f90722234c7594115830e047408a8012832f0d740c9418d877e0e420c3ca17020d05f62cd844f07fe0bcc7024179823a113a0b4c50d1d620744127818e80eb01d41bf40e39d62038c1278186820f041c3f4414784de04e60ae850d0a4504d61d08326822b113c206410785ba08dc47740f9850e310a050c5bd050604d41ad817505e200241934075889e015603a805506aa0d241a78dc2804f02840138335068e394a050ce4f1b6e0cec726408f86ca139400f407580aa01d41a583431ba501d66e383511cc901b61d4887680cb0a14017405d83d2051a02ac06d00aa0d141a38dd680ab37441a68e768027046400940439d1619241db8367044d009e6dc832f1b75004e00983a700ca004c013846700860174758404380ea33dc02a80750026009c0508043061a01fc04740a180ea009c02a801308ce348478683a10bba02841718372814309a4717408f85c6045202ec58f0cad009e0138eb10b1e004c32a805511dd009e0138cf700e9009e00983a7089a01ac164865500aa0c340508013074e113403582c90caa015402e808f0196041453b83a109fe0eec1928259004d028600983a7089a01ac164865500aa0e84604851300aa0e8400983a7089a01ac164865507760174065810502d629dc27f80cb0b36195c1f28139098201a412c837e80eb0154483406b81f206da02ac013074e166c27080551d6215442c780750d8a3ac4127826f0196191c1c283f3020e1454047837f1ac20c141dc806a80eb004c02a8eb1049e154432383a709c2061c28b83f680ab1544009807500aa0e9c270859b0a22077c0be40758aa201540b3815f00260e9c270851102f2023c0ef8d6100ea01ac05083b880eb013c0db854d1cf601d40b4408f874e077c04740a1860a0fca047c6c1011e03e4050408f809e06dc0478e7880ab004c02a85510b360e9c27082f906f605f60f086c480ab0154009815f02ce0fcc1748e8702f21b040d5837080ab015416e41798026041e1d3844c80ab057c00983a709c2166c11b820103420dec0f086c500aa041c767826b030e16242c982e507b5041e2cd83e880ab004c1d3844d06f6078463686c1034e0ee40e3818700ba01540be86771afa05e408380f984b6108a02ac3b9089a1b041bd819700aa01aa02eca8b07dd01560f0859b04ce01540c685b30f2a08bc02e80f8838f004c1d3859b1d9e092c09e854e834f11b41ca41a1846e004c1d382f88337063c28681d0832f0ea43c0417993c62c0452c89b516022bdc23f8af480bb376c0d08e4080ab071c195402780d60dfa009c013004e00be754826e804f0474009826d0c8e009c017823903aa142c5be402f80260e1416e8027023a004c323826d1a6a061c009802f0c8e0474013826d03d607c4225837f00aa01740358fa700d60d9c03681790722297403f406d9cd2398c1a98dc480bb0b242cd85650b9a069c51e832b0636073a02ac19709f604b453f8bed12161ed40ec80551b6100be0098385023a004c01781f104e609b40f58647004e09bc786805d1a2e061c0438813100e0a6c388405d84de17fc00b8f0d1d62) (ReplayFast.packedGroup 6 0x366639809a819f323c5bd40bf8b4616841eb80be8197013415581b2810f1fd442980870f45031e12a81da81833a4433040bd938227841cf406f80de1c92057c1e3015d02e64b2838112cd02be420828f105501464ab843319dd008e028802281572a3c15081d68123107c6474087990e0fc203fc0b90496166c0af84ad01de0bd455a40638e420aac3b3405d866e055a00cc0190496021a02dc4810122082a02ac43f0d5100665ad80090031010e02180ab1079010e14c8042808301042978b528033006405780bd004f334466c40198c8600640a080270065010e1ec883c8033002400c4039914a14cc43f40198086170c03380c10032282450989c714521f5402d80391436018a01cc06700b9006602185c3018200e40338055143601fc293801880ab019c0078055126e2a1201cc067001e22bc4308039143614a444040c180ce0304007844705460afc0658067115e22b4421884b0f8e218444d84990492040c16940438012131423085c31c5e1954013800f0086031c065ccd100fd031e42580c711510176519853313fd015619880c10492015429982911555015645688951116015402e888080b7016c50940c98a5a291200cc019014e09ac2c4845a818f0304421889b115a22543e38497090d010e56c8043114103060608a130b5a28ea060c5af0b622e92055c2af0e95006600c80aa8133149c457407f80ce29041488aea80f301e421b841d0e3901e644884250e3d018e1858a2080b7104c51440558366228444a84131115010e1488a288073226c450889508ea226c44587c710860c0c42540198cfa29fc34880c0802b019c666400f802a003c00a8141007200ca007c543001d005600c824d1b02010c00c859b0b8e1954685824d0d6e01e400a801d063900ce62d8c1a803300e400c800f0d1a333a00cc043015e00640318039199d006602180390012016c3468d810216090c05380550066142400c808500fe14b45fd8b8d148a2f2c04c84970b5e18e203fcae114fe1fe45de807f0c420432019c05b00aa3604127810b02c21a3401940c18ff22ef45d08dcd17ad02ee2938b8a8133200c54482c3148a06945e5407f94fe28cc1898bbc80b700e448b4043807202ec04c805b0b8601fc0b08d810216093c0f6804280b700e402d80bb849a360465940b38a662dba050c02106010266050800e8103103c5fa40559b0205843bb805480b7016c04c80c100fe05846c0824f010102ae5d08b850db62f5a054cba5170e104c5ed405b80b6028634688ee810f16dc140405b801200e4043805a80ab092c02a409980720ec203fc0391965005600a807880d3138c5ed405d892e0f044d84039801200e43468066806714dc019819a80832f542998b5480730ad4013824b00720e140ae8078807300e435680268073241c477802700d2187c236805d076e056424a80390196010403f85dc8073009c48383b701321a7c2ab8038813311b4262405d91de009c0348099089a092c76780a102fe0a0c2c2815d00b9028606584b10a9d0266013837d00d3241c47780270142246423481ad024a026403440a1920e23bc054844b19e60282054c90711de009c7698099014211a4034c07f00d102860138007001211140f784a511e6028436786d50d9a19fc2f286e1015202ac0fb80b30a560324480890d020223da059cbef173a2f4c0808a7c815707bc05480270496166c2e185b703d234dc055852b11ee241404583150a3a3912055c59b0b86092c2db8d37000e2e7407985df014e39c434f81bb050502a62938535191223e2050c5c113c2168c5d185271735027e18a8214811f33445f6408799a232fa03cc1e7058101b624e818080830f9c0204069876e3a7411e83188083162c020405b94662b8414987b480ab093c28680650a31003e22b800f018e016c02a80639b02003403c40558012003c05e805480bf149c5fb405b801e1fa400e890702c2141202ac91300a9010e10681130cad004e6fd8b7918b1003e22b800f002636042c7844700b500ee296853316d5004e0078d81049e004c0f680788027003c6c0858f00b6002432b80130a120064127806302c21ddc08580a706fe00ec033804300be0e347b4405f8aa6017c28680530809017e2c9859502c20c8c04f84db05ee0e1c0df4043888a24640158e56807709dc1cc803b008613dc17f83e30bd21b5c2ed85c080b7004c00781611b02093c28480808043016c02f8b84801f241c01080090b3623bc74583b70b8a003c033866f07323cdc108405580ce263a021c399085a00ee08d8a4b058a0b1c4db402180aa05940ae80090076004c013839900860084031c0851c09017e17d82ff16b9016e17e82ff16950156758824f002609bc06080b5001200ec0138399008600bc0104043804e32ca01dc013018a1ddc135815d04a2009c2c881f9196500e627a8568804f0024033401380ca115c004808f0b3600ec02180131b020584085805b0b2a163c2ff81a30b1600e41bf802700aa38040f840559ca236f419a8e55080e0c92013c05f1d2a3a72009c0090026010c0318086802700ec2c580410076162c047859b0026124410e85cc80270dfc01d858b008601540348bcd00123c34009859b0a1a08fc25c84c1004e05941904043811e166c0218d810b1e11f202fc2770a5a14cc4fe8b6d059629a2021c08f0b36)))) (q (q (ReplayFast.packedGroup 6 0x266401c806f0a6a149c397406f823a0132032c6ab0cfe0f7c1f18573143d017612a813a809b013401c85270a6a238400782ab1021016e29c81c0809b00e4470803f8542266201cc039009a191c0078079000e00fc02d8447102a078202dc04d0012017401fc04d0012001c03c804d1d9e191c0af806f007e00e40538019001e0a8c09c403f807201342cd8079000e16fc03281e11d16013401c85bf001200fa01cc04d0012013401c864702be003c2cd8079000e021c041847109b227a40f081ed00b5021e01c812a810700e402ec04d007f003c0924039809a002402686471d9e03140af80a70032003c03c800700de020c026800f1d9e031400380790c8e057c03780cb016a00fc0538019007203cc2e2805c8107286c067406f816a00fc125859b0206020c0ba8cdf06d6078201cc007009a003c00c86471d9e0314037859f014e040c06585270be200e2037c52716d101360268551010e19d40374087823a0132028c10108da16ec028407182fe056c0e6404d81e201340c540518aee320c0c283ec809b013403c818302d208d40e68163076601340b4823500f2001c2dd8183174e07340b18071023e01440bd86cd0dc2149c06c809b054231a45768219085d0136026808708822a4a043c09f0156214c0268079000e33941958421062a39c422187f505fe270c043409f80f2027c11a856b1386155a04fc0bf009a01e4003809f10a6339421085c10d9e19fc07c80ab062a02e43fa82ff07e102e62218101039102ae07682a10556209a04fc0f9000e027c05589c302f61b3c33f8135017214b46448554817314b44bc409f813e058c022409f80f201344e1844302020ca413f817f0a9a04d404f84210a4e1f5c103409f8a4e0362026c09f009a02e4051c0a30d3902e6026809f1d8617ac00386430171028e2c785811d1d027e0c5804d0b7a036c03c8161046a027c78381cc813f013434d809f0292149c04d82a114a61f745598a99048e0bfc132409f809a1a6c2f5408988da051203fc5b7030d013603f804d017e001c0bb817b02e21b3c29384a70942026c150815d156501fe03f8527000e01440bd86d50bca09f406c809b02e60a84572809f153101fe32580e2808b01840224079831a00240ab818d00f2144c323815f02ce3b3c0ba824b0fee130c3594079831a166c03f807900ca022430f81dd0c1d02260be807f031a191c7678089089607c4051408982fa01fc0c685bb02b201e4323815f02ce092c0ab83f3050612fc09283051eb208142ee407f80f2064c03f86470112040a0c9c07f001201e403f82a31d9e0314053801902ae001c09ccb1501e704e42cf85270be203ca09cc1930be2168c2938baa81e703cc55982ab111101fe03c812902ae062a03cc18d001201e42de819b031a092c7588ecf02ae04e40be842b089e01fa0cece89050504e630f812a80f30634004819b02ae063403c844914ca092c7588ecf02fa16ec03fc0a300ca0b2403f81258a6604e203cc18d001206341258eb11d9e00fc0af83f30c3e066c2cd815700f205f409e844d00ca0b2203cc079055e0aac092876483370634125869d031a3b3c05a80c504963ac40af803f014e00642cd8157000e05f42dd8a7300120cf4067c0cf0b3e168c56482ab112d065e25f87f6819f032c2e085270d9e1b5c33f8607032603cc0678b7281e73afc079888f05562aea0c9c4f915720aac446403989aa0aac01c418d82ae05642a8818b8a4e06f20bec1570a2505660ab851680df14b403782af054e20aa051c24b0b3616ec27887f7014612ec1b582c90b2d055e0ab85bd01b609f40c5823503763c1a09ac52d063d02e60ac85c10d9e19fc29980d7099e05f409a82a1017105662cf85a102b105f60be82ff1899062e6ff850c830f036c25a417d85fe0bf4550400d801a0a0a0abc1571bfe05f20c0c183093e113408085bb03062e9c046417d8aa214320abc00f02ae03c629380f082f72ebc4c441579bfe055a0b8c5c10a4e1b3c04d80d90cfe0a8475c8ab282af003c0ab800702e2149c2774177800e013c0b8c0bf01561704367867f0a4e026c06c82a119122aca0abc00f02ae142c0b0416b888604040c18cad0b0e09540ce4169801e05860b082a105d90586293857482af14340b0815702cb110c679415782ca055a052c17f079a0214017821f0149059600780bf000e01442e086d50bca0a8413e81730a4e059454c404580f6030c183804482cb036457284970905058600780e38a4e14cc071415d8cfe190435584a90d2e09841ee8600809b0134150817081f314b429982bb01f105662998b628237019c0ac800902350566004815d02b2003c08d85510965046e147811a82bb149c653809a82b30adc1478157801e046a0a9c28f05d9051e2968535117904d6546813515420bfc269413f9ac6221a09dc17f18bd04e609c875f109d04e615682ab0e3504d6550842d151904be16c89c0824b10743b1411b8a4e026a08ac115051e134208ac93f052a248a089c433188d04361d786d70c0e1232085c2390a16054a083c8f51a250416628839b055e314a036c15b00d9040e007881a818f12740634101879e12ba066c461019a1af207cc53305a102463c18091169903de480872d012223da078c09b05422ee404d40ef88e6026a076c85b054a251a028ce8105420142071caa70135) (q (ReplayFast.packedGroup 6 0x137429c8cfe80230034000800517ae2e842a885cf0b5211ec01d80110482106c364403b80022e845f38b3300022f5c23d841b00022f5c24586a10dc21a545f6403980722e12018c4f317cd0036000800d04760a7a017c53f174100ae5688bd6801b0474000822b024200340008119045500360068001045500364e1802b0002003467e8001000e07cc2ad89c10dae181c020852f012100ae01580d100021c346ff802e805700140c089c3000200ac00381f304b614042a080bd001a1b542f2803e805700140c08031138600ac01d4005800a047c667800104f60484002403f8b3e00fc15380ef132d00fe3d88cfb0f5d00460008010800b00fc002800112b20a841538a95023a1de201fc00500022cca008cb59010100160028ccf00022b440028ccf00022644153811d0f5100164e18ccf0022333c002803e806b14f44e086d70c0e015415080b1003f04bc5654005800a007c11c80530a16060c085804d006a0eca029c8ef00020014029811d0019014e667843300a601761e98085064e1aca029c00713821b5c3038001023a014c15380558d7e262a029c6bf0f49007e667801f0002266c153811d0f65014615e82ab054a2512002cccf000a00460008333133100160288ccf000a00fc0c1850b047200446af400580a2333c2198007000207dc2e086d700a6001429d8039043614fa002c445086608e408c8001000e170436b8607023a0014006c00d133d0016068870d01ee38440fe81f503fe38347078bf90009014e1718052807f00fc2524053999e001c21981f700020154029853a80ab33dc0284053813a1a92028cccf003e000402888a7054a266a028cdff003e333c0038433148e170436a85e500022fcc5f28b9f19f62faa01cc9d31561007e2ac8906801b1edc1538bf4800301740288ed30002092c2cd8039001a191c00f802700a631b416681971eb1003602e8001001a00e4032802708d2039402a40539d160edc2e28a9e80030174356800080a30144034400180ba3b3c0538019007201b401c805d00de3b3c323815f00a6000400c80a700d5000630f800080a7017476780a7003200e4029806d818a01ae2938c03171601b45d4405380a2014c03540718a4e2f1a035c05d1d9e029c01c800d00ba006403585271a662ea4601806d8da62f7a029c00d00ba01bc323815f0496014c2c180510072026429986550f0e0aa4555406b914222d444586d311290006323824b0fee0dac2dd80190b360ef4170854f0056000409e4069801a00e429387bb115e0aa457540658c8e0176028800d03150146028801e80b71ffc0588b8a80ab092c0ce405383120a0a028c55100dd00be215844f005d00360068cf7003d00ee029850d089a01ac73c4031889a0332017c0530a1a384a006c00d001e00e42938c2f0135003608f800c802308e400785bb0aa2060c085850b009a2e9c017400d8062190c01c84e90072149c5ef8527001e026c0288039003e00c401d806f001a0bfc24b84e30a4e109c02a85a70a6608d46ff80110146016c6da87fe80b71a0c2f084a9046a05241318419041e0f8c03986870c12043c3ff401187ea039c01c827106121c0437f801109521abc2f483811b6a2d3c3f38465139100460a482630022083c0888e0880ab08d400780b3135e028c4028db501621a0c34385e10c1212a4665810e80a300ec17f8039006237fc0078bdb13462ff4213853316c2028c3fd8db50cfe1a8c35f88d31781013628580ea808b08d40c1850b0766058c0e64031801a003c01c8919006200ec17f804f12c22ca458b8b490b52128c25384a100a100ee0068039017500c60068919007202ec6ff8031009e16dc01c803b008a149c5d44045862a16b475c86830bca016c22e403b8072017a018c039001a02ec48c8dff001e011424b8031132a2ca40348b9917c201941e08b1f062a19b434586b106b20d5c20081c1096e02542a38108806300e400680bb123200c458b8b491d7219fc02640318072003405d89191bfe011400785271752138c24b83c1163e3ae401d86830bd200c44d7404592322f6c5d28eb90cfe1a8c022405182ba01363518c8e808b2e940548c8f17f900ee21385a7062a11ec34440318bc212a412f8520802305540a5825f13420f141e3801101c10036006803102ca01e2018c00d007200ec4e1844302020fb402e816b0a9a06d4029850d065239cc73d85271c4e0fec5d4402f80c205bc539801d1769003608e80790c9600340188079011211b405b80c3022e16640078039005e27a4043402f805e05fc13e4031801a01bc0c180830062007c11a850b01fa0142018c06f001a030c05b8a73008a060c08b803b046a142c03881ed0062074a022c5bb0b32171c129806d05d50036006864b00f1007e01c8032801b01bc03c846d03f200342188a5b19620f4403d804d003d003603c846d0b3227a401c800d00f201bc0228055022e003c04680878a4e026c6348c0316821ffc5d48bc7010e2a12046c307014a09f2043c41b079204ca022c2350b76060c2858ba7039a02340fc8d0e801b01bc01c803b03f200342a680530a1a06d46c38654801b11b42cc85bb03062e9c04689e9008a007c00680c6807700e401d408380ba050c191821e80ab0f2c21f80c100a901e601c802680df00e4489406980d22ca2026c17f0b0d00e602680090072) (ReplayFast.packedGroup 6 0x30c404a837900ba084c01a8c1880bb0e7402e806300f6037c1b1853508f22d7a025c5990b360d1c6b68d5d074600d4676804b01ce03a40698c76813300c403480890ada15c452b8a71002e006c00e800b07ea142c69d8c291a2235041ce8099009600d467340998b32166c07380e901a631d2044c0590b36022402888a88113022404c40978b9615e42cc857f082212542048918812b00c439c80971841024626683390eb101a62cd8069011b00c416e408b89261112019c03319a902262cd8050806301b408e803080db166c032c02f00ca01d2018c00100da0b542cd807f006214d4041c59b0dbd01b62cd80530b3608ea034c07f0a5a014a018c59b0061015623c83c30bad013e0cf801f00d900660278019008e14b45ff8cf700d1013e0008019013631f4023c001008d001e00382030b6e009c023c04700cd001e00c8007008e00c600f803e800f001c01385791b9d001e2da80830b66013402a85b70b3a00c4003822280630afc5ba80890061001e2d9804d0116013c2db80068117125c24c8bec809f020c12285b5057e16cc0268d3d0bd2013c12b8b7719122ef2044ca131742091418b40838032305a037c059115101562da8918808f011c00c867500a1011e023801902520192023c0190002046c02a80510472011a02ac0010236013c00c81130002046c00c8c4700aa0004041811b003215c4023c04700de0a3c04440838002020c08d84ed025a170436b86070d09022629884ca8107015400080890106152c6d440898282241a041c01902a60ada02acd7d0a1a33dc2894047828e22e429880548087010c023404b8086012a03dc043076901e6021836080c7010c301405d808608b202cc0590012017202fcbf50ff22f5c0ca8a7e80bb017c14c829115c2149c575405980be017414c829100b2253202fc19100c6017c004805080bf0644022801f00c5017612e819100f601660c8805100ba154402c819100a20004145805e80bb0644028805d00f20a2c056407983220144041406b80020a94147883a80bb01e4035805c810f01fc17f8bc480870004044808700860a8415586f3001e1baa044c043052a021e04380090002010c08d86fb051e1bda043c0430002021c37c86f50532003c37640878086000414786f880871c0c2938704805f010c146829b005d010e073804280ff00fc03f899c801b08cc006408585aa15c2041c52d01030004519405d80ba000442f8841052a22ca03fc00118fd01ee0008a4e80f301544d640778002070a039c0010f4d01be000822880bb002402e88b280db01bc036895880df00044f5800f001221bc1488a9480db00044f5828f166501ae000828b148901a600088af01360a2c520401580022902006c00d001201a400a40638002001a017c0e7001a018c017406981ce0034017c009005d018e073800d0cea003c4ce800101ce018a021c00100d2046c021806480d30034000805e80cb000408d85d2805f000408282970002041401740638a6a01da02fca330a6a23342a880c8802b0004082874303ca1d42006c0150019017600080ae80ab007c4cd4053800206e2021c00f0085008e0fd802280a3000408d8106809b017c5f3404580020cc2021c001008500560078014808300042e9403f80022c9a01dc001022a261c6948a1280730cb43ac40358002063a019c14f006605340a888be806722a40a6890a806300c44aa800113ce0a3c58b40318002003c434800915220a444f3402f9086309c416402b800220ca00ac0010029007e000811a801b000422940079482149c5194005897a0caa000c0050d5a00140008ed3001a00aa000c005001e00040068019005e3b3c053803500620a8c01c8007055600cc571801f156100e615180190ff22e845de803907aa023a01ccbf501020d7c53f40319152001c0184035800200e401d8007006900ee5fa8ba1170a1b4c5eb40399126227445586d3110d00d61558ae3157e358c5584033855604da018c893115604fc454402f800a092c00686c70057003c000802b11521ed41548ae080570e94031400d8012001600280010062014414e40058056003400280010aa200ba006c0350066001c015800d000a000401c8ad104820114051843309e60b3c08689e08073046401ac03100660004002802b001a01142798ad1000e090421989e10dae181c01a8863059d00d6000802b006200cc0038005001a08ac0228ad1048210cc2de8643011214ec01c803508c61142019c033001a028c013403380021fe40188027000200ac002800d045601145eb899d0112190c01c801308b202c4008805d1779004600886be806300142a8802a805f047c115402b80660004015823b0a9100ae08e8033000207cc000852508de1ec2008cec51d7d003600880010076003408f827a801b00440038001007600bc015800d059e00c40008011005e168c003841d0b821b5c303886309d500c62d1841d0b821b5c303847b09120902006c0110002003401d802f0b46001c015841d0b821b3c33f8005007e11642db814100fe00c429e82410c9600e4283809b1a56022a01fc5a3083a170436b8607191d0046000803b0456047c008403b801a15440024011804e00040068ba1000a2f5c2a8801108b205045f385ad133a08d403f82410ff22fb418a84990c9600e41b680b1075a1b6c2b8856d0d06))) (q (ReplayFast.packedGroup 5 0x2ef2002c00b001e0012005c0090002003c02c8854800b016444d40038016166c2cc806d02522f14001802b00c2013c2bc857f000a18a4750840b007610546a88c9f07fa35da002c00b0b3616640368129178a000c0158061009e001402780031d423aa400b400b80da000c07f80310b32166c00582dd00e5002e2cd800b003e023403f400b8062346c036800300360184000801d011a0084005808303fa3352010c00300da006c030804f0b32166c002807f1a7e14b4184830f007a014c03e838b1aa203540428c7906d2009418a804c803b00c4036800300360184027857d0af216642cd8c61003a083c74c836b1af60234002807f1a7e138c31484d7009900760188d1b0006166c0058cd503f622fc1318ea918f1002e02785990b360664187800b1a7d006e02c8003006216642cd8ef702da014410789df0065005e69f8c75082a03d2001c04f0006002e036811d000b16642cd8086800701a4002800b0af215fc00b840914ae006c1fa8031003a3444049802f00b20004648813119ce02446a38217075601e40018042803b005c52b806d006216642cd8e9105ce0e0c0bc811d0055006e02780310b32347402c802f03520ddc00d8d41007a0b9c1c18c630046335a00dc59b005e01640188d1d012615642cc8029069a015c6bf85f90ac217b46c1821704620b5c0434017801600140348017003635dc00e8d530b32013c2228335076e0c246a0401d80da00042cc8fa7009e11146a083b70252019c010401b802e002c01a8d531f4e00746a040178016005c00d802d192a00d619f804e805b3e9c648801d8696013a00dc017000a006c64f4017801600140348031002e0fe41fe80010036346c6a8813119e200e44e2856a802f166c046803a801715e42cc859b0afe30f46068017187210241fc800b003a246200bc005002e006e2cc808a802f001452b8017088201b200bc04f07ea30342cc859b089e039c07d83bb18160ddc06e86130bfa005c614811d010d005e0188c210b3200f41738383180e00b460a400b8b3207c2002c017181a00c403485710ada005c0028c9b14ae013c00583471921001600b8069006215b42b88005181a013c64d833b1929005e01880690ae215b400b8005012e16642cd806d003630f461c80351859006e03680310ae215b4002804f0b32166c00d833b1ad235b401ac44507fa0076094803a803701b42cc8d51023e111200bc069006215c4044850b0322295c1888099002e01a42ac80311a32308401b8d14802f16642e5803100d202242b8850b14ae0c442b6800b071e0264050804714e20b7c00b801b003a0fd40278191009215640258c35187a) (q (ReplayFast.packedGroup 4 0x2d9c0278d2d12062e2a00aca4d002300242e3800b000a004c601801d002e2f7c00a801b1716315400840158012005404d801b00b50076004802680370024011400b80121714001800b08c632fa00cc009199d0056004800f00b222ba009c0090032000a006c7ff032a0052004c0010011001e091800d05b9000e001801f15c2006c09480248007006c12e8065000600140038013003e2b840008a330246017a001c01d17422f5c00d801314fe001c5fa80030ff20b8c5c286810596020200ec00700260004519801d00be001435c808e803b004c53f800717ea28cc16585ab17ae006c12380031d8600145c2805518ba1b9432682b90a3e2fb200dc02b1339004e00e802d0056007c5708129133a006c3fc8005000e2fd45eb8023170a02c400980108037001c00d8a4d0051007635c8026800f007401085c319fa1954003845a805b00bc03a402997ea2f5c01485c716ba19ec002864f170a34b4027402b801e01ba014c48508f60dd406b8ba0804b097403240239956009a010ccf700dd007e16b801d808a003c03f400380061b0a00dc00308d5005e0018e8a8017000c2e64009803e002401f800f0089002608d8009023a0102002c00b0002001400b811b1431005e00b800f0002046c6a7401780b201ac0048822800b001403b400b80e2) (ReplayFast.packedGroup 2 0x2149c00140018002002c002800d00b20a24003800f0135000e0048002801b0024575400b80122902003c009115d00160048011150a002c0028013180604845ef800d000e0062008c009001600140098c030022049c5ef88dd002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23131 : (runProg 6 (evenMask 217) (s23131,get4 s23131 0) p23131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h79 h80 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s23131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5053 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z5463,Z1103,Z1103⟩,⟨Z2213,(R Z5870 u117 117),Z2213,Z2213⟩,⟨Z3378,Z6955,Z3378,Z3378⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5146 u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R Z5576 u114 114),(R (R (R Z1390 u75 75) u92 92) u95 95),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨Z2415,(R Z6178 u75 75),Z2415,Z2415⟩,Z3710⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5292 u114 114),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1729,(R Z5662 u100 100),Z1729,Z1729⟩,⟨Z2685,Z6468,Z2685,Z2685⟩,(R Z4547 u124 124)⟩,⟨⟨Z947,Z5385,Z947,Z947⟩,⟨Z1951,(R (R Z5775 u114 114) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z6704 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨Z35,Z5079,Z35,Z35⟩,⟨(R u7 Z1148 7),(R Z5486 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z5986,Z2250,Z2250⟩,⟨Z3451,(R Z7273 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z421 65),(R Z5176 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1407 28),Z5598,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u54 Z2566 54),(R (R Z6224 u75 75) u111 111),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3758⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5317,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1791,(R Z5684 u100 100),Z1791,Z1791⟩,⟨(R u54 Z2729 54),Z6528,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4762 u114 114)⟩,⟨⟨(R u28 Z978 28),(R Z5408 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5099,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1233 u72 72) u87 87),(R (R Z5504 u117 117) u124 124),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2275,Z6022,Z2275,Z2275⟩,⟨Z3564,(R Z7630 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z480,Z5208,Z480,Z480⟩,⟨(R (R Z1498 u77 77) u94 94),Z5620,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2647,(R Z6292 u77 77),Z2647,Z2647⟩,Z3833⟩,⟨⟨(R u65 Z853 65),Z5344,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1828,Z1828⟩,⟨Z2833,(R Z6618 u111 111),Z2833,Z2833⟩,Z4796⟩,⟨⟨Z1006,Z5426,Z1006,Z1006⟩,⟨(R u57 Z2086 57),(R Z5830 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6857,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4909 u100 100)⟩⟩,⟨⟨⟨Z181,(R Z5125 u124 124),Z181,Z181⟩,⟨(R u28 Z1291 28),(R (R Z5528 u100 100) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2380 126),Z6086,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3635,Z7801,Z3635,Z3635⟩⟩,⟨⟨Z517,(R Z5243 u117 117),Z517,Z517⟩,⟨(R u1 Z1663 1),(R (R Z5641 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6408,Z2668,Z2668⟩,Z3880⟩,⟨⟨Z901,(R (R Z5361 u100 100) u124 124),Z901,Z901⟩,⟨Z1888,(R Z5745 u124 124),Z1888,Z1888⟩,⟨Z2910,Z6660,Z2910,Z2910⟩,Z4828⟩,⟨⟨Z1049,Z5442,Z1049,Z1049⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5852 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩,(R (R Z4996 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5064,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5471 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2238 u75 75) u111 111),Z5956,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3386,(R Z7045 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),(R Z5153 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1395 28),(R Z5584 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6188 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3716⟩,⟨⟨Z652,(R Z5300 u114 114),Z652,Z652⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5668 u100 100) u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2691,(R Z6484 u111 111),Z2691,Z2691⟩,Z4741⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5389,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1961,(R Z5783 u117 117),Z1961,Z1961⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5084 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,(R Z5492 u124 124),Z1203,Z1203⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨Z3498,(R Z7393 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z452,(R (R Z5181 u114 114) u124 124),Z452,Z452⟩,⟨(R u28 Z1411 28),Z5605,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2584 u58 58),(R Z6240 u77 77),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3763⟩,⟨⟨(R u80 Z803 80),(R Z5321 u114 114),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5691 u100 100) u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6576 u95 95),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4769⟩,⟨⟨Z982,(R (R Z5413 u117 117) u124 124),Z982,Z982⟩,⟨(R u7 Z1996 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6807,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5111 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5508 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2291 u124 124),Z6030,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3586,(R Z7685 u111 111),Z3586,Z3586⟩⟩,⟨⟨Z485,(R Z5218 u117 117),Z485,Z485⟩,⟨Z1564,Z5624,Z1564,Z1564⟩,⟨Z2656,(R Z6366 u95 95),Z2656,Z2656⟩,Z3841⟩,⟨⟨Z864,(R Z5348 u117 117),Z864,Z864⟩,⟨Z1832,(R (R Z5707 u100 100) u124 124),Z1832,Z1832⟩,⟨Z2850,Z6628,Z2850,Z2850⟩,(R Z4801 u100 100)⟩,⟨⟨Z1015,Z5430,Z1015,Z1015⟩,⟨(R u57 Z2095 57),(R Z5834 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),Z6864,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4943⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z5129 u100 100),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5539,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3649,Z7813,Z3649,Z3649⟩⟩,⟨⟨Z548,(R Z5253 u100 100),Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5647 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z6424,Z2672,Z2672⟩,Z3885⟩,⟨⟨(R Z912 u114 114),(R Z5367 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1897,(R Z5749 u117 117),Z1897,Z1897⟩,⟨(R (R Z2925 u118 118) u128 128),Z6674,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4833⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5447 u100 100),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2180,(R Z5856 u114 114),Z2180,Z2180⟩,⟨Z3323,(R Z6892 u95 95),Z3323,Z3323⟩,(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5069 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R Z5477 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z5966 u77 77),Z2242,Z2242⟩,⟨Z3422,Z7124,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z338 7),Z5158,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1399 28),(R Z5589 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u80 Z2495 80),(R Z6202 u75 75),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3733⟩,⟨⟨(R u80 Z689 80),(R Z5307 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5673 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6502,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4751⟩,⟨⟨Z970,(R Z5397 u114 114),Z970,Z970⟩,⟨(R Z1973 u118 118),(R Z5792 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2961 121),Z6723,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4865⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5088,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1207,(R Z5496 u114 114),Z1207,Z1207⟩,⟨Z2258,Z6006,Z2258,Z2258⟩,⟨Z3505,Z7562,Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z5189 u117 117),Z459,Z459⟩,⟨(R u28 Z1415 28),(R Z5611 u114 114),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2623,(R (R Z6260 u77 77) u95 95),Z2623,Z2623⟩,Z3786⟩,⟨⟨(R u1 Z817 1),Z5326,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R (R Z5695 u100 100) u114 114),Z1820,Z1820⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z6592 u95 95) u111 111),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4782 u124 124)⟩,⟨⟨(R u28 Z988 28),Z5418,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2047,(R Z5816 u124 124),Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z6825,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4890 u114 114) u117 117)⟩⟩,⟨⟨⟨Z159,Z5117,Z159,Z159⟩,⟨(R u121 Z1271 121),(R Z5515 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3606,(R Z7772 u95 95),Z3606,Z3606⟩⟩,⟨⟨Z489,Z5222,Z489,Z489⟩,⟨(R Z1577 u15 15),(R Z5630 u124 124),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2660,Z6380,Z2660,Z2660⟩,Z3860⟩,⟨⟨Z879,(R Z5352 u100 100),Z879,Z879⟩,⟨Z1836,Z5731,Z1836,Z1836⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6638,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4811 u124 124)⟩,⟨⟨(R Z1020 u92 92),Z5434,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2119 121),(R Z5838 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6874,Z3231,Z3231⟩,Z4957⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5133 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5558,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6124,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,Z7828,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z556 28),(R Z5264 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1700 65),Z5651,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6434,Z2677,Z2677⟩,Z4201⟩,⟨⟨(R Z916 u114 114),Z5373,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5754,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6682,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4837⟩,⟨⟨Z1077,(R (R Z5452 u100 100) u124 124),Z1077,Z1077⟩,⟨Z2187,(R (R Z5860 u114 114) u124 124),Z2187,Z2187⟩,⟨Z3337,Z6896,Z3337,Z3337⟩,(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z5482 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,Z5978,Z2246,Z2246⟩,⟨Z3428,(R (R (R Z7262 u75 75) u95 95) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z5168 u117 117),Z387,Z387⟩,⟨(R u28 Z1403 28),(R (R Z5594 u100 100) u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2518 57),(R Z6212 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z5313,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1787,(R Z5679 u100 100),Z1787,Z1787⟩,⟨(R u54 Z2720 54),Z6514,(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4756 u100 100)⟩,⟨⟨Z974,(R (R Z5404 u114 114) u117 117),Z974,Z974⟩,⟨(R u7 Z1981 7),(R Z5800 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6744,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5092,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1226,Z5500,Z1226,Z1226⟩,⟨Z2262,Z6014,Z2262,Z2262⟩,⟨Z3524,(R (R Z7602 u95 95) u111 111),Z3524,Z3524⟩⟩,⟨⟨Z472,(R Z5202 u114 114),Z472,Z472⟩,⟨(R (R Z1469 u30 30) u61 61),Z5616,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2642,(R Z6276 u77 77),Z2642,Z2642⟩,Z3800⟩,⟨⟨(R u65 Z845 65),(R Z5340 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z5699 u100 100),Z1824,Z1824⟩,⟨Z2825,Z6608,Z2825,Z2825⟩,Z4789⟩,⟨⟨Z999,Z5422,Z999,Z999⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5824 u114 114) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3058 121),(R Z6849 u95 95),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4897⟩⟩,⟨⟨⟨Z163,(R Z5121 u114 114),Z163,Z163⟩,⟨(R u121 Z1279 121),(R Z5521 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u111 111),(R Z6068 u95 95),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3613,(R Z7792 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z503,Z5234,Z503,Z503⟩,⟨(R u28 Z1611 28),(R Z5636 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2664,(R Z6392 u111 111),Z2664,Z2664⟩,Z3864⟩,⟨⟨Z888,(R (R Z5357 u100 100) u114 114),Z888,Z888⟩,⟨Z1842,(R (R Z5739 u114 114) u117 117),Z1842,Z1842⟩,⟨Z2878,Z6648,Z2878,Z2878⟩,(R Z4822 u117 117)⟩,⟨⟨Z1032,Z5438,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z5842 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6880,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4982⟩⟩,⟨⟨⟨Z270,(R Z5137 u100 100),Z270,Z270⟩,⟨(R u28 Z1349 28),Z5565,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2404,Z6154,Z2404,Z2404⟩,⟨Z3691,(R Z7849 u111 111),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z583 80),(R Z5281 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1712,(R (R Z5657 u100 100) u114 114),Z1712,Z1712⟩,⟨Z2681,Z6448,Z2681,Z2681⟩,Z4319⟩,⟨⟨Z941,Z5379,Z941,Z941⟩,⟨Z1925,(R Z5768 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R Z6692 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u54 Z1083 54),Z5459,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2196,(R Z5865 u117 117),Z2196,Z2196⟩,⟨Z3357,Z6900,Z3357,Z3357⟩,(R (R Z5045 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5054 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1105,Z5464,Z1105,Z1105⟩,⟨Z2217,(R (R Z5871 u117 117) u124 124),Z2217,Z2217⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5148,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5577 u117 117),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2427 u15 15),(R Z6180 u75 75),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3712⟩,⟨⟨Z609,(R Z5294 u117 117),Z609,Z609⟩,⟨Z1735,(R Z5663 u100 100),Z1735,Z1735⟩,⟨Z2686,Z6472,Z2686,Z2686⟩,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z952,(R Z5386 u117 117),Z952,Z952⟩,⟨Z1952,(R Z5776 u114 114),Z1952,Z1952⟩,⟨(R u121 Z2954 121),(R Z6706 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4853 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),Z5487,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,Z5988,Z2251,Z2251⟩,⟨Z3452,(R Z7278 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z422 65),(R Z5178 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1408 28),Z5600,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u54 Z2572 54),(R Z6226 u75 75),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3759⟩,⟨⟨(R u80 Z796 80),Z5318,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1805,(R Z5686 u100 100),Z1805,Z1805⟩,⟨Z2735,Z6532,Z2735,Z2735⟩,(R Z4764 u117 117)⟩,⟨⟨(R u28 Z979 28),(R Z5410 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1992 7),(R Z5807 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5100 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z5505 u117 117),Z1235,Z1235⟩,⟨Z2281,Z6024,Z2281,Z2281⟩,⟨Z3570,Z7639,Z3570,Z3570⟩⟩,⟨⟨Z481,Z5209,Z481,Z481⟩,⟨Z1554,(R Z5621 u117 117),Z1554,Z1554⟩,⟨Z2649,Z6350,Z2649,Z2649⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R (R Z5704 u100 100) u117 117),Z1829,Z1829⟩,⟨Z2836,(R Z6620 u111 111),Z2836,Z2836⟩,(R Z4797 u124 124)⟩,⟨⟨Z1008,(R Z5427 u117 117),Z1008,Z1008⟩,⟨(R u57 Z2089 57),Z5831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6858,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4912⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5126,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u28 Z1302 28),(R Z5529 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2382 126),(R Z6090 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩,⟨⟨(R Z518 u15 15),(R Z5245 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u1 Z1666 1),(R Z5642 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R Z6414 u95 95),Z2669,Z2669⟩,Z3881⟩,⟨⟨Z902,(R Z5362 u100 100),Z902,Z902⟩,⟨Z1893,Z5746,Z1893,Z1893⟩,⟨Z2911,(R Z6664 u111 111),Z2911,Z2911⟩,Z4829⟩,⟨⟨Z1054,(R Z5443 u100 100),Z1054,Z1054⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5853 u114 114) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩,(R (R Z5000 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5065,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5472,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2239 u75 75),Z5958,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3388,(R Z7049 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5155 u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 Z1396 28),(R Z5586 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6192 u75 75),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z657,(R (R Z5301 u114 114) u124 124),Z657,Z657⟩,⟨(R Z1760 u100 100),(R Z5669 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2699,Z6488,Z2699,Z2699⟩,Z4742⟩,⟨⟨(R Z967 u67 67),(R Z5391 u114 114),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1963,(R (R Z5784 u117 117) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2958 121),Z6717,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5085,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1204,Z5493,Z1204,Z1204⟩,⟨Z2255,Z6000,Z2255,Z2255⟩,⟨Z3500,Z7499,Z3500,Z3500⟩⟩,⟨⟨Z453,(R Z5182 u114 114),Z453,Z453⟩,⟨(R u28 Z1412 28),(R Z5606 u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2613,(R Z6244 u77 77),Z2613,Z2613⟩,Z3776⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5323 u117 117),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5692 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6580 u95 95),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4772 u100 100)⟩,⟨⟨(R u28 Z984 28),(R Z5414 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),(R Z5813 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6814,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5113 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1265 121),Z5511,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6032,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3589,Z7728,Z3589,Z3589⟩⟩,⟨⟨Z486,Z5219,Z486,Z486⟩,⟨Z1566,(R Z5626 u114 114),Z1566,Z1566⟩,⟨Z2657,(R Z6368 u95 95),Z2657,Z2657⟩,Z3854⟩,⟨⟨Z873,Z5349,Z873,Z873⟩,⟨Z1833,(R Z5715 u124 124),Z1833,Z1833⟩,⟨Z2856,Z6632,Z2856,Z2856⟩,(R Z4807 u114 114)⟩,⟨⟨(R Z1017 u92 92),(R Z5431 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2112 121),(R Z5835 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z6865,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5130 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5550,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R Z6104 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,Z7823,Z3651,Z3651⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5254 u100 100) u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1694 65),(R (R Z5648 u117 117) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,Z4131⟩,⟨⟨(R Z913 u114 114),(R Z5369 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1902,(R Z5750 u124 124),Z1902,Z1902⟩,⟨(R (R Z2926 u118 118) u128 128),Z6676,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4834 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5448 u100 100) u114 114),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2183,(R (R Z5857 u114 114) u117 117),Z2183,Z2183⟩,⟨Z3325,Z6893,Z3325,Z3325⟩,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5071 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z5479 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R Z5968 u77 77),Z2243,Z2243⟩,⟨Z3424,Z7168,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R Z5159 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1400 28),(R Z5591 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u80 Z2498 80),(R Z6204 u75 75),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3735⟩,⟨⟨Z696,(R (R Z5308 u117 117) u124 124),Z696,Z696⟩,⟨Z1765,(R (R Z5674 u100 100) u114 114),Z1765,Z1765⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6508,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4752⟩,⟨⟨Z971,(R Z5399 u117 117),Z971,Z971⟩,⟨(R Z1974 u118 118),(R Z5794 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),Z6725,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5089,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1219,(R (R Z5497 u114 114) u124 124),Z1219,Z1219⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3506,Z7584,Z3506,Z3506⟩⟩,⟨⟨Z461,(R Z5190 u124 124),Z461,Z461⟩,⟨(R u28 Z1419 28),(R Z5613 u117 117),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2632,(R Z6264 u77 77),Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u1 Z823 1),Z5332,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6596 u95 95),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4784⟩,⟨⟨Z989,(R Z5419 u100 100),Z989,Z989⟩,⟨Z2053,(R Z5817 u114 114),Z2053,Z2053⟩,⟨(R u121 Z3055 121),Z6835,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4891 u114 114)⟩⟩,⟨⟨⟨Z160,Z5118,Z160,Z160⟩,⟨(R u121 Z1274 121),(R Z5517 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,(R Z7777 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z490,(R Z5223 u100 100),Z490,Z490⟩,⟨(R Z1578 u15 15),Z5631,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2661,Z6382,Z2661,Z2661⟩,Z3861⟩,⟨⟨Z882,(R Z5353 u100 100),Z882,Z882⟩,⟨Z1837,(R Z5732 u114 114),Z1837,Z1837⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z6642 u111 111),(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,Z4812⟩,⟨⟨(R Z1021 u92 92),Z5435,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2121 121),(R (R Z5839 u114 114) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6876,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z5134 u100 100) u117 117),Z247,Z247⟩,⟨(R u28 Z1344 28),Z5559,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2396,(R Z6136 u95 95),Z2396,Z2396⟩,⟨Z3665,Z7832,Z3665,Z3665⟩⟩,⟨⟨(R u28 Z560 28),(R Z5271 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1701 65),(R Z5652 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,(R Z6440 u111 111),Z2678,Z2678⟩,Z4255⟩,⟨⟨Z917,Z5375,Z917,Z917⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5757 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2945 57),Z6684,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4839 u100 100)⟩,⟨⟨Z1079,(R Z5453 u100 100),Z1079,Z1079⟩,⟨Z2188,(R Z5861 u114 114),Z2188,Z2188⟩,⟨Z3351,Z6897,Z3351,Z3351⟩,(R Z5042 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5075,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z5483,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,Z5980,Z2247,Z2247⟩,⟨Z3430,(R Z7265 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R Z5170 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1404 28),(R Z5595 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u121 Z2547 121),(R Z6214 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3753⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5314,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1788,(R Z5680 u100 100),Z1788,Z1788⟩,⟨(R u54 Z2722 54),Z6518,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4757⟩,⟨⟨(R u28 Z975 28),(R Z5405 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),(R Z5802 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6755 u75 75) u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5501 u124 124),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2267,Z6016,Z2267,Z2267⟩,⟨Z3545,Z7608,Z3545,Z3545⟩⟩,⟨⟨Z476,(R Z5204 u117 117),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),Z5617,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2643,(R Z6280 u77 77),Z2643,Z2643⟩,Z3823⟩,⟨⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R (R Z5700 u100 100) u124 124),Z1825,Z1825⟩,⟨Z2826,Z6610,Z2826,Z2826⟩,Z4790⟩,⟨⟨Z1000,Z5423,Z1000,Z1000⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5825 u114 114),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3059 121),(R Z6851 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4899 u117 117) u124 124)⟩⟩,⟨⟨⟨Z164,Z5122,Z164,Z164⟩,⟨(R u121 Z1280 121),(R Z5523 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6072,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3619,(R Z7796 u95 95),Z3619,Z3619⟩⟩,⟨⟨(R Z514 u15 15),(R Z5235 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5638 u114 114),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2665,Z6394,Z2665,Z2665⟩,Z3866⟩,⟨⟨Z891,(R Z5358 u100 100),Z891,Z891⟩,⟨Z1871,(R Z5740 u114 114),Z1871,Z1871⟩,⟨Z2884,Z6652,Z2884,Z2884⟩,Z4825⟩,⟨⟨Z1044,(R Z5439 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z5845 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6881 u111 111),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z292,Z5138,Z292,Z292⟩,⟨Z1358,(R Z5572 u114 114),Z1358,Z1358⟩,⟨Z2407,(R Z6160 u111 111),Z2407,Z2407⟩,⟨Z3696,Z7851,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z585 80),(R Z5286 u114 114),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1723,(R Z5658 u100 100),Z1723,Z1723⟩,⟨Z2682,Z6452,Z2682,Z2682⟩,(R Z4347 u114 114)⟩,⟨⟨Z942,(R Z5380 u124 124),Z942,Z942⟩,⟨Z1928,(R Z5770 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z6694,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4844 u100 100)⟩,⟨⟨Z1088,(R Z5460 u117 117),Z1088,Z1088⟩,⟨Z2198,(R Z5866 u124 124),Z2198,Z2198⟩,⟨Z3359,(R Z6909 u75 75),Z3359,Z3359⟩,(R Z5049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5056 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5467 u114 114),Z1114,Z1114⟩,⟨Z2223,(R Z5872 u124 124),Z2223,Z2223⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z305 7),Z5150,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R (R Z5582 u117 117) u124 124),(R (R (R Z1392 u75 75) u92 92) u95 95),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨Z2454,(R Z6182 u75 75),Z2454,Z2454⟩,Z3713⟩,⟨⟨(R Z620 u15 15),(R Z5298 u114 114),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1743,(R Z5665 u100 100),Z1743,Z1743⟩,⟨Z2689,Z6476,Z2689,Z2689⟩,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨Z958,Z5387,Z958,Z958⟩,⟨Z1954,(R (R Z5777 u114 114) u124 124),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R Z6708 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4856⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5082 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R Z5488 u114 114),Z1182,Z1182⟩,⟨Z2252,(R Z5994 u95 95),Z2252,Z2252⟩,⟨Z3458,(R Z7288 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z5179 u114 114) u117 117),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u28 Z1409 28),(R Z5602 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2576,(R Z6228 u75 75),Z2576,Z2576⟩,Z3760⟩,⟨⟨(R u80 Z797 80),Z5319,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5687 u100 100) u114 114),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6570 u95 95),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4765⟩,⟨⟨Z980,Z5411,Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z5809 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4877 u114 114)⟩⟩,⟨⟨⟨Z87,Z5101,Z87,Z87⟩,⟨(R u57 Z1239 57),(R Z5506 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6026,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3581,Z7669,Z3581,Z3581⟩⟩,⟨⟨Z482,(R Z5210 u100 100),Z482,Z482⟩,⟨Z1557,Z5622,Z1557,Z1557⟩,⟨Z2652,Z6356,Z2652,Z2652⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R Z5346 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R (R Z5705 u100 100) u124 124),Z1830,Z1830⟩,⟨Z2839,Z6622,Z2839,Z2839⟩,Z4799⟩,⟨⟨Z1009,Z5428,Z1009,Z1009⟩,⟨(R u57 Z2091 57),(R Z5832 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6859,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4917 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5127 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5531 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6092 u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩,⟨⟨(R Z519 u15 15),Z5246,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5643 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,(R Z6416 u95 95),Z2670,Z2670⟩,Z3882⟩,⟨⟨Z904,Z5363,Z904,Z904⟩,⟨Z1894,(R Z5747 u117 117),Z1894,Z1894⟩,⟨Z2914,Z6668,Z2914,Z2914⟩,Z4831⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5444 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2169,(R Z5854 u114 114),Z2169,Z2169⟩,⟨Z3321,Z6889,Z3321,Z3321⟩,(R Z5006 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5066,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5473,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z5962 u75 75),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3390,Z7091,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),Z5156,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1397 28),(R Z5587 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6198 u75 75) u95 95),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5302 u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5670 u100 100) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6492,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4745 u114 114)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5393 u117 117),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1968,(R Z5786 u124 124),Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4862 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5086 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1205,(R Z5494 u114 114),Z1205,Z1205⟩,⟨Z2256,Z6002,Z2256,Z2256⟩,⟨Z3501,Z7508,Z3501,Z3501⟩⟩,⟨⟨Z456,(R Z5185 u124 124),Z456,Z456⟩,⟨(R u28 Z1413 28),Z5608,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2619,(R Z6248 u77 77),Z2619,Z2619⟩,Z3780⟩,⟨⟨Z811,Z5324,Z811,Z811⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5693 u100 100) u114 114),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6584 u95 95),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4778 u114 114)⟩,⟨⟨(R u28 Z985 28),(R Z5415 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2030,(R Z5814 u124 124),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6816,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5115 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1268 121),Z5512,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6036 u75 75),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3591,(R Z7769 u95 95),Z3591,Z3591⟩⟩,⟨⟨Z487,(R Z5220 u124 124),Z487,Z487⟩,⟨Z1571,(R Z5628 u117 117),Z1571,Z1571⟩,⟨Z2658,Z6372,Z2658,Z2658⟩,Z3858⟩,⟨⟨Z875,(R Z5350 u124 124),Z875,Z875⟩,⟨Z1834,(R Z5719 u114 114),Z1834,Z1834⟩,⟨(R (R Z2872 u103 103) u117 117),Z6634,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R Z4809 u117 117)⟩,⟨⟨(R Z1018 u92 92),Z5432,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2115 121),Z5836,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6867,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5131 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1339 u94 94),Z5551,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6108 u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3653,Z7825,Z3653,Z3653⟩⟩,⟨⟨(R u28 Z554 28),(R Z5255 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1695 65),(R Z5649 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6430,Z2675,Z2675⟩,Z4139⟩,⟨⟨(R Z914 u114 114),Z5370,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5751,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6678 u111 111),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4835⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5450 u100 100) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2185,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2185,Z2185⟩,⟨Z3326,Z6894,Z3326,Z3326⟩,(R Z5027 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z5480,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z5974,Z2244,Z2244⟩,⟨Z3425,(R Z7223 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R Z5163 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1401 28),(R (R Z5592 u100 100) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6206 u75 75),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3737⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z5309 u117 117),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1773,(R (R Z5676 u100 100) u117 117),Z1773,Z1773⟩,⟨(R (R Z2717 u100 100) u124 124),Z6510,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4753⟩,⟨⟨(R u28 Z972 28),(R Z5401 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1975 u118 118),Z5795,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),Z6726,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5090 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1221,(R Z5498 u114 114),Z1221,Z1221⟩,⟨Z2260,Z6010,Z2260,Z2260⟩,⟨Z3519,Z7586,Z3519,Z3519⟩⟩,⟨⟨Z469,(R Z5192 u124 124),Z469,Z469⟩,⟨Z1447,Z5614,Z1447,Z1447⟩,⟨Z2634,(R Z6268 u77 77),Z2634,Z2634⟩,Z3793⟩,⟨⟨(R u65 Z840 65),(R Z5336 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R (R Z5697 u100 100) u114 114),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6600 u95 95),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4786⟩,⟨⟨(R u28 Z990 28),Z5420,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2054,(R Z5821 u124 124),Z2054,Z2054⟩,⟨(R u121 Z3056 121),Z6837,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨Z161,Z5119,Z161,Z161⟩,⟨(R u121 Z1276 121),(R Z5519 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6056,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,(R Z7778 u95 95),Z3610,Z3610⟩⟩,⟨⟨Z491,Z5227,Z491,Z491⟩,⟨(R Z1579 u15 15),(R Z5632 u114 114),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2662,Z6386,Z2662,Z2662⟩,Z3862⟩,⟨⟨Z884,(R Z5354 u100 100),Z884,Z884⟩,⟨Z1838,Z5735,Z1838,Z1838⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6644 u111 111),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z4813⟩,⟨⟨(R Z1022 u92 92),Z5436,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2123 121),(R Z5840 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6878 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5135 u100 100),Z267,Z267⟩,⟨(R u28 Z1346 28),(R Z5562 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,Z6138,Z2402,Z2402⟩,⟨Z3670,(R Z7840 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u28 Z562 28),(R Z5273 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1703 65),(R Z5654 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,Z6442,Z2679,Z2679⟩,Z4263⟩,⟨⟨Z938,(R Z5376 u114 114),Z938,Z938⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5759 u124 124),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4840 u100 100)⟩,⟨⟨(R u54 Z1080 54),Z5456,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2189,(R (R Z5862 u114 114) u124 124),Z2189,Z2189⟩,⟨Z3353,(R Z6898 u111 111),Z3353,Z3353⟩,(R (R Z5043 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5076 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R Z5484 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z5982,Z2248,Z2248⟩,⟨Z3443,(R Z7266 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R Z5172 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1405 28),(R (R Z5596 u100 100) u124 124),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u121 Z2548 121),(R Z6216 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R Z5315 u100 100),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1789,(R (R Z5681 u100 100) u114 114),Z1789,Z1789⟩,⟨(R u54 Z2723 54),(R Z6522 u111 111),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4759⟩,⟨⟨Z976,(R (R Z5406 u114 114) u124 124),Z976,Z976⟩,⟨(R u7 Z1986 7),(R (R Z5803 u114 114) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z6756 u75 75),Z3018,Z3018⟩,Z4873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5096 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5502,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2269,(R Z6018 u111 111),Z2269,Z2269⟩,⟨Z3547,Z7623,Z3547,Z3547⟩⟩,⟨⟨Z478,Z5205,Z478,Z478⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),Z5618,(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨Z2645,(R (R Z6284 u77 77) u111 111),Z2645,Z2645⟩,Z3824⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5701 u100 100),Z1826,Z1826⟩,⟨Z2827,Z6612,Z2827,Z2827⟩,(R Z4793 u114 114)⟩,⟨⟨Z1002,Z5424,Z1002,Z1002⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5826 u114 114) u124 124),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3060 121),(R Z6852 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4900 u117 117)⟩⟩,⟨⟨⟨Z165,(R Z5123 u117 117),Z165,Z165⟩,⟨Z1288,(R Z5524 u100 100),Z1288,Z1288⟩,⟨(R (R Z2347 u77 77) u111 111),Z6076,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3620,Z7798,Z3620,Z3620⟩⟩,⟨⟨(R Z515 u15 15),Z5239,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z5639 u114 114) u117 117),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2666,Z6400,Z2666,Z2666⟩,Z3868⟩,⟨⟨Z892,(R (R Z5359 u100 100) u117 117),Z892,Z892⟩,⟨Z1879,(R (R Z5741 u114 114) u124 124),Z1879,Z1879⟩,⟨Z2885,Z6654,Z2885,Z2885⟩,(R Z4826 u100 100)⟩,⟨⟨Z1046,Z5440,Z1046,Z1046⟩,⟨Z2145,(R Z5847 u117 117),Z2145,Z2145⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z6884 u75 75),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5142 u114 114),Z293,Z293⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),(R (R Z5573 u114 114) u117 117),(R (R (R Z1388 u75 75) u92 92) u95 95),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨Z2412,Z6168,Z2412,Z2412⟩,⟨Z3707,(R Z7852 u111 111),Z3707,Z3707⟩⟩,⟨⟨Z587,(R Z5288 u117 117),Z587,Z587⟩,⟨Z1724,(R (R Z5659 u100 100) u117 117),Z1724,Z1724⟩,⟨Z2683,(R Z6460 u95 95),Z2683,Z2683⟩,Z4367⟩,⟨⟨Z943,Z5383,Z943,Z943⟩,⟨Z1931,(R Z5772 u124 124),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6700,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u54 Z1089 54),Z5461,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2207,(R Z5868 u124 124),Z2207,Z2207⟩,⟨Z3373,(R Z6911 u75 75),Z3373,Z3373⟩,(R Z5051 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5058,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1123 u94 94),(R Z5469 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5954,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3385,Z7032,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z306 7),(R Z5151 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5583 u117 117),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2459,(R Z6184 u75 75),Z2459,Z2459⟩,Z3715⟩,⟨⟨(R Z625 u15 15),(R (R Z5299 u114 114) u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1756,(R (R Z5666 u100 100) u114 114),Z1756,Z1756⟩,⟨Z2690,Z6480,Z2690,Z2690⟩,(R Z4739 u100 100)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5388 u124 124),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1959,(R Z5781 u124 124),Z1959,Z1959⟩,⟨(R u121 Z2956 121),Z6712,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1202,(R Z5490 u117 117),Z1202,Z1202⟩,⟨Z2253,(R Z5996 u95 95),Z2253,Z2253⟩,⟨Z3489,(R Z7292 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z440,(R Z5180 u114 114),Z440,Z440⟩,⟨(R u28 Z1410 28),(R Z5604 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u54 Z2579 54),(R Z6232 u75 75),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3762⟩,⟨⟨(R u80 Z800 80),Z5320,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5690 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6572 u95 95),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4766 u124 124)⟩,⟨⟨(R u28 Z981 28),(R Z5412 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1995 7),Z5810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6804,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5103 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z5507,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u100 100),Z6028,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3585,Z7683,Z3585,Z3585⟩⟩,⟨⟨Z483,(R Z5216 u114 114),Z483,Z483⟩,⟨Z1560,(R Z5623 u124 124),Z1560,Z1560⟩,⟨Z2655,Z6360,Z2655,Z2655⟩,Z3840⟩,⟨⟨Z859,Z5347,Z859,Z859⟩,⟨Z1831,(R Z5706 u100 100),Z1831,Z1831⟩,⟨Z2843,Z6626,Z2843,Z2843⟩,Z4800⟩,⟨⟨Z1012,(R Z5429 u124 124),Z1012,Z1012⟩,⟨(R u57 Z2093 57),(R (R Z5833 u117 117) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6861,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5128 u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1322,Z5534,Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6094,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3647,(R Z7812 u111 111),Z3647,Z3647⟩⟩,⟨⟨Z546,(R (R Z5252 u100 100) u114 114),Z546,Z546⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6418,Z2671,Z2671⟩,Z3883⟩,⟨⟨Z907,Z5365,Z907,Z907⟩,⟨Z1895,(R (R Z5748 u117 117) u124 124),Z1895,Z1895⟩,⟨Z2923,Z6672,Z2923,Z2923⟩,(R Z4832 u114 114)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5445 u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2177,(R (R Z5855 u114 114) u124 124),Z2177,Z2177⟩,⟨Z3322,Z6890,Z3322,Z3322⟩,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5067 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5474,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5964 u75 75),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3415,Z7114,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z337 7),Z5157,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1398 28),(R Z5588 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u80 Z2493 80),(R (R Z6200 u75 75) u95 95),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3732⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5303 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5672 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6500 u95 95),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,(R Z4749 u124 124)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5395 u124 124),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1971 u118 118),(R Z5790 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2960 121),Z6720,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5087,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R (R Z5495 u114 114) u117 117),Z1206,Z1206⟩,⟨Z2257,Z6004,Z2257,Z2257⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩,⟨⟨Z458,(R (R Z5188 u117 117) u124 124),Z458,Z458⟩,⟨(R u28 Z1414 28),Z5610,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2620,(R Z6252 u77 77),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5325 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6588 u95 95),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u28 Z987 28),(R Z5417 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2041,Z5815,Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6818,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4889 u114 114)⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨(R u121 Z1270 121),Z5513,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6040 u77 77),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3596,(R Z7771 u95 95),Z3596,Z3596⟩⟩,⟨⟨Z488,Z5221,Z488,Z488⟩,⟨(R Z1574 u15 15),Z5629,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2659,Z6376,Z2659,Z2659⟩,Z3859⟩,⟨⟨Z877,Z5351,Z877,Z877⟩,⟨Z1835,(R Z5730 u124 124),Z1835,Z1835⟩,⟨(R (R Z2873 u87 87) u117 117),Z6636,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,Z4810⟩,⟨⟨Z1019,Z5433,Z1019,Z1019⟩,⟨(R u121 Z2117 121),(R Z5837 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z6869,Z3211,Z3211⟩,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5132 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5553 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z6116,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,(R Z7827 u111 111),Z3656,Z3656⟩⟩,⟨⟨Z555,(R Z5262 u114 114),Z555,Z555⟩,⟨(R u65 Z1698 65),(R Z5650 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6432,Z2676,Z2676⟩,Z4197⟩,⟨⟨(R Z915 u114 114),(R Z5371 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5752 u124 124),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2929 u128 128),(R Z6680 u111 111),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4836 u124 124)⟩,⟨⟨Z1076,(R Z5451 u100 100),Z1076,Z1076⟩,⟨Z2186,(R (R Z5859 u114 114) u117 117),Z2186,Z2186⟩,⟨Z3328,Z6895,Z3328,Z3328⟩,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5073,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z5481,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z5976,Z2245,Z2245⟩,⟨Z3427,(R (R Z7261 u75 75) u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),Z5164,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1402 28),(R Z5593 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u57 Z2509 57),(R Z6208 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u80 (R u79 Z785 79) 80),(R Z5310 u124 124),(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨Z1779,(R (R Z5678 u100 100) u124 124),Z1779,Z1779⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6512,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,Z4755⟩,⟨⟨Z973,(R Z5403 u114 114),Z973,Z973⟩,⟨(R Z1976 u118 118),(R Z5796 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2964 121),(R Z6731 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4869⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1223,(R Z5499 u117 117),Z1223,Z1223⟩,⟨Z2261,Z6012,Z2261,Z2261⟩,⟨Z3521,(R Z7601 u95 95),Z3521,Z3521⟩⟩,⟨⟨Z470,Z5200,Z470,Z470⟩,⟨Z1461,(R Z5615 u124 124),Z1461,Z1461⟩,⟨Z2637,(R Z6272 u77 77),Z2637,Z2637⟩,Z3799⟩,⟨⟨(R u65 Z843 65),(R Z5338 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R (R Z5698 u100 100) u117 117),Z1823,Z1823⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6604,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4787 u100 100)⟩,⟨⟨Z997,Z5421,Z997,Z997⟩,⟨Z2070,(R Z5823 u114 114),Z2070,Z2070⟩,⟨(R u121 Z3057 121),(R Z6848 u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4893 u114 114)⟩⟩,⟨⟨⟨Z162,Z5120,Z162,Z162⟩,⟨(R u121 Z1277 121),Z5520,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,(R (R Z7791 u95 95) u111 111),Z3611,Z3611⟩⟩,⟨⟨Z492,(R Z5231 u117 117),Z492,Z492⟩,⟨Z1606,(R Z5634 u117 117),Z1606,Z1606⟩,⟨Z2663,(R Z6390 u111 111),Z2663,Z2663⟩,Z3863⟩,⟨⟨Z887,(R Z5356 u100 100),Z887,Z887⟩,⟨Z1839,(R Z5738 u114 114),Z1839,Z1839⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6646,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4818⟩,⟨⟨Z1023,(R Z5437 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R (R Z5841 u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6879,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4965⟩⟩,⟨⟨⟨Z268,(R (R Z5136 u100 100) u124 124),Z268,Z268⟩,⟨(R u28 Z1347 28),(R Z5564 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2403,Z6150,Z2403,Z2403⟩,⟨Z3689,Z7844,Z3689,Z3689⟩⟩,⟨⟨(R u28 Z566 28),(R Z5279 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1706,(R Z5655 u100 100),Z1706,Z1706⟩,⟨Z2680,Z6444,Z2680,Z2680⟩,(R Z4291 u114 114)⟩,⟨⟨Z940,(R Z5378 u117 117),Z940,Z940⟩,⟨Z1924,(R Z5766 u124 124),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6690 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4842 u100 100)⟩,⟨⟨Z1082,(R Z5458 u114 114),Z1082,Z1082⟩,⟨Z2194,(R (R Z5864 u117 117) u124 124),Z2194,Z2194⟩,⟨Z3355,Z6899,Z3355,Z3355⟩,(R Z5044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5078,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1146 7),Z5485,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z5984,Z2249,Z2249⟩,⟨Z3445,(R Z7267 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R Z5174 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1406 28),(R Z5597 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u54 Z2561 54),(R Z6218 u75 75),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3756⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5316,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1790,(R (R Z5683 u100 100) u117 117),Z1790,Z1790⟩,⟨(R u54 Z2726 54),(R Z6524 u111 111),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4761⟩,⟨⟨Z977,(R Z5407 u114 114),Z977,Z977⟩,⟨(R u7 Z1987 7),(R Z5804 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6760 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5098 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5503 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2272,(R Z6020 u111 111),Z2272,Z2272⟩,⟨Z3550,Z7628,Z3550,Z3550⟩⟩,⟨⟨Z479,(R Z5206 u124 124),Z479,Z479⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z5619 u114 114),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨Z2646,(R Z6288 u77 77),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u65 Z851 65),Z5343,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5702 u100 100) u117 117),Z1827,Z1827⟩,⟨Z2830,Z6614,Z2830,Z2830⟩,(R Z4795 u117 117)⟩,⟨⟨Z1003,(R Z5425 u114 114),Z1003,Z1003⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5829,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u28 Z3091 28),Z6856,(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4901 u124 124)⟩⟩,⟨⟨⟨Z166,Z5124,Z166,Z166⟩,⟨(R u28 Z1290 28),(R (R Z5526 u100 100) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2377 126),Z6080,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,Z7799,Z3633,Z3633⟩⟩,⟨⟨(R Z516 u15 15),(R Z5241 u114 114),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1659,(R Z5640 u114 114),Z1659,Z1659⟩,⟨Z2667,Z6404,Z2667,Z2667⟩,Z3875⟩,⟨⟨Z895,(R Z5360 u100 100),Z895,Z895⟩,⟨Z1885,(R Z5742 u114 114),Z1885,Z1885⟩,⟨Z2897,Z6656,Z2897,Z2897⟩,Z4827⟩,⟨⟨Z1047,(R Z5441 u124 124),Z1047,Z1047⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5848 u117 117) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z6885 u77 77),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5144 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5575 u114 114) u124 124),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2413,(R (R Z6172 u75 75) u77 77),Z2413,Z2413⟩,Z3708⟩,⟨⟨(R u80 Z590 80),(R Z5290 u124 124),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1726,(R (R Z5661 u100 100) u124 124),Z1726,Z1726⟩,⟨Z2684,Z6464,Z2684,Z2684⟩,(R Z4545 u124 124)⟩,⟨⟨Z945,(R Z5384 u114 114),Z945,Z945⟩,⟨Z1937,(R Z5774 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z6702 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4846 u100 100)⟩,⟨⟨(R u54 Z1092 54),(R Z5462 u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2210,(R (R Z5869 u117 117) u124 124),Z2210,Z2210⟩,⟨Z3375,(R Z6912 u75 75),Z3375,Z3375⟩,(R (R Z5052 u117 117) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23131 ok23131)
