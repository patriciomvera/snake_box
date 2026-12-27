import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 720650713478463496) (lf 90117)) (node (lf 10625756950164884619280) (lf 1026904284635299864) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634004080183119200394) (lf 11274764340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 1117019163639873638) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 756683911430455428) (lf 12214919196) (lf 6051252709085342334988) (lf 756683911430455428)) (node (lf 1400875) (lf 918817891968155672) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1035953269895905380) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488242360368) (lf 1080987063388209224) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638256168252833928) (lf 126450682724363) (lf 972858889681436692) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 11274879004) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 125356540198964) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 8486511196778003169364) (lf 3211529) (lf 3211529))) (node (node (lf 2214797321) (lf 1026937272601968724) (lf 972868785286086694) (lf 2214797321)) (node (lf 125908377182341) (lf 131948912115740) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101198496) (lf 1080989262411497524) (lf 15101198496) (lf 15101198496)) (node (lf 3522875) (lf 9371981940512506298464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3424633) (lf 765686710423339016) (lf 1204359)) (node (lf 15235063971) (lf 1035920283473330200) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260804) (lf 119858982617178) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411765419) (lf 1117009263874179130) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 79174300680324) (lf 131950724382748) (lf 891789699013197836) (lf 79174300680324)) (node (lf 3288719403) (lf 8633995044390051610648) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 126450682724396) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 8043735291414593568844) (lf 1859795) (lf 1859795))) (node (node (lf 15944596496389) (lf 125356540518500) (lf 7305703369191469744150) (lf 15944596496389)) (node (lf 1414164371814629418) (lf 123151745122332) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117012018962530456) (lf 123151745351732) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3227927) (lf 9371999948313946046548) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711134344) (lf 1026940571136852058) (lf 972874282844225584) (lf 972865490711134344)) (node (lf 118211393151171) (lf 1026937269984591900) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007331) (lf 136351656640570) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 9150666050922397696102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 83572212072472) (lf 909801898499457032) (lf 9463472261)) (node (lf 1026913085091496068) (lf 1143997876691894296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027448523) (lf 125355600674888) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332567638062) (lf 954875276826345544) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 126455112622182) (lf 7231817312605183361044) (lf 1695889)) (node (lf 16040452267) (lf 8634040080386325397528) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 954875276826345516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 8855419052257054507084) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 139647037456442) (lf 8781415875692177211418) (lf 47830836387863)) (node (lf 1564849) (lf 128649974415388) (lf 1564849) (lf 1564849)) (node (lf 745501) (lf 1144026463994478644) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 8855464093750886432854) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1144037459715145824) (lf 936857581124190278) (lf 15944730714125)) (node (lf 57730333745223) (lf 1053962166686400540) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1053954475205410892) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 5682263782215928414216) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 1008889888475185176) (lf 7231790286609372577804) (lf 1237127)) (node (lf 127005875364007) (lf 918834389742878744) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553901350691461298454544) (lf 1080980470076670036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773485231) (lf 1117009263874179144) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731785) (lf 126450682658827) (lf 7969732111551181389844) (lf 2214731785)) (node (lf 11879653521) (lf 8855464059666025971736) (lf 11879653521) (lf 11879653521)) (node (lf 48934106603593) (lf 1053965465221333036) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640414) (lf 9150666036628746534988) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7895918115861830975622) (lf 131950724382792) (lf 765702103586127908) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 139650191573020) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424664121374) (lf 1144031961552699444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 8855464095949909688410) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 1080992562758418538) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527527676485877768) (lf 1080990361923141660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805189808295) (lf 1117010367546851414) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539301) (lf 7231799291609604079624) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 738665112659066888) (lf 155659)) (node (lf 15100813471) (lf 1143997876691763224) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 119858042454068) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044872) (lf 1144042960427401322) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 106507) (lf 112159514787868) (lf 7969714092754625363980) (lf 106507)) (node (lf 90068884532267569981440010) (lf 1008889885857742872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1080990365681320038) (lf 14698602707) (lf 14698602707)) (node (lf 16175186096) (lf 1080989262411497544) (lf 16175186096) (lf 16175186096))) (node (node (lf 1812127763) (lf 128652189450292) (lf 1071938082557460500) (lf 1812127763)) (node (lf 1107989974220161190) (lf 123156577386524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 136351656640564) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 9371954912317672259668) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 1144030862645379156) (lf 8781442906086034505770) (lf 88520954929301)) (node (lf 1026937276495052932) (lf 963882476215304220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 1080990361923141684) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 9150666047623862812768) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7305793433487435923464) (lf 1597579)) (node (lf 12013887651) (lf 1144006674530418712) (lf 12013887651) (lf 12013887651)) (node (lf 114362968211596) (lf 128655075639402) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857655943338) (lf 1008926169741606970) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 139647305891868) (lf 76972794036236) (lf 253969)) (node (lf 3154468903) (lf 7896161310237346398232) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 139646432870444) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 8634031101774372962380) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 128655075401834) (lf 891795195900248086) (lf 46732801187861)) (node (lf 1564735) (lf 136347495268380) (lf 1564735) (lf 1564735)) (node (lf 6376087635) (lf 131948912115764) (lf 6376087635) (lf 6376087635)) (node (lf 3162395) (lf 8265123247394833252438) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 1080983766665396314) (lf 936853182406590526) (lf 50031738740763)) (node (lf 963883583311200390) (lf 1117009263874179100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 123157516910664) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 9372063014101892137072) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 83565836697611) (lf 972852292611670024) (lf 10000375941)) (node (lf 1324083581831888902) (lf 918817891967991832) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16040714443) (lf 136350717116488) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 1035940071326974024) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 131952670761072) (lf 8781343814799604269076) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8265123213309972791320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 981901273039798316) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8486511192379956658252) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044749778950) (lf 117656804573256) (lf 972862188887408666) (lf 10256777031044749778950)) (node (lf 12752126112) (lf 12214288412) (lf 12752126112) (lf 12752126112)) (node (lf 696397) (lf 1035944469373550644) (lf 696397) (lf 696397)) (node (lf 3309863) (lf 9150621006130030886998) (lf 3309863) (lf 3309863))) (node (node (lf 2214830093) (lf 1053967666459263076) (lf 108858631241798) (lf 2214830093)) (node (lf 57729796874309) (lf 1026943867054456860) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 981901279213862996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 7231790284410349322248) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852209157) (lf 1035911486239457304) (lf 7969660049559096819724) (lf 40133852209157)) (node (lf 8486322024707362447494) (lf 1008906382290452504) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 132506252353741) (lf 1117010366607327318) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 1026938369496236104) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436088337) (lf 12214919220) (lf 8781415872393642328084) (lf 5436088337)) (node (lf 1080961229026295952) (lf 8855473066865280729112) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769431) (lf 1117018059967332396) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114775790) (lf 8412679184486756958292) (lf 17114775790) (lf 17114775790))) (node (node (lf 1253401) (lf 954875280517398604) (lf 7969876235535350530084) (lf 1253401)) (node (lf 46734412161093) (lf 125351036928028) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 1053962166686400564) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 9371981937213971415130) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 1144050654123114616) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 1117021358502264860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 1053962171786805338) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457383) (lf 7969669054559328321544) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7453232278088559411208) (lf 548883)) (node (lf 1008894837821472912) (lf 92369177755672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 128654135607348) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 117653516124218) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 119856096296988) (lf 738667311682322444) (lf 1155211)) (node (lf 128654337392778) (lf 1116976278525247512) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569875) (lf 1117024660258488432) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1117019159478976584) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 139647305891892) (lf 720658410730946582) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 139649252048924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 126450682773556) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 9150611997831264501844) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 1008923973604081750) (lf 7453376411968333201450) (lf 119307280507017)) (node (lf 47834058006599) (lf 1035940071326973980) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 1117021358502264884) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 9150621013826612281444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7453376393276635529224) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 954846689523761176) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 123156577386554) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 1117015860944044090) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 12215189639) (lf 7305586274501646270484) (lf 385055)) (node (lf 7449468967) (lf 8486457120597125791768) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 131953610063916) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 8043744298613848326220) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 9328721978) (lf 972859989864153110) (lf 83572884127876)) (node (lf 1432213954964602910) (lf 4832264220) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 14698561738) (lf 963882476215304244) (lf 14698561738) (lf 14698561738)) (node (lf 3391773) (lf 9150566962934502342742) (lf 3391773) (lf 3391773))) (node (node (lf 120407194820755) (lf 1144034161180262490) (lf 7674737355146901635140) (lf 120407194820755)) (node (lf 8486466157489704943750) (lf 1026938369496236060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 131953610063944) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 5903588682303826657288) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 100065759813656) (lf 5534689831825006821388) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1008889885857579032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395977) (lf 1026932876501614668) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1144026463994478664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 3490021383) (lf 7305631310497920057364) (lf 1695903)) (node (lf 1369121227842879504) (lf 9371927857734559154200) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108004270019068102) (lf 1053958868151468076) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693419988264484952) (lf 9371954907919625748556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118207768879251) (lf 123151745351691) (lf 765699904562872352) (lf 118207768879251)) (node (lf 5033746499) (lf 117659958689820) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 1144030862041055284) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 9372026971011221946454) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 972891875030270032) (lf 2214846491)) (node (lf 57729259970569) (lf 1117015860944044060) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 1053958873251922004) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342687) (lf 7969660047360073564168) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 1080947482781679640) (lf 6051207673089068548108) (lf 9740205138888510980100)) (node (lf 97318121824393) (lf 1080963976328511512) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080987069898670284) (lf 1117012565630582874) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372022478413690945710) (lf 1144031961552699464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456909) (lf 116557292929076) (lf 855765300040679444) (lf 11879456909)) (node (lf 12282388627) (lf 9371999915328597213208) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 1144050653250650156) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204243271870) (lf 9371909876321398472788) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797335) (lf 1080976068271767559) (lf 972867686445547556) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 112155286896668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 1026943867054456884) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178809) (lf 9372063002007264231514) (lf 3178809) (lf 3178809))) (node (node (lf 855771900802187414) (lf 100065758904344) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 120410416455883) (lf 1144050653250650140) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 1035951071812173920) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 5903651732698609958920) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 7010528434717234380808) (lf 1138821)) (node (lf 2886000675) (lf 963862689435271192) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 12215189576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630361895557480490) (lf 963886874261880890) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 125353654517788) (lf 7010555458514021908492) (lf 1155085)) (node (lf 26941055082509) (lf 8043699234030272217112) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385237) (lf 116553870114860) (lf 5973385237) (lf 5973385237)) (node (lf 1666396739890462770) (lf 1144042956669141064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 117659959091286) (lf 7305658333195195957270) (lf 12013756563)) (node (lf 20938948632) (lf 4832198684) (lf 20938948632) (lf 20938948632)) (node (lf 136903762026649) (lf 112155286896692) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195157) (lf 9150621005030519259220) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394313) (lf 1117010364661170262) (lf 8781587021274110623786) (lf 119307817394313)) (node (lf 98531217785703672605851654) (lf 1144026463994478620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 1144050653250650164) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 9150666049822886068324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 891787499989942280) (lf 2483101701)) (node (lf 125905424130181) (lf 1035911484024389656) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731147) (lf 116559507521608) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 1080992560946430010) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187979) (lf 123156577706080) (lf 675621314274443284) (lf 1187979)) (node (lf 12819243183) (lf 9371900836136794882072) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 116553870278700) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 9150548943038434689100) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 128652189450298) (lf 7231844337501482516506) (lf 116558232961156)) (node (lf 17114325175) (lf 119852807651356) (lf 17114325175) (lf 17114325175)) (node (lf 120410617757850) (lf 1035940071326974004) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 8855446079352376918102) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 1071964470836527172) (lf 981871590588432522)) (node (lf 40136939708425) (lf 1144031961552699420) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369781412) (lf 981896881167351884) (lf 15369781412) (lf 15369781412)) (node (lf 3211601) (lf 7453115184498247565320) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 6124985642184786214924) (lf 188423)) (node (lf 100617059377319) (lf 1116976278525083672) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843385361) (lf 963886879764824148) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485287) (lf 1026937269984591944) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 12214173707) (lf 6272631656766815633428) (lf 1140957193)) (node (lf 1369155862660481040) (lf 9150593950447406153752) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1108004270018969750) (lf 1117010363385823276) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712122584) (lf 9150621000632472748108) (lf 16712122584) (lf 16712122584))) (node (node (lf 100615985488019) (lf 126450682888203) (lf 8781541979780278698016) (lf 100615985488019)) (node (lf 15235326147) (lf 126456051843100) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451415) (lf 1035945568885194804) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 8634085152666482901082) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 118754235891800) (lf 2080595991)) (node (lf 57730333745161) (lf 1080989262411497500) (lf 57730333745161) (lf 57730333745161)) (node (lf 127008828350631) (lf 981902378725490774) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 5903633718300100444168) (lf 3391845) (lf 3391845)))) (node (node (node (lf 92919001325701) (lf 1143997877564981272) (lf 6272586616372495335436) (lf 92919001325701)) (node (lf 792726454291169416) (lf 963853888912834584) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898653840) (lf 1053965469382164576) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856716849) (lf 1117012562409111624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 119856096297012) (lf 891794096388620308) (lf 14026940553)) (node (lf 105015642841255) (lf 11274649628) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 116560447045684) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 8855419056655101018196) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 981901276328181844) (lf 8781415882289246978086) (lf 18143619751945)) (node (lf 125908377182403) (lf 123151745351708) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 1117015860944044084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309881) (lf 9150612004428334268512) (lf 3309881) (lf 3309881))) (node (node (lf 10625473221738958618640) (lf 954846689523630104) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129207314784459) (lf 125355600674860) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 1144037462869262432) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 7305604282303086018568) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 720650714149552136) (lf 155653)) (node (lf 10625756950164750401552) (lf 1035911484024258584) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8634058124478226456714) (lf 11274879028) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282196226605860044900) (lf 1144040761404145766) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 756688309476966532) (lf 12214951964) (lf 6272613637970259607564) (lf 756688309476966532)) (node (lf 58827831877675) (lf 954846689523990552) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1080989266169692260) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792259289136) (lf 1117015860944044104) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1204243) (lf 128649974415367) (lf 972858890352525332) (lf 1204243)) (node (lf 135802505322647) (lf 112161460944924) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 126456051843124) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 8634085149367948017748) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1035944469373550603) (lf 91266445197350) (lf 48930482233353)) (node (lf 1026937276964839618) (lf 136347495497756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709555343520) (lf 1117018059967332404) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162431) (lf 8855491120846208843872) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8781415865796572561416) (lf 1335431)) (node (lf 11476983971) (lf 1053934681982844952) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 123157517500512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207851638955) (lf 1144030862041055290) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112159850864778) (lf 136348502523932) (lf 8781541968785162420236) (lf 112159850864778)) (node (lf 3288719399) (lf 8855355973274968883224) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 128649974415404) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 8265096220299510841420) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 126456051843083) (lf 7674728322658879438870) (lf 29139004497941)) (node (lf 1414164371814629402) (lf 125351036813340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570648) (lf 125351037042740) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277079) (lf 9150666041026793046100) (lf 3277079) (lf 3277079))) (node (node (lf 972865490711117960) (lf 1035947767908483079) (lf 96764003336240) (lf 972865490711117960)) (node (lf 127007486173379) (lf 1035944469373550620) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442819) (lf 112162400469064) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 9372063008604333998182) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000343173) (lf 92369178386456) (lf 7969930263337716285448) (lf 10000343173)) (node (lf 125355399856260) (lf 100065759100952) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 126455112319048) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 963882476215304264) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 128654135877738) (lf 7305604288900155785236) (lf 1302667)) (node (lf 12819226791) (lf 8855401009271242670104) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 1008918473160097836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 9150566957436944203852) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256524826167014998022) (lf 112159514787912) (lf 891797395594592282) (lf 10256524826167014998022)) (node (lf 1564833) (lf 131948911951900) (lf 1564833) (lf 1564833)) (node (lf 794709) (lf 981901273039798324) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 9150611998930776129622) (lf 3211559) (lf 3211559))) (node (node (lf 1946378261) (lf 1144037459983581280) (lf 8781587036667273412678) (lf 1946378261)) (node (lf 48933166964745) (lf 1080983764853276700) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 1080976072969683020) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 5903624711100845686792) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 1008889885857349643) (lf 7305577262904345001996) (lf 1368199)) (node (lf 6715398561535624495238) (lf 954863186761908248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085573325) (lf 1117009267095699540) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 1144030862041055304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 126453166161964) (lf 738671709728833556) (lf 3288473609)) (node (lf 16174686377) (lf 9150611964845915668504) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 1080987063388209196) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 9372026965513663807564) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026202252887867526) (lf 136348502523976) (lf 8781415881189735350308) (lf 7896026202252887867526)) (node (lf 15235375299) (lf 116553870163996) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424395685918) (lf 1008926169741606964) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 9150612001129799385178) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 99135754527527676485861384) (lf 1117019159478976540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365720846534) (lf 1008926175513018458) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359079) (lf 7305586267904576503816) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 6272640657369000624136) (lf 286731)) (node (lf 10805780625) (lf 92369177640984) (lf 10805780625) (lf 10805780625)) (node (lf 44535388921925) (lf 123156577386548) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860028488) (lf 1117024661198012528) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 221195) (lf 116557292929052) (lf 7010501415318493364236) (lf 221195)) (node (lf 95668988559498) (lf 1026904284635660312) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 1117019162700349542) (lf 14430134467) (lf 14430134467)) (node (lf 132507124760752) (lf 1117018059967332424) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 136348502523956) (lf 7305631311597431685142) (lf 10134659219)) (node (lf 1107989974220161174) (lf 125355600674844) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 139650191573044) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 8486529211176512684116) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 1144030862913814612) (lf 855777393997496362) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 981896874993221660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 1117019159478976564) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 9372026976508780085344) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7674728314962298044424) (lf 1335443)) (node (lf 15235113123) (lf 100065759035416) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 131953610522736) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 1080983764853276730) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385041) (lf 11275427884) (lf 1071933684510949388) (lf 385041)) (node (lf 4228243499) (lf 8043735262827291246616) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 116560447045676) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523817079) (lf 8855392030659290234956) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 136351656763512) (lf 891795196571336726) (lf 83418980732527781374738436)) (node (lf 69823216705583) (lf 139646432804892) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107521051) (lf 136347495497780) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 8412697199984778100822) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 1117012563415990362) (lf 936853183077679166) (lf 85232590831888008332066826)) (node (lf 1035941177349128326) (lf 1144030862041055260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139018789) (lf 125356540198984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 5460866824533992112136) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 83571943833624) (lf 972852293282758664) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 954846689523826712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 139649252048968) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 1053954470104891464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 136350717239416) (lf 6051252713483388846100) (lf 1433735)) (node (lf 1450033) (lf 8412697165899917639704) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1008922871206674476) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372063017957162926262) (lf 8634085144969901506636) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777031044682629126) (lf 119856096297032) (lf 1071941381092343834) (lf 10256777031044682629126)) (node (lf 1597507) (lf 12214403100) (lf 1597507) (lf 1597507)) (node (lf 696349) (lf 1053958868151468084) (lf 696349) (lf 696349)) (node (lf 3326247) (lf 9371981935014948159574) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 1080989264223535204) (lf 1071965570348073030) (lf 1946329101)) (node (lf 44535120437257) (lf 1035951066443415580) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1008922876978135124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 7305577260705321746440) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852274697) (lf 1035911484024225803) (lf 666609716973174796) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 1026920780799967256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556881) (lf 1144031964371599446) (lf 123709085556881) (lf 123709085556881)) (node (lf 8855513644349823500462) (lf 1035945568885194824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 9060171828) (lf 7305703368091958116372) (lf 5436219409)) (node (lf 1466419) (lf 9150620972045170425880) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1117019159478976556) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243271870) (lf 8634040113371674230868) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143619768341) (lf 981896878281670732) (lf 882795693897973796) (lf 18143619768341)) (node (lf 55530505183301) (lf 128649974464540) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338081) (lf 1080983764853276724) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 9150639022727563657306) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 92369177509912) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 1144042956669141020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 1117012566570106970) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506535) (lf 675614717204676616) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 7969741112153366380552) (lf 548899)) (node (lf 1335331) (lf 92369177870360) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 131952670539828) (lf 5167996941) (lf 5167996941)) (node (lf 1630363545429098570) (lf 136347495497786) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 123151744991239) (lf 7453250294686092181516) (lf 1269899)) (node (lf 26941055131685) (lf 1143997876692123672) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 1144050656069271672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 1144040757645852744) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 12214919240) (lf 6272631657866327261206) (lf 10403111059)) (node (lf 8120606745) (lf 3490021404) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043033) (lf 128649974464564) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 9371972926716181774420) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 1026938372113596502) (lf 891806191687614506) (lf 88520954912905)) (node (lf 56630687899719) (lf 1053954470104891420) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024035) (lf 1144042956669141044) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 9371981942711529554020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3408255) (lf 7674737322161552801800) (lf 1089541)) (node (lf 55528894275589) (lf 963853888912719896) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449747535) (lf 128654135607354) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 1117018059967332410) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647199) (lf 11275427898) (lf 7453160227091591118868) (lf 647199)) (node (lf 7449600047) (lf 8634031073187070640152) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 136351656640556) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 8265105227498765598796) (lf 8523800663) (lf 8523800663))) (node (node (lf 954846693886673028) (lf 123154362794042) (lf 1071939182069088278) (lf 954846693886673028)) (node (lf 11732696719070832476190) (lf 112155286732828) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14698561690) (lf 981896874993221684) (lf 14698561690) (lf 14698561690)) (node (lf 3178785) (lf 9371927891819419615318) (lf 3178785) (lf 3178785))) (node (node (lf 86871821664394) (lf 1144034161448697946) (lf 891820485338775620) (lf 86871821664394)) (node (lf 44535120453701) (lf 1053959967663112220) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727093284) (lf 136351656640584) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342667) (lf 6051162634893771505672) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 83571943997464) (lf 5682263784414951669772) (lf 13221798021)) (node (lf 96218610196643) (lf 1026904284635496472) (lf 96218610196643) (lf 96218610196643)) (node (lf 62127843418185) (lf 1035940075756372044) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 963886874261880904) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 3490021387) (lf 7969714097152671875092) (lf 1695919)) (node (lf 1369155862660497452) (lf 8412724187497681911832) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 972895731106496662) (lf 1080980466318344236) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712122584) (lf 8855464088253328293964) (lf 16712122584) (lf 16712122584))) (node (node (lf 100615985504407) (lf 123154631229512) (lf 8781415878990712094752) (lf 100615985504407)) (node (lf 13356277955) (lf 119858981978140) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 981902372551442484) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 9372062999808240975958) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 1053968765970890854) (lf 972891875701358672) (lf 2214846487)) (node (lf 57730333810761) (lf 1144037459110920220) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563297027211302) (lf 1080980471016194132) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490145) (lf 666607517949919240) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143286557491204) (lf 1116976279532273688) (lf 6272568601973985820684) (lf 9740205143286557491204)) (node (lf 97318121808009) (lf 1116992773347541016) (lf 97318121808009) (lf 97318121808009)) (node (lf 1008921229322190992) (lf 1144034163394855002) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1974385) (lf 1008926169741606984) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 116557561364532) (lf 7969876226739257507860) (lf 14026940557)) (node (lf 100067571941522) (lf 9150666008041444212760) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 12214288436) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 8265123246295321624660) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 1080976070084001868) (lf 90166933569572) (lf 1677910025)) (node (lf 97926681115941660810297348) (lf 116553870278684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510223393) (lf 1035951066443415604) (lf 6510223393) (lf 6510223393)) (node (lf 3211577) (lf 8486529217773582450784) (lf 3211577) (lf 3211577))) (node (node (lf 1318945) (lf 83566776254488) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 11274715180) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498697) (lf 1053965470321688672) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342697) (lf 6125012661583527231496) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7305676339897124077576) (lf 1204357)) (node (lf 11208532131) (lf 981877087944785944) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 112162401222732) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164155175485482) (lf 1008922871206674490) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 42334217805837) (lf 126450682527755) (lf 7674638245168773726220) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 8265060162915189489688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704818709) (lf 117653515960364) (lf 5704818709) (lf 5704818709)) (node (lf 2023651) (lf 1117024657037197384) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 119858982346842) (lf 747680008495218710) (lf 14161240211)) (node (lf 171531867422744) (lf 112155286667292) (lf 171531867422744) (lf 171531867422744)) (node (lf 136904298930329) (lf 116553870278708) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227925) (lf 9371981933915436531796) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 1144031962157006934) (lf 972870984309342250) (lf 720660063086346376)) (node (lf 98531217821732469624815622) (lf 963886874261880860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789603) (lf 116560447045690) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 9372026978707803340900) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 136348770959367) (lf 8781541966586139164680) (lf 4630585349)) (node (lf 92370051022980) (lf 1053925882802307096) (lf 92370051022980) (lf 92370051022980)) (node (lf 6375989319) (lf 117659019165768) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 1117024657037197370) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 123156577738848) (lf 675621314945531924) (lf 1187975)) (node (lf 16040468655) (lf 8043744270026546003992) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 117653516124204) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130775) (lf 8265123241897275113548) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558434312324) (lf 131950724382778) (lf 7305631313796454940698) (lf 116558434312324)) (node (lf 17114325167) (lf 123151745187868) (lf 17114325167) (lf 17114325167)) (node (lf 794715) (lf 1053954470104891444) (lf 794715) (lf 794715)) (node (lf 3293473) (lf 9150593984532266614870) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236565) (lf 1080987064931844192) (lf 909835983359918150) (lf 18143888236565)) (node (lf 48933703852103) (lf 1008926169741606940) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 1008918478931624012) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244369) (lf 630578720930889736) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 963853892469833752) (lf 6272559594774731063308) (lf 319495)) (node (lf 127005338443943) (lf 1143997876691959832) (lf 127005338443943) (lf 127005338443943)) (node (lf 101553310987325458780586000) (lf 981901278274338900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411994831) (lf 1035944469373550664) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 9328721964) (lf 6493992585651732906004) (lf 2214731789)) (node (lf 11879702697) (lf 9371954879332323426328) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 1008926169741606956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040024) (lf 9371981929517390020684) (lf 2040024) (lf 2040024))) (node (node (lf 118209782145171) (lf 126453166161992) (lf 909815092638990368) (lf 118209782145171)) (node (lf 13624729795) (lf 128655075131420) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418639) (lf 1053959967663112244) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 8855446081551400173658) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 1071975465952804952) (lf 4228112411)) (node (lf 99135754527527676485877828) (lf 1117018059967332380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941383) (lf 1008923976489762902) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 6124994647185017716744) (lf 3424613) (lf 3424613)))) (node (node (node (lf 92919001391241) (lf 11275395100) (lf 7231817308207136849932) (lf 92919001391241)) (node (lf 92919873962120) (lf 1008889885857628184) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 1080987067146436704) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 1144034160575987784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 123154362794036) (lf 891794097059708948) (lf 11879587985)) (node (lf 105015642841239) (lf 11274715164) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 117659958689844) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 9150566961834990714964) (lf 3350935) (lf 3350935))) (node (node (lf 2214797333) (lf 1008922871206674439) (lf 855775195645329446) (lf 2214797333)) (node (lf 125908377247941) (lf 125351037042716) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101264080) (lf 1144037459110920244) (lf 15101264080) (lf 15101264080)) (node (lf 3359035) (lf 9371972933313251541088) (lf 3359035) (lf 3359035))) (node (node (lf 87046200935750735069642768) (lf 963853888912588824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314800843) (lf 136350717116460) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 1035953270835429476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457387) (lf 7453178234893030866952) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 6272631650169745866760) (lf 286725)) (node (lf 10805829785) (lf 1053925882802176024) (lf 10805829785) (lf 10805829785)) (node (lf 8634058123378647646346) (lf 112161460944948) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282160193960349040712) (lf 1080992565644099690) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 756688309946753158) (lf 9060286492) (lf 7231844329804901122060) (lf 756688309946753158)) (node (lf 90067113590792198824411146) (lf 963853888912949272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 1117018063188721764) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 1144037459110920264) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 128651921014836) (lf 8781623037976501747732) (lf 1543675923)) (node (lf 135801968320663) (lf 116559507521564) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 128655075131444) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 8855446078252865290324) (lf 3260681) (lf 3260681))) (node (node (lf 5972959257) (lf 1080980468130512980) (lf 1071947978162110502) (lf 5972959257)) (node (lf 954875284410613892) (lf 139646433034268) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709555343520) (lf 1144039658134208564) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211583) (lf 9150639026026098540640) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204363) (lf 3473785) (lf 7453277314084833198088) (lf 1204363)) (node (lf 12013854883) (lf 1080956279747117080) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 125356540756068) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139978) (lf 1008923970718318650) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112159649513604) (lf 136348770959388) (lf 972854491634925580) (lf 112159649513604)) (node (lf 4228259887) (lf 9150503878454858579992) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 131948911951916) (lf 118761551708356) (lf 118761551708356)) (node (lf 1728691) (lf 8412670172889455689804) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 126456052146278) (lf 882787997316579350) (lf 46731190542357)) (node (lf 1414164371814563866) (lf 128649974349852) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454554264) (lf 126450682888244) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 9372026969911710318676) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1071953475720249392) (lf 1269787)) (node (lf 127008023044291) (lf 1053958868151468060) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 116560447045704) (lf 15772442787) (lf 15772442787)) (node (lf 3424585) (lf 9150666053121420951658) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074084997) (lf 92369178419224) (lf 936823495592640520) (lf 11074084997)) (node (lf 125355601207428) (lf 83566776451096) (lf 125355601207428) (lf 125355601207428)) (node (lf 16040730831) (lf 128654135607368) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 981896874993221704) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 131952670539783) (lf 7969687075554907602964) (lf 1433739)) (node (lf 16040452263) (lf 9150548914451132366872) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 1117004865827602476) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 9371927886321861476428) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 116557292929096) (lf 8781541976481743814682) (lf 84023517438318590189256710)) (node (lf 12819243169) (lf 136347495333916) (lf 12819243169) (lf 12819243169)) (node (lf 794701) (lf 1008922871206674484) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 9371972927815693402198) (lf 3227943) (lf 3227943))) (node (node (lf 1946378253) (lf 1035953265466703883) (lf 972886377472131142) (lf 1946378253)) (node (lf 57729259986953) (lf 1117012562409111580) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 1117004869988712524) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 6272559592575707807752) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1630343) (lf 1008889888743620632) (lf 7453151215494289850380) (lf 1630343)) (node (lf 8486285992611741450374) (lf 963870386016665624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132505178595533) (lf 1144030864859971668) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452463) (lf 981902372551442504) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 131950724382764) (lf 7305676346494193844244) (lf 5435957257)) (node (lf 132503030800529) (lf 9371972893730832941080) (lf 132503030800529) (lf 132503030800529)) (node (lf 48934106603545) (lf 1117015860944044076) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 8043744303011894837332) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026205551489900678) (lf 136348770959432) (lf 7010555471708161441828) (lf 7896026205551489900678)) (node (lf 8338874188302428700867) (lf 119852807700508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658223678075989245982) (lf 1026940568519524404) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326257) (lf 9371972930014716657754) (lf 3326257) (lf 3326257))) (node (node (lf 10805829787) (lf 1117024658312331376) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 1144040757645852700) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 1026940574022533210) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408231) (lf 7453160220494521352200) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 7231871349203642138632) (lf 548875)) (node (lf 15100813465) (lf 92369177706520) (lf 15100813465) (lf 15100813465)) (node (lf 5436448843) (lf 125355600674868) (lf 5436448843) (lf 5436448843)) (node (lf 1925227) (lf 1144050657008795768) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 116557561364508) (lf 7231862344203410636812) (lf 352267)) (node (lf 1053937981793255562) (lf 1035911484024619032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 1144040760464621670) (lf 14430134419) (lf 14430134419)) (node (lf 132507124760752) (lf 1053968763756265544) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 136348770959412) (lf 7969714098252183502870) (lf 10403094675)) (node (lf 1107986125593821334) (lf 126455112319004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 4832313396) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 8634103163766457532500) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929289) (lf 981902375571374166) (lf 882798992432857130) (lf 88520954929289)) (node (lf 1026937276964839556) (lf 1008918473160097820) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6778806339) (lf 1144040757645852724) (lf 6778806339) (lf 6778806339)) (node (lf 3326271) (lf 9372063005305799114848) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597587) (lf 3416479) (lf 882780300064096264) (lf 1597587)) (node (lf 1351717) (lf 83567715909656) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 136351657033848) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 1117012562409111610) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647185) (lf 11275395124) (lf 5903633724897170210836) (lf 647185)) (node (lf 7449468971) (lf 8265096191712208519192) (lf 7449468971) (lf 7449468971)) (node (lf 118761551593620) (lf 123157516910636) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147495) (lf 9150539935839179931724) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 136351656796280) (lf 936831192845123606) (lf 117108257235091)) (node (lf 1432179320012783646) (lf 12214239260) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52232909840411) (lf 139646433034292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 8486484176279750525014) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 1117012563684425818) (lf 972881979425620030) (lf 85232590957989897477251082)) (node (lf 1035945575395639430) (lf 981902372551442460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603338648727339076) (lf 126456051843144) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 5534653800828964536328) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 83572212269080) (lf 74773770780680) (lf 13221601413)) (node (lf 1324114368157466630) (lf 963853888912785432) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1712209) (lf 954875282463555660) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 1080976068271767624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 136350717272184) (lf 6272613642368306118676) (lf 1695879)) (node (lf 62125695688749) (lf 8486484142194890063896) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1026937269984591916) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 8855446073854818779212) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 123151745351687) (lf 738678306798600224) (lf 87421443301523)) (node (lf 4765294659) (lf 112162400469020) (lf 4765294659) (lf 4765294659)) (node (lf 630813) (lf 1080980466318344244) (lf 630813) (lf 630813)) (node (lf 3162411) (lf 9150639020528540401750) (lf 3162411) (lf 3162411))) (node (node (lf 10477894764999764770828) (lf 1117018061242564708) (lf 1071965570348154950) (lf 10477894764999764770828)) (node (lf 57730333745221) (lf 1053965465221333020) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1026937275487649876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293535) (lf 7453151213295266594824) (lf 3293535) (lf 3293535)))) (node (node (node (lf 9739988966106397196292) (lf 1035911486507892760) (lf 666609717644263436) (lf 9739988966106397196292)) (node (lf 97318121824421) (lf 1035927980054724632) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178579089) (lf 1008926174573494362) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762365821102) (lf 1053959967663112264) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731940489) (lf 9328607284) (lf 7969786154746709934100) (lf 9731940489)) (node (lf 3959857203) (lf 9371981900930087698456) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 1117021358502264876) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114775742) (lf 8855401042256591503444) (lf 17114775742) (lf 17114775742))) (node (node (lf 1677910037) (lf 1008918476045942860) (lf 891802893152731172) (lf 1677910037)) (node (lf 55531042054213) (lf 136347495383068) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 1117012562409111604) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 9150666044325327929434) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 83565836730392) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 1117024657037197340) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 1144034164334379098) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178857) (lf 675614717875765256) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 747672311242735624) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 918826693161484312) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 136350717116468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 954875276826345530) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 123151744991243) (lf 765688909446594572) (lf 1400971)) (node (lf 26941055131661) (lf 7822338305145354944536) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 4832264236) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 1080992560946430024) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 116560447463508) (lf 6493992586751244533782) (lf 12013723795)) (node (lf 20938391576) (lf 12214173724) (lf 20938391576) (lf 20938391576)) (node (lf 136904298930389) (lf 131948912001076) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 8634112170965712289876) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394325) (lf 1035945568885194763) (lf 8781541985277836836906) (lf 119307817394325)) (node (lf 56630687883331) (lf 1080976068271767580) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 1117024657037197364) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 8855491123045232099428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3441023) (lf 7969885227341442498568) (lf 872488965)) (node (lf 10773348923200854310916) (lf 981868287690637336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 136350717116474) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 1080990361923141690) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647215) (lf 11275395144) (lf 7674521155976508391444) (lf 647215)) (node (lf 11879702699) (lf 8855392002071987912728) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 116553870164012) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8486466156383682871372) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558434312338) (lf 126450682773515) (lf 6051252716781923729434) (lf 116558434312338)) (node (lf 12819292335) (lf 116553870114844) (lf 12819292335) (lf 12819292335)) (node (lf 14698496154) (lf 1008918473160097844) (lf 14698496154) (lf 14698496154)) (node (lf 3211553) (lf 8412724221582542372950) (lf 3211553) (lf 3211553))) (node (node (lf 119857371897994) (lf 1026943869671735392) (lf 909834883848290372) (lf 119857371897994)) (node (lf 48933166964805) (lf 1080981565829988380) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 954875283403079756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 6272523563778688778248) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 5903624713299868942348) (lf 1105927)) (node (lf 100616656707747) (lf 1035911484024455192) (lf 100616656707747) (lf 100616656707747)) (node (lf 62128917192781) (lf 1117004869049188428) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 981901273039798344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600842271574581133446) (lf 9328558124) (lf 720657311219318804) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 8634085116382599184408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108004270019068054) (lf 1117009263874179116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2040054) (lf 9150611993433217990732) (lf 2040054) (lf 2040054))) (node (node (lf 118208171548823) (lf 125353654517832) (lf 7969885240535582031904) (lf 118208171548823)) (node (lf 13624713411) (lf 123157516910620) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 1008923970718318644) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440941) (lf 8412724223781565628506) (lf 3440941) (lf 3440941))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 114356189380688) (lf 4228128799)) (node (lf 48933703852041) (lf 1035953265466703900) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 1117009268035223636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 666607518621007880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 1116976279800709144) (lf 6493929530858903093260) (lf 9740205143287027277830)) (node (lf 792726454291169416) (lf 1144014371111813144) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080978823360118928) (lf 1026943871617892448) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856913489) (lf 1035947767908483144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715081) (lf 117656804573236) (lf 7453376399873705295892) (lf 10805715081)) (node (lf 3557072917) (lf 9372026936926361485336) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 12214403124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8412697198885266473044) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 1117004867103031372) (lf 1071946878650482724) (lf 48929945346057)) (node (lf 117111747289283) (lf 117653516124188) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1053965465221333044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227961) (lf 8634103170363527299168) (lf 3227961) (lf 3227961))) (node (node (lf 18143888220177) (lf 83567715778584) (lf 18143888220177) (lf 18143888220177)) (node (lf 120410282221763) (lf 116559507521580) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 1080987068085960800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 6272586614173472079880) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7453250292487068925960) (lf 1335429)) (node (lf 11476967587) (lf 1008898685709058072) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 116560447733844) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 1053958868151468090) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 126453166161948) (lf 792710507210866700) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 8412634115505134338072) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307530437) (lf 119852807651372) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 1144046255204073544) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 119858982379610) (lf 6494019608349008805910) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 116553870049308) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454570708) (lf 117653516124212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162391) (lf 8855491114249139077204) (lf 3162391) (lf 3162391))) (node (node (lf 972865490711134356) (lf 1144031961552699403) (lf 1071950177185366058) (lf 972865490711134356)) (node (lf 98531217821735768226848774) (lf 981901273039798300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772475619) (lf 123157516910650) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 9372063007504822370404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 83564762955783) (lf 7674755336560062316552) (lf 1409392645)) (node (lf 125355601207458) (lf 1080947480969183256) (lf 125355601207458) (lf 125355601207458)) (node (lf 7449731143) (lf 119858042454088) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324303) (lf 1144046255204073530) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 125355600994404) (lf 6051225691885624573972) (lf 1302673)) (node (lf 11745452199) (lf 8265105198911463276568) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 128649974579244) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8486484170782192386124) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 136348502523962) (lf 7969714100451206758426) (lf 1237015)) (node (lf 17114325151) (lf 125351036878876) (lf 17114325151) (lf 17114325151)) (node (lf 745557) (lf 1080976068271767604) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 9371954913417183887446) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 7969930297422576746566) (lf 18143888236557)) (node (lf 57729796874311) (lf 1026940568519524380) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909249589412) (lf 1026932877441138764) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293521) (lf 630578721601978376) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 6493920523659648335884) (lf 581639)) (node (lf 127005875314855) (lf 100065759150104) (lf 127005875314855) (lf 127005875314855)) (node (lf 101553901283135817486237712) (lf 1008922876038611028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994799) (lf 1053958868151468104) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 116553870049287) (lf 7010501419716539875348) (lf 3288473613)) (node (lf 132503030849705) (lf 8486529178191163850776) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 1035947767908483116) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8855491109851092566092) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 128652189450312) (lf 972865487422292000) (lf 118209782210711)) (node (lf 14161600707) (lf 131953610063900) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 1080981565829988404) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211569) (lf 9150593986731289870426) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1144040758250029158) (lf 130849266532446) (lf 6375596059)) (node (lf 99135754491495030974873608) (lf 1144039658134208540) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 135805726941351) (lf 1035945574254035030) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 6272568599774962565128) (lf 3457381) (lf 3457381)))) (node (node (node (lf 6198790635083801870468) (lf 9060122652) (lf 7305604284502109274124) (lf 6198790635083801870468)) (node (lf 96768366002312) (lf 1035911484024504344) (lf 96768366002312) (lf 96768366002312)) (node (lf 5839167571) (lf 1117015864165466208) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 1026943867054456904) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14027071633) (lf 125353654517812) (lf 7674755343157132083220) (lf 14027071633)) (node (lf 100617327796375) (lf 12215189532) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 119858981978164) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 9371927890719907987540) (lf 3482023) (lf 3482023))) (node (node (lf 1677893641) (lf 1008922871206674443) (lf 891803991993270310) (lf 1677893641)) (node (lf 117111747289221) (lf 126450682888220) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709555343520) (lf 1035953265466703924) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391803) (lf 8634112177562782056544) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652056) (lf 981868287690506264) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 129207314768067) (lf 139649252048940) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454227529) (lf 1117018064128245860) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539307) (lf 693629115714191368) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 6493992579054663139336) (lf 548869)) (node (lf 123705863954585) (lf 1116976278524887064) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634058124478159274122) (lf 116559507521588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757368004680) (lf 1117021362663129194) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 9328721948) (lf 7305631306099873546252) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 981868287690866712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1144039660952993892) (lf 14295916691) (lf 14295916691)) (node (lf 16175186128) (lf 1035953265466703944) (lf 16175186128) (lf 16175186128))) (node (node (lf 1812111379) (lf 128649974415371) (lf 81370840547348) (lf 1812111379)) (node (lf 855784546461073558) (lf 119858042454044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048137830297584074776) (lf 131953610063924) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293449) (lf 9150593983432754987092) (lf 3293449) (lf 3293449))) (node (node (lf 5972893705) (lf 1117009265149542484) (lf 792726999885283370) (lf 5972893705)) (node (lf 1026932878448541828) (lf 954875276826345500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 1053968763756265524) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 9371999954911015813216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3506553) (lf 855758702970912776) (lf 1335435)) (node (lf 15235080355) (lf 1116985076766146584) (lf 15235080355) (lf 15235080355)) (node (lf 112713499443340) (lf 126456052383846) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139946) (lf 1117010363385823290) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 139275) (lf 139647037456412) (lf 972854492306014220) (lf 139275)) (node (lf 7449485359) (lf 9371864807339775852568) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 136347495333932) (lf 118761551708308) (lf 118761551708308)) (node (lf 135255098540210) (lf 8486457149184428113996) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 128655075369066) (lf 7969885235038023893014) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 131948911886364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 128649974579252) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 9372062998708729348180) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 891817186803892286) (lf 50031738724379)) (node (lf 127008023109831) (lf 1080980466318344220) (lf 127008023109831) (lf 127008023109831)) (node (lf 8634112179769926238370) (lf 117659958689864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 9372063010803357253738) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 83565836697607) (lf 936823496263729160) (lf 13221568645)) (node (lf 1368103) (lf 83567715975192) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 131952670539848) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 1008918473160097864) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 131952670539787) (lf 693635713455046676) (lf 1695883)) (node (lf 16040583343) (lf 9371909843336049639448) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748119) (lf 963886874261880876) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 8412724216084984234060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777027746147745798) (lf 116557561364552) (lf 972862188216320026) (lf 10256777027746147745798)) (node (lf 1450145) (lf 139646432870428) (lf 1450145) (lf 1450145)) (node (lf 794653) (lf 1026937269984591924) (lf 794653) (lf 794653)) (node (lf 3260711) (lf 8634112172065223917654) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1035953267949748324) (lf 972886378143219782) (lf 18143888187405)) (node (lf 48933703852101) (lf 1144034160575987740) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 963886880704348244) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 7010429355525432049672) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1026904287253135384) (lf 7674512144379207122956) (lf 1122313)) (node (lf 8486322021408760414342) (lf 981884784526180376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132506252353743) (lf 1008923975550238806) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 1008923970718318664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288604689) (lf 136348770959404) (lf 7969759133148945661972) (lf 3288604689)) (node (lf 16174686353) (lf 8634112137980363456536) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 1144037459110920236) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388927) (lf 8265105231896812109908) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7896026205551422750854) (lf 139647037456456) (lf 792723701350400036) (lf 7896026205551422750854)) (node (lf 1613893) (lf 123151745237020) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1035947767908483124) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 9150621008329054142554) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 1144050653854679160) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 1080992560946429980) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071983720075411622) (lf 1035947773277290586) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424615) (lf 7674521149379438624776) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 7305658325498614562824) (lf 286739)) (node (lf 15100813457) (lf 100066833661976) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921869) (lf 126455112319028) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 116553870278714) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 117656804573212) (lf 7305649320498383061004) (lf 614411)) (node (lf 128654538793098) (lf 1080947480969412632) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569923) (lf 1117021361723605098) (lf 14698569923) (lf 14698569923)) (node (lf 16174940336) (lf 1080990361923141704) (lf 16174940336) (lf 16174940336))) (node (node (lf 12013707411) (lf 139647037456436) (lf 720658410059857942) (lf 12013707411)) (node (lf 1107989974220062870) (lf 136350717116444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 116553870164020) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 8855464092651374805076) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394327) (lf 1008923973335646294) (lf 8781532978078582079530) (lf 119307817394327)) (node (lf 1630279) (lf 1026932871938015260) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 1080992560946430004) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 8855473108646722584676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3359103) (lf 882780300735184904) (lf 1597603)) (node (lf 55528357404707) (lf 918817891967926296) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436465223) (lf 139650191917182) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 1080987063388209210) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 11275427892) (lf 6272568606372032331796) (lf 385035)) (node (lf 4228243495) (lf 8412670144302153367576) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 128655075131436) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 9371900864724097204300) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 139650191646846) (lf 972859989193064470) (lf 117108257235077)) (node (lf 11732696719070832476190) (lf 3892740124) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12765570287405265141786) (lf 954875276826345524) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 8855419057754612645974) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987719) (lf 1071961172301643838) (lf 85232590957989897410068490)) (node (lf 1035945575865442438) (lf 1008923970718318620) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603338648727339044) (lf 128655075131464) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 5682227753418909384712) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 100065759780888) (lf 1071931485487693832) (lf 11074183301)) (node (lf 1324114368627269638) (lf 981868287690702872) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62127843434569) (lf 1008918477992099916) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 1117004865827602504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 139649252155518) (lf 7231844334202947633172) (lf 1433759)) (node (lf 62125695672337) (lf 9150566928849641881624) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 1035944469373550636) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032793) (lf 9150593979034708475980) (lf 8121032793) (lf 8121032793))) (node (node (lf 100615582834835) (lf 123154362794056) (lf 747685506053357600) (lf 100615582834835)) (node (lf 5033730115) (lf 116560447045660) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1117009263874179124) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 9150666042126304673878) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 1144039659006836836) (lf 1071967769371410506) (lf 1302559)) (node (lf 48933166948361) (lf 1080987063388209180) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 1035944474742407252) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 7674512142180183867400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 1080947482513244184) (lf 8781316788803793485836) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 1053942378564239384) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 1035947772337766490) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762097385646) (lf 1117010363385823304) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715085) (lf 9060286516) (lf 7305766418486741418004) (lf 10805715085)) (node (lf 12282388643) (lf 8855491081263790243864) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 1117024657037197356) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114710206) (lf 9150548947436481200212) (lf 17114710206) (lf 17114710206))) (node (node (lf 18143619768329) (lf 1035940071326973963) (lf 936838889426518052) (lf 18143619768329)) (node (lf 55531042086981) (lf 139646432919580) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 1144034160575987764) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 9372026973210245202010) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 83566373601304) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 1144046255204073500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 1026943872557416544) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 8781325793804024987656) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 6494019600652427411464) (lf 1106053)) (node (lf 2885984291) (lf 954855490180513816) (lf 2885984291) (lf 2885984291)) (node (lf 5167947789) (lf 139649252048948) (lf 5167947789) (lf 5167947789)) (node (lf 1630363545428901930) (lf 1117004865827602490) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 123154631229468) (lf 8781415867995595816972) (lf 1663115)) (node (lf 24741897609229) (lf 7896125281440327368728) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385285) (lf 112155286732844) (lf 5973385285) (lf 5973385285)) (node (lf 811059) (lf 1117021358502264904) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 116560447496276) (lf 7305649325995941199894) (lf 14161207443)) (node (lf 171531867422744) (lf 3892674588) (lf 171531867422744) (lf 171531867422744)) (node (lf 123709622493337) (lf 139646432919604) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 8855473099850629562452) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 1117010364392734806) (lf 936842187290312746) (lf 119307280490633)) (node (lf 98530627489893313900199942) (lf 1117004865827602460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772459235) (lf 1144046255204073524) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 9150639028225121796196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 891787499318853640) (lf 1409359877)) (node (lf 125905424130211) (lf 1008889885857513496) (lf 125905424130211) (lf 125905424130211)) (node (lf 6375989323) (lf 112161460944968) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 1117019159478976570) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723245044590002182) (lf 11275427912) (lf 7969669061156398088212) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 9150539907251877609496) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 112155286896684) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 8855401037858544992332) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 126453166161978) (lf 6272613645666841002010) (lf 954846693886673028)) (node (lf 12819292319) (lf 117653515960348) (lf 12819292319) (lf 12819292319)) (node (lf 120410617757850) (lf 1026932871938015284) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 8486511197877514797142) (lf 3244321) (lf 3244321))) (node (node (lf 119857170497674) (lf 1035951068658057312) (lf 936856481612562500) (lf 119857170497674)) (node (lf 57729259987013) (lf 1117010363385823260) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781444) (lf 963882482657837132) (lf 15369781444) (lf 15369781444)) (node (lf 3178833) (lf 6493884492663606050824) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 954846693215076376) (lf 6051198665889813790732) (lf 73735)) (node (lf 127004935774371) (lf 1053925882802372632) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192777) (lf 1144026466813460556) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1008922871206674504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 12214173703) (lf 8781370836397368541204) (lf 1187857)) (node (lf 1369155862660497424) (lf 8855446045267516456984) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076770979996205891734) (lf 1144030862041055276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712122584) (lf 8855473095452583051340) (lf 16712122584) (lf 16712122584))) (node (node (lf 118209782161559) (lf 126452897726536) (lf 891800694129475616) (lf 118209782161559)) (node (lf 14161584323) (lf 125356540198940) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 1026938369496236084) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 8486511200076538052698) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 1071971067906293840) (lf 6375612447)) (node (lf 57729796874249) (lf 1053967664244621340) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 1144030865799495764) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 5682272789415183171592) (lf 3375461) (lf 3375461)))) (node (node (node (lf 92918464454789) (lf 1143997877296545816) (lf 6051225687487578062860) (lf 92918464454789)) (node (lf 96768366002340) (lf 918817891968040984) (lf 96768366002340) (lf 96768366002340)) (node (lf 1080987069898670224) (lf 1035951070872649824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856913457) (lf 1080983764853276744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 119855827861556) (lf 7969885233938512265236) (lf 11879456905)) (node (lf 1387137825643986964) (lf 9372062965723380514840) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332377) (lf 112162400469044) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 8486484175180238897236) (lf 3252619) (lf 3252619))) (node (node (lf 5972893719) (lf 963886877550231636) (lf 7453250308979743342630) (lf 5972893719)) (node (lf 125907840311491) (lf 119852807815196) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738332016672) (lf 1080987063388209204) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277113) (lf 8855464099248444571744) (lf 3277113) (lf 3277113))) (node (node (lf 53328528777233) (lf 918817891967795224) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206375243971) (lf 123156577386540) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243913) (lf 1117015865104990304) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391851) (lf 7231817306008113594376) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 765686709752250376) (lf 1597573)) (node (lf 12013838499) (lf 1026913084218572824) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 117659959361622) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 1080980466318344250) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112709673787525) (lf 128652189450268) (lf 7969876222341210996748) (lf 112709673787525)) (node (lf 1433647) (lf 8486421091800106762264) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 123151745187884) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023603) (lf 1144050653250650184) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 123157517230176) (lf 7305676347593705472022) (lf 1220629)) (node (lf 34638576050203) (lf 119852807585820) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638552) (lf 119852807815220) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211543) (lf 9150639019429028773972) (lf 3211543) (lf 3211543))) (node (node (lf 972861642219094152) (lf 1008926172627337306) (lf 7969876242132420296752) (lf 972861642219094152)) (node (lf 98531217821735768159698950) (lf 1008922871206674460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 128655075131450) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 9150639029324633423974) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 83571943637016) (lf 909801897828368392) (lf 4630814725)) (node (lf 1026913085091496068) (lf 1116976278525018136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449862223) (lf 123156577386568) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1144050653250650170) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 126455112589414) (lf 6272586620770541846548) (lf 1433745)) (node (lf 12819226795) (lf 8412679151501408124952) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 136347495497772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 8634058123372137234508) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830433718291) (lf 136348770959418) (lf 7010528444612839030810) (lf 47830433718291)) (node (lf 1144019320927797406) (lf 126450682724380) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 745549) (lf 1117004865827602484) (lf 745549) (lf 745549)) (node (lf 3227941) (lf 8486529212276024311894) (lf 3227941) (lf 3227941))) (node (node (lf 2214830107) (lf 1117015862219309152) (lf 936857580453101638) (lf 2214830107)) (node (lf 44535120453641) (lf 1035947767908483100) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369535652) (lf 1035940076695896140) (lf 15369535652) (lf 15369535652)) (node (lf 3342673) (lf 5534689829625983565832) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 1008889885857349639) (lf 7010429357724455305228) (lf 1122439)) (node (lf 127005875298467) (lf 100065759264792) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298487312) (lf 1026937274548125780) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773485263) (lf 1080980466318344264) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 125353654517804) (lf 7305649324896429572116) (lf 5435957261)) (node (lf 16174686383) (lf 8634103130781108699160) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1117012562409111596) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 9150639015030982262860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6715326495144419672198) (lf 131950455947336) (lf 1071944679627227168) (lf 6715326495144419672198)) (node (lf 15235342531) (lf 136351656640540) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 1117010363385823284) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 9371954915616207143002) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 1144040757645852683) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527523827993837576) (lf 1053968763756265500) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407143297191) (lf 1053959972763549782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 7010438362724686807048) (lf 3506533) (lf 3506533)))) (node (node (node (lf 684626317392527492) (lf 9328558108) (lf 7969687071156861091852) (lf 684626317392527492)) (node (lf 96768365985928) (lf 1116976278525132824) (lf 96768365985928) (lf 96768365985928)) (node (lf 6107619411) (lf 1144037461929738336) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138928) (lf 1035951066443415624) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14027202705) (lf 126452897726516) (lf 909808495569223700) (lf 14027202705)) (node (lf 105015642742935) (lf 11274764316) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 123157516910644) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 8412724220483030745172) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 1008922874092453972) (lf 936839988267057190) (lf 5972893717)) (node (lf 125907840311429) (lf 128649974579228) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101264032) (lf 1053967664244621364) (lf 15101264032) (lf 15101264032)) (node (lf 3473723) (lf 8855473106447699329120) (lf 3473723) (lf 3473723))) (node (node (lf 10625756950164884652048) (lf 1008889885857382424) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8043708269824413548682) (lf 12215189556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 1053968768856572006) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162479) (lf 7969714090555602108424) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p36118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a4394408180be020299cc10d006148460229210a66f079c06a5335829e0472999c21b047d4b369668288a3eb02548fa51fb808e47ea998c29901ba49ca128c05b04a14cbe07a92908e2717dc23c407f80be01fa05bc713016d01fe288807ea65b03fc995c44301a94ca602b9294a64f19e422e53258f2e1bfa986c05726194b969728200a6470d449805289a51202da990c2a924e94c7e07f9318a63b3da41c98e7aa6371e643d6c82b0f594c6604a82b501a9100e04b84028e1b015c05b870d10521bfc038800504954a8636f85648f3702dc95081448e2302dc38687111052206c37f879b00de001c1cb531785fe0cfa98ac5090709101e04b8406a627018c15b80d4a623076c045810925894c3e3188e98a61b0b5c9199274a61710b402b8351077e0e62983d307016d4c263db845ca60f1c4438180708e2f1c5c05b53058dbe0cca981c05702de0512980c60f07dd1bde02b86f6a5871c3405b5277816e1c3441492c2849749dc12552ff82e64a1240ac82d102a1a6297ec057007201b297dc31f06594be6381875ea5ef05bc07082a325094bd602b803b07a201ba979c57108c14aa60e78788a50b015c94f87cf0e920924007800525094a7e02b87070e4a4aa2944d29f049d1e2636f83308e1f200c3c446f5816e4a241004015802a02dc38786f48ea31f3c3a852f1857619c23cac81b0f291e863c787a08e5f1f3c39752ef843a08ea906c0b708c2483438652ed85761a1a0fcd2c703f14bae10d823aa5d304240a14285863e0a12407c063101d4b9e04682848efb20b43be52e5a5461cda971c4dd0afd4b8602f804301ee020295bc09101e24ada96fc20d0b091be637c87be95672acc091812717492ace559812914094b7615b8262901f0adc40747c7905a1f1a410c82310411c5638a80b6a5b7097418446e58d66154c37252d983da0cfa96bca6f25ab0c4c68252d381de4a62417c831105e494a968c18d01054b3e22280d48e8303b43a0526d817a030c93652cd816e1c3c3a7474d90521d32965c2190b920942964c81b0e894b1e39b870390361c0a95ec05b25794b1602c80b72542052a961c75b05ad1dee418877aa583034419f52bf8e9e1d7416a52bd806e01b2385c82b0e154aee93882d4a57347a43eb527f8d3249fc3eb52b780960282957c82b0e9d4a7e94f8744a537016c95747418122010405046fb8c662f9237cc0b70df61c5a379c7410e921bcc37c86ff0f3e4a6a95ac711016d1bde05b870d0e221bcc37b86ff0f364a6e94d8070a567206c3cd52b18e921f3c3cf52af8432092a956c351097a0e7a0c9c04303254aae02c80e302e61c8605b870d0e221bcc37b86ff0e424aa6036800302851d76415875ca54f025c22080d4a54b4a8405b529da53a02da951c81b0e414a86390929f90361c4294ec7132452050a3b1c6f90ec54a6e0038398a5330244936471d90521c7294bc059007203840b7929580da49be05b926f0dfd1cb6401872ca5034a043a0529383b2050a948c05f00fd4a3e414874080fb017c03e472b90561caa3cbc8290f2d4a3605b872b0e1f20ac387528b83f202dc944d26f0e6506d604981b4a50f042c0af47238e46200c3a35285828601b4941c71d250320a437f47198e6a20ac38c527f9062204a122c095048949f637c8748a4f70b0c186527990661fde41687f6a4ef1d2405b86f90e29091615f828e847b08f400e82448373024c0dc5275843209220dcc113037149ce1689271816e1d6c937c8290e1949b602480a0901f086c131408380be020a37ec6fd101d49ae35586e323d747ac3685269803e00bc11d5267808e47fa932c44d0841498e04981b8a4c31a3c2228670a4bf142c36b525d844a089c353525b871e161c2f6525980f6068292bc1570619495635685f90da1494e35586e48ed320b43b452518d6a0e4c25f524f85de00c2926c6bd0dad492e9128030a38718d41c991c2902f205c34c524988da1a32923c6b90da91f0641887c08ed7208c3b5524585ce0b7c06a5243857e0a2a920c2bd051948fe1bd842090130fe421044798dc219f44178831101111c623880c108f1467e00d802d0709427e84f8299233d48f610e828aa477017c07b827300f948261ad9208a473025c223835b080d48de0858130a08748dc82183bd206948de9179047078240ca91ac2d524671d04414875a8f0720a43c1523181820344108522f87a60eec81c522d80ca0eac36283a88327017c07a819300fd48ae3ce922990061c8a913c0c7019a00c2912c21f04421a9a269c6c509a6019422383aaa447019422383a8a42f017c07e9216a4430444249521f8d361a8426a521da20242e425b90f8a43703d40f3818d0421486607a805f242f066403f47c990521f2290ac6b70dad484e35c86d6a423017c07b82730101483e3cb920d90521eda905c2bb0cdd482604b844707fd136626c869d09a5481e26a84d30d8a48128fcc09706aa47e2902c443240701941a983aaa403110c23b51ff80be03e404051fd80be110c1d551fb80be03e403f51f9883611041ff51f788860ea28fac2c1051d47ce111828aa3e3207c3ecc82d0fb147be352869d04ba0c328f6c5df23c547ae40e91e9906220ba8f3c51b0dad479624284870061478e11182bd04d5369e8f18da709fe376a8f1c4e909da36a28f0c45308ae3b3a8efc39307b5) (ReplayFast.packedGroup 6 0x501e2cd80308f731e4c3dc54058b3616640185403890614c2a00c1ed03654fbe2378580926b195c06a4923a7de26e449186ed126a0d0c2c04935913624d49f789b908d215344b74935926a4fec4d393f327f34fdc4b753f387f214d49f98530926b4fe449a869d27ff14c49fec9a727f7150444d493593a2023c04686ed0dd218bc30b87fd0f0224d29fcc9230dda1ba422482c70cd54fde2a6889aa7eb0d9c21053f38d3a1bb49f8c1ed27654fbe2a3889aa7db165c2dc493581160234194832512694fae1768326a7d3023c04693e4a7cf20843fc49238d86248a9f2c58b0c314b6615f92d8a7c7016c3cf92b324fa4ad49f0c00b04a14f7e04784390fa94f7604880ef01a94f6e00d823aa7b317343f4869886670c7c19953d78806101c1aa8428a137039406c80e321354f561a883c527a70e649e8d32500e14f3e02c84bd102e48ac0a553cd8076038c1e88070a797167431253c980760ee41cc93c7a64a01ba9e2c2bb0d0a1114335534382264d0a9e1c1eb022606ca9e0c59d0cd94efe33a85c30c7d4ef60ef8142a777122429853b9821a4ede0f281b2a76b0f4c3678608a76706cc0da811b0a614afe1498217257d4ec617480d308e94ebe25a814aa75b12bc2b153478b4a4d1a2edc5d50bb61a9a1afc35f06ba1a9a9d5c7a1072d4b3604682ab063e4b329d4d28104a14ba6974872304914e9e99d8384a74b110c1d553a3890212929d0c6550dd14e7e34d86d4a73b112c1d5539b81e24a629ccc06103de03529cbd28f26414e5636086eca7271c243df8460a07b1a1481e5391803202029c7c5970b6d4cde0309336a71b034c239538b8cde19b49c4c59d0c554e1e07b9290a70b192c06a53838216059a9c0c05307094d260f7806126914dfe2e083aaa6fb058401683a8a6f71c2c39a5379808a02020fcc035037a07e29bbc25100260e629bac35307514dce18182fb0d4d4dc615185c50cee18fa9b7c5970c554db62ce85e8a6d71c8c12752c7a58e07ea9b4c35307094d9e0178386a6cb1f5438b86ff0f4201c40038396a46b0a8c2e28677246a09421b9c2510e861d2c3c987a10fe60dcc1cd84e30c0d4d8e25e814aa6131f549845361858e19ba9afc76305ad4d7631585970b4a090a9adc35307614d669128242a6af1c0c03852038896480a9aac34d07314d4e16393518896035295fc2a1257e0a1a9a7d3210e464a4a9a6c17d00d94d2e022932ea68b4a0c036533b86b20d5c353533180da4a0c949532d8d821ba2991c53f03554c4607e8472a61b0114948530382de4a4a980c0f301410c3e0259344860f0c1c34f830ea5ef093c9588398a5e71b3c18c52cb81124cc2961c05b04954a2602d9288a55b010c94852a185464c32379c05d0de54a5e0e9929689a7134c26a522f80b64cea142c08d050920c621892f2905b0a9416b482b811e4c02414c08f2645208e21f92a090370abc988481980ba4b2a40bc4372559204e032932c9023074c981480783a64bda402c3d5245d01c602b807080db015c036407380ae01ca037c05700dd01d602b80748493016c1244287811a0a1a0d5c08b035506be04581ae873701741cd439980ba0e621f5c08f07d50e5e02e8396873f01741cf439d80ba0e720d6c08b0359093602d824c849f016c127414b80b2052a0a2c0590289051e02c8146829301640a4414380b2050a1f4c08f07d10fb604783ec813b022404e4289811a0a221f7c08f07dd1ffe41188168fcf208c3f347a590461e923edc8230fb51ed641687b48ea720b43a94731905a1cc23f7c81b0fdd1dd640d87748e7f206c39f471b90361c6a3eac82925851eae41487fe8f2320a43d547818f221e023b7c7910edd1d663c887588fa71f543e947a98faa1ea23fdc8110ff51fa640887e88f4f20443d347dd90221f72401c83110251fd641887f48fc720c43f1478f8f1e201a3f9c78f0fe51f463c787d08f8b1e3c3e247bf8f1e1efa3e7c7cf10091fc63e787f08ef31f3c3bc47cb90061f2a3e1c8030f851dde40187768e73200c39c479390561e4a39ec82b0e791a6640c86989027204c34c41f981c2015c0fc432d863e076c155832ca643016c99052938212016494952dd80c64b7292fc6bb24bd490604a9240a4870254921523d812a48f28fbc06523ed480607c920087ff025c1ff40a5812202928f6c06323d9098e03182628803025c2004405812e1012135c06304d5099e031826684cb018c132426980c609a2145c09505150a3604a828c851f025414751f3812a47ca148c09505210eae03283aa82bf01840af416580c205920b3c06102cd021602f808481470244051416380c2058a0b0c06102c106ce04981b2836f024c0db43ad80ca0eb21d7c065075d0ea603283a8a4470d6c91151e3808e4862076c06323c5010602080ed25214d2616392ce83f307e4036528783ce01840c49286a68f168c018475790221d5a95ec0e325794d1607780a1812202829a1c06103ce06340af5341854a1d7607382d08e9f1d743a747858116076c18f82af04321e12974c1db00b64ba299fc021005a0eaa97dc57908ed1e16144874f10561e1497d43b180ca0ec299ec4890a6d49d632486ee8f171f3c3c5474981c64bfa3a2c2af00b6076c97d874524e91cbe3978748a6770abc0ed831f24ea0ccc3a2c74510361e1a3d9c78f0f6548ee022923a8e53)) (q (ReplayFast.packedGroup 6 0x21a4429839310b1546635b86d4922b247c2a18914aa2f019403195158b2a17a2a89c06300c20ce41835511842a543e3cf927d0499543600e8262aa171c143ce83bf072e001c03755098c42188c2f1550785464b0a379c6f304a15416265819102c10ed61a683b5072d540e10a950185620942a7fc45b26af4d5c3dd54fd808e020aa7dd227075553e62ce85e2a62f0b0c98b54f786aa0ffa945c1d5251553d608381c1035553ce36186eaa9e3497413154ef8a5a06ba982c1e305664c12a76c1d90212052aa75c05903c21c52a74c3630d4d539e0288386a9cb045c2668166a9c7077c0a554e187e24eeaa6fc381009e16f2a6ec54b1ba5536e06a94d3841e534aa6cc4490c3a0d8c2005495a786135217dd32d272a1424a43857f292a15ec94382fb0902134425292050baa1a9aa6bd4d70a7a15045d354d79df2152c5e154d5834a0f9429a54d388d61602529c3e50c2523c64788a531402049c5d04a53824604a455748f194a62cf40928d46907f20fc42a81291095222e478887d024e222a478c125024623c2a68c06102c2009406a54cf8c9e533635f86e8a9971ab436854c98902531e36486a6a98b0db4a61c58b0b5953060ab86c9297952fe36183390dd952f624485310a5e136aa5dc36b0bfe16b2a5cc4830af214cc9dc857ca96f07a4a1d54b58d561b42470c59726de238431254b387f2109a4cac5b90b6e014c4ca54b18d921342a57c633295b162c4918612a95718c42c88612a95301340525389812e02549c454a78fb62032a52c5190dad4ea69d48070a9471f042605491812e0254a4854a18d6e1bb2a4fc8570a7626b2a4ec9bf2937150c4c3549988a619f20fcc1d103f1270e4e1899f0aa626ca4e1c54f0ab2270aa4bc5190db5256642e854f10c9245e165829c8a1f143c4ac48839106525c2a58916a92f215c2a0891ca92b120436084d48267083409954938c5e1bbaa48c69b0c55523e31786e2a91b191c344548b8a9a15044b554898fba1db2a43c5092839459686581bd20ad426614b82932131422e845829522c9521604b809108d21092a41c58b0b5d52061419082a17f025c0498534a107025485f9083037a07048665083a17e024404a905b0376420a479c2830c29215e04b809329012136a4188f3109a04a442b48f3824a048c4795483908221fc093888ca903120c29b513f850644faa3fc541135951f6240850d094d51ee01a806c8eff0a0c19386150ff61dfa89bc5fd12c942fe0488095012641e489b81c7217d4f5621a93d4a8f314442bf5477841a15faa3ac477084951ce04b8091084942260e090888a271aec28986d6a8e30af41118264a8df4a0c0a1546d856e086c1368264897f1a4434a84bea8d7055c24084d4a8d308a411586a6a8cf02341508714a63710d41a8839f26360fbaa32c43906a217241cf54638b920e72a30c1090f35517e09d8406a8bb023c21b87d4a8b70abc0f192b48ac715b42b154598d621b8aa2bc1e901a9515629991f8a8a7112c1d75451856a48f2a27c0f5008a01f2a26c5ff0bf63a3a744c5f50bf217c4744482f905e2072a25c58b0b61103e207840b20c1512633f94478dfa20929e3d3c7072d05d6834817520a1511622586e8a88703f40779066a7a310bc1df93d10739510630792bea87f177c135543d8c1e1902a1dc095057e0352a1cc627247150de082810920a51e6e02c879aa86b014c01854338d8e1a9a9ffc2a105a21d3c97342878542085c1498286a7fb10f42e18398a7f7034c060826527f3007404053f78cf20b5a9f4c1eb0226059a297c4470a5d4a960e992a50291277e23a858093b3146c36d49d18b1216ba4e2c5cd13731f8c3eb489b8d7a1b5209dc4890a6504d609d801b02690e3631986e28313226c0c489d90a96151c1c649838d4216da1c6c9b9130614541c649a789061292470c2c1247914be1ad83aa871b0e34297869d094a4ffa1c6c38d11c1248e2d689018fb61fe21c6c92327f24ffc1b3811f06f627144808089011a08c414d87550ed61f6c17b86970b610e0e1c1801f071926561aa838492df1a6c2dc492392464ffa4acc6bb0dad248e253869d0a5f062436b89d8831306249fd89830a5e1374253848112b213b44ca457d8906129a297d3f7138a14bc40f892313be1aac2be47c787f24eea297d3f7138a1fdc29793e913a114be9fe87c7113615342a5896f13060fe4298892313be022c047847b090612044d389950ab214ba9fbc18927ee25bc44d85410a96269ca178982a863120c255542f890650b61bd84aaa85709dc2cb82c50ce150a60ab94278d92136aa12c6c90615508e1718688a8430b8c1a4541f8d4216e42db805306ae0e12a0ec481094d506e234940b85c61a3a0c4c18927ff260c9fdc54b113521ae1fc853683134fec4d384831136151c2a689b912de06244e2837b094a145c4358313120106269ff93fb134e120c49189df0d56062425284dd0afb502c3684189913615344b7854713724ffc9fd89a70906248c4ef86ab09460dd44ac85ff0da21414276886b132a4eec269841b031215f29ffc89b0a9a25bc9fd89a70906023c044808d103e1d4c3fb88e1053608b49ff83f913a24fa430c89c50b0e50661bd85bca82f04340d9541588d21612a09c6c902ae0c2aa08c6330c2d503e2cb8624a81b0fe4298540b8bfe2562a04c5990b6d) (q (ReplayFast.packedGroup 6 0x58962a48b32a9d3012c052436186c253a2b11c5910c76184ab10c44901a9587e34e8532ac3b0e142de561bac32586c5c38545173d586e2a3854d1d4558662a485430a962e32b0bcba90a9a3ab2b0ac4410b01435eac68400a193432486b81bd20dd5636220958cac2711042004e6d89c613e4736561186b6111c200560f889219c2b06c41b088212942428483080d582e36086a6ac1303042034c818bf23202b03c4410af54f9ea5593e72bd958162fd85ff1a51580e2fd85ff1701580620384410851568604b80310262568299cc097094a129c1aa9338abff154c79555fd821a04c2afdd3b90afd57e60698406abef00b400f8136abbb18d4aee55f586c6101aaf9c57b089a19f230dc5910d62186aaf8c6c3061157be1b183550b6d57b62fa94caabd713d427c8e80abd3180436855e78c6a17d493541b983d606e2af2c0fd08ed578e2fd867eabc31fdc405867cabbb1564aee55df8d6218d43704f159e2a3c72aeec39323953c5631a8f149d1f18cc31d8e8eabb70abc97f55d98c6618ec7bf55d78c6618ec78b55d58aa2154c77255d38c6618ec6c455d189d213fc7295043891a1a9a402d0431009573e2ac8f36ab9b12340ad9426ab97014c1c4530981d64c22ae4c4652b1b11243464a23ab1a06823ffc3131445186e3ff861aab8f18c478d55c58726172a30dc5910c76186aae1c7f90c315706a5a86d10d5e3582ac0c44d08513a56ac08e94ab7f18cc93547ff8ffe1fe2adec63528b156ee34b8326a54b016495255b98b8e47aaadbd3e7299556d61898a0eab6707cc1a455b185821a2226fc4f309ea137c73755af90421b42a9ec4f309ea34aa963c0e1258d53fe07294fea59b076c96649c58bde2712a85c6b12a794266072950aa117426484555ad81d64fdaa2dc05b28b5158e2188562a7a303949e8546b8a1a51aa9e7c1e1279d0cce1558332a77f10f49df52e9855e4ba23a4c2a30e91552e07c92aca543038c950530f889a4c3a083c1072a9540ae1e2902aa9df0774a7753af83c24ebaa31c43d28c551362f8944cab571444a3b428585560a12418c0e9106120ae073882c887310e44154829886a20a2411c1e3104520661568818902f017440b52eb84de4baaab5c42d2ad556a60cc9566aa9b00f4aa642fb8d820bea98bc1ef262d569e2f789d0a87f0b14a1f5529857e48f2285c50b2a5147ce15e91f2ab4b012c12155a38806100424195a186aa12aaacfc18f246156762e486f2ab37022c04693eaab3308c414d5597867253ca388c711000200349e355958faa00341cb53d3a7a60932ac9c6a30bd14d360b98105006e4d340a180b101524a06127928100d94d3601b8725245249f4382824f01564d32ac8c6a506194bae02292ea901f09b4407558f869a0e6aac6c1652706068aac5c0f301454d061499340ab13112416086210cd51bce9e986f2ab0f0854124513d809e04e2844c53d0a9615245c5507fa0fe422489e55858d6a1abc3598fa295572aac2a089f882ff05fc7df557b8bfa55eaac1c5fd0bee18047c8530f877e46c2749d581261e3a4aac0c6350c663a32abfcc490bea310aa9dca91237b17d45465043a37a410a402d1bd208e201482551bdaa7646f2abecc412af718046424e898bde17f42fd8e909d0f3a2c7448e86aaf31c8c0a455778782171c12687470e9648a43d0814901660e72abac215055e0922ab9c4830a6555c6353933b2adf168401851eb8d5647ac370556d86a647daab5c34f08160fa2920c223248155a61579288aacf03d40425565830203840365563807e0f242d58370aac3168c1fb8624aabf2be4585823115f5557601b80e300d919a610d826a8ccf199c0698668938b16244e886351389483615280eb0cf6483285bc04d01413f467e88173216d556e0239290aab3007c1d455018b925402aabc2152a0d555632385e6a5cf4b9c3a89466aaa748ac1cf507f838e06ec83f555183c2553e25e8144a367106c8fc857d070946c68d883cb07a247028d8d1b107ae46caaa6c1c701b60272aa5c03d038204aaaa4c0c9004206caaa3c5b72a8b1a8425555438a4a148c24084aaa0570ef481555418042005c09c851702614b1e0b792c700d954fe2ca85b68df31f44393445f8df2117aa9ec6350b9554ee1e183bf078a474aa9cc21925854a6e154929aa8d71b24a3551bda37a0f541eb91c6a37b46f41ec91c0aa6f1e749599229256a00240a2502b876e40aaa9ac5950b7144ee350869b09ad17ae2c485ac8bcf17ac34d85e6a10f54d489d81c1210d54d60e381bb20f950b6240942caa671aac370553187f21892a30c2af25493fc61a883e89f870764a304fb19f623f0c7d581bd1f813ec6a988fb103823fc2a98c1c703763ebaa97c2310b654f4e009800527a5547ea8f952180c2017ca90552d877e0ef4826552b80ca018402f903702e644a29e4c34d279154a635d952780ca018424084d6aa4b0194030805f20923fac25b9036a78317a49e085ea9117222c36d4fd982ee3f62a90d0ad2a4205eca91c1711f7d548603090ad00be443e7ec816d1f8542b60c0817d02e642b2800c2510e46052a445c88b02d20184a8f900102e60604887551f819202ec108500180c2017c7f581712001547619f8348aa37546c8e485c52395546e2e385c923b9222e445851911362452445c89b109d20fe445883e90a7) (ReplayFast.packedGroup 6 0x1a3cba78688aebf1b1cb7786a6ad830a44baa940ead7f5b04b5f575d861a5d6e08b86a6aeb33e9c1418e3ea3ab4724a9691d4aeaf1b2482157558c56193414557538b2e18ac97785b8addf0bbcb77524fab9a493ca64575182a2066aaecc0bf018219c2928d5d924a15d3e2228472addf0bc401855d59fda12f481c55d1858a099227ac4f51506140c72b44f589fa13d45444f078aa63cc2779d5d51de513de27b95d12dde3c1aba6c9c11362153c4cd574b8d92123417886a6ae9311fc2ac9250ae8f303c2fc8c02ae8b055c18354b1a9621b24ba1c6a506115d0629294290a395cfeb6c86d0ae7b4a4413a573b89f238428efc45323bd3bce77385591de55bf6b7e8ac90ab22af2b9ccad10a9e2b1ab9bc2f30d4d1c4602e8710ae6b14b498d573382ba509a087c10f02221a9ab98c2f106114b3610c92ccae5f12442994f4b8d5a3d2ab95c48f08013bae194838c89c35cac27084fb09ca39ba554c4f90a0a2aa265dceeb197614145194eeb89da13c45164e6d9cda13e42718cba9cdb331c2768cb89cbb39b472e84ed1dd55cb636285e4ae573bbc55b84ef1cc1138654884e115895ca635586af1ea15c9e567853f15495c963588f48ae470f9430c572184622feab8fc35307595c3eb878d948c27162c309571d84fa4c3413b571b8be63e82b8cc5ff0bf6311ab8bc5491b715c4e3199449296957161b79712a2d318c4ae2509fa13e45a2b8ac5210afd5be6b7c829cacc75c5429e9662ae2b3bec2a48ec2ae270db4727571188d6118c06a5681ad023402b87c5fd1a555c3633d92baae171b14353956f8b3e55bab84cd5509da3482b83c37509555c1609e8306ae070a940759272a947528c40e52578d92495a973c2a125cd5c060758679054e4aeab7fc6d123e2520aaecc7c110392ff61188bfca8970dbc1b68e468ecf162c23e88030fae1d9ca25849b05ed3e06aec8f811f153cbe2a885531e5d5bf62a8855315755bee2c58614adf31d643f04ef98a8614ec77c56f78a8614ec72a56618a8659829a8c06526a1124e0178492adeb1f7c3d483e2ade70d7c1d856f18b6e014c11d56ef8a023982b76c0d108e55bae08b8162a4cb0f9493256e989161a9a9fac3e527e95b9e36a86db0d76147ab72c7f10c0d3e063188f80adc71224b5356e1ad52511caf656558b2a16ea751d6551d455b76319867cadb7007401783849d473a8c2a2853b1d413a8e751853f1de550ce2ca9432ac8708e42df44f789ee5742a9ec4f509f213f454452878b3608dc2de44f789ee13ec7415207a50e481a279d53d1a5635e42798d4eaa7b5b6ca9e9642adb7348427c8d44aba32b6454884f3156d51d604880970172031ca3a44dfadba137cae896daadbb5b8cb7096dcadc73b9c78384ed1cad5b8627184f91ccd5b7e1d485e6adbb3a0c2708f3aadb73bbc2738e60adb31aac3568e02adaf017c031827cadab13a468e56d3889258a2b68c5910c621852b67c6af19f55b3630085f71b155b2eb658d6f0a9e3582b65c5530aa2354ab64c32906915b1e1658348ad8b363c3008d26ad87151429d8d32ad83140c27484ff15095afeb5f84f10a0a399ab5fca8909da2af2b00d601084d5af615a828cab030264ac056bb86f65ae61aa8400ad6f18cca9956b586262902b59c31314e95ac6363825d0b2a179296dc6c725b55abe34e849d0da55ab62228476ad571564a9956a98c6a17d433e56a78bd21794b52c44b0751470e22991c2ad47489411d56a1862629a2b4fc3630b6d5a761c9950aad371624ad387d70fba47a43f188252bbe542c25995ecad33151c2a28b92ad2f0d54202565f8a8e597a6bacb410a8e35d2765cecb0a9a2f32b4ac2dd04e957fe2a895fead27151c5a352f1a5e21a1ab48c69705ed5a3e36385a10d4d5a362ac85511e755a2eb448f5d0a822f42b44c53b0a8e2f1269acd350a7e358ab43c6c50a45248e2c596230be2248ab3ec6a10d3a59f2b42cd650a7635c2960c0d325815a0eb418b3b0a82358ab41c53b0a8e2ce2b40c31314d559fe8f886d0acfb097c2f6567b8ab23cd23edc76b0fb60bdcb3985b0a9cf120ca7356798a8e228ab3bc59b046e16e2b3ad2d30851539e252857d06aa539ab39c367023e12aab38cd790a8e2d12767cecf172e15145e84ecf8a9a151c7674b8face215142a38b8eace33b1c2a68bc8acdf1b1cab84ed1acde3b442a68bd2acdf15142a38b98acdb59b469a854d167559b62a28547166559ae69b854d167959a62418053009e12aa6a1c5411a85599e1718276accb599429d8541173d599677985471739598e29f8eacab6f588c2f895b6acc314ec6a15279ac4649e4b2c565b8a96596ab2fc53b1781597608f82f6acb714f42a18bbaac1f1104b0756598c761ac437056578a7a150c6b156558a7a15242a18ebaac1f11a420152eda5da583ab29c4bd20d559463f8879ea5bb007496e564f8aa61b82b26c54316a9592e41287e90b9559262c8863b2b89591e2a38f06a80f16fc2dc837f280d59162a38d44ac8713fc68d4f098a8e3c22b20c7f72c454bb6976868ea5e34bc4347563f84b20c1ab1ec6c7061958ee24494b0ac73150c59d56378d92055c26a563585c61a32b19c4690b0158c604c8428ac5f11a42bd562d88d21a1ab15c2e505ba0352a62c5ff298958a635b86e89d4b15347524d2f8a9a34bab13c549171d)))) (q (q (ReplayFast.packedGroup 6 0x259c497847f0d8e2774928925492bf015488f86c722520ca441788b50bf214ec4d248b580c6017c4ab88b52bce09f4171895ea36f14ec4c6494980aa23d444084e909fe25228bec621080144a60318061060d448602a869d129e1b0c88fc53b1235275e02a888113ae1b0c88f854f1382246a88fc6c31231213e189884ea2370bb419149d79102275a88cc0551313150c4c4511780c2017c0cf81a1277214ca885c329060e23a247dc5c92b7123d6440805511f6242c47a888b0d6e154c48749d79376270634e894e937b0ee48db49bb80aa5d342a985511319263e43b855310b123ee440898f00aa23ec4f3899712c626dc1c989d70d8e24aa4dbc5532a56154c032806300c244a48be892b060e0c6419487710dca24f438e928f10664a4c990877d27d5263e35b86c31255253eaa4853291f7015444586bd11f524ce2be891fa82e14ca47dc9190aa624ba190c77d064122e61a3827c91031b2402a88398a8e220202ac055131e20e4364891e907320e4352806300c20c3448f48618272067a41cc055131e019403084da80ab01544db806500c6247c4018f5c80ab015448f480380c60184066c6a30d360c3202ac06300c20c1c194805f117209f402a9577137a544c17189c11376170406680cb00ca19cc31a95e70cde12d425b91ca8ab70bb44014055aaee26f4430894f1172018c030805f002e008c02a88fb123e0c1c19c8329138224cc176855b0b8e09ec4db86c72a2e090a2add11909ba253cabb89bd0d5e019403186d1105e49ac40e84b90c5e172440189b70b0e54da02ac06500c2017c7f18169129e20e40318055123e0c1c885819b21620ce41a289c1224244a407182a3257a156c2ae926ea217018c030891f060e05a488c8065032a442c032806100be3f8c070891f129e20e402a8339138244a40eb855b04021cdc399870325921f5497e93210546445c88f945122414466abb89bd22322186430831311f54466030805f0342247c45c806300c2017c183834504f9253e030806500c6446402f8fdb129e0f1488d55779136247aa9bc6c70bd95186b0793d6a78f0b049e2d46905194b562ef95d0938b1ac44e252a9854e56b2199c1db06654a76b2d9664a3cf1af48f351c985664aa28a1c4b72aed44ae02d9460a133016494e4fc380b254da6f4c2a50e2a1d8c4164ddf879600ec0374daf8e8e1c14036800504a124a60b79099077e48a4408801100064f1a493c08b1f851b4e23486470801130e022924a88075f8496a84031b8211ac2318929124e5f54a50440388060becbf74403898610246ef86d308de36bcbef864f1bfe0ebc1c99519278a377c6d784ef02d25f6470397e7238e47248ab852108065de4895816f02d6575495690fa880747248a195731bd2100c29691ba8da75f7c3178e051bbe130c204844d278a36bc23a97ed017e381c33586d30a2a5fbe2a48dd08da74f14702862f1b5e5fb470386bf0da55fb6300867d288e5fae35784f10da15f7eb1492d59c0e4b549e244c3889a4f14222846708824cb43749629299a36bc7028ddf0d3a1aa47038dff09de18041c997df104a20743d387c107c214c46f4847f02e6130a9e2ca6f2fc25fac28b8dd1278a24a449397ed2fd14f16bec8929124e4f14bf6c33d06765c442a48dc0a78b0d249e286eeafd75f642bf57e98d7e1bb2bf3c5f9299e37fabf2c11f03355f8e0288384afc35f642c057df8da249543008dff299e3812beec0fd259d5f66bec83430dd95f6e28b84a6afb31adc703820d25ad24d632a8934afaf0fc429857d5867a0cec06a57d38a2e51da603c2db069120be41794b4942f285c1898c06afa302fc060866caf9f033c068866caf9b189c8f985ecaf97024404b8426af93024c04b8536af8f14bc9d28420af8b056c26a57c38d8e09740ad830caf8347648e283c520915efeb779756af7b053c18657bb82ae58dc3529424af730b1434457b78d3a1a7c08e57b586f616dabd9c37f2c855ec62ca96c38d8e0974b534d35ad8634d2bd7c59906f216dabd6d7770a6d5eae29e854912d55ea62df85b90b320e12bd3c3812c855e96183826d0b725e8e351869b06155c963559724af4317743535773832e09f2b46c597132a5dca9b4d5350b2a09747ae823926d13d7636385e89e0f5a347838f5cac3b166cb0e56e98d925ba27a5d5851e955e7e226858091e71644479579d809e08ea38cc71902555e6e1bd8428af330de424284aaaf2f191c31350438d8a410abcad1f32e595dcebb09772aeef025cbbb57938a863192bc8d6ef298d5e3e68b8d8d1b2632a42c882830c315b8e34e96e2ae5b179cb969222991b17e4646578d856a0a3aa63c489298d5b7eb9696deaf1757bc2005789856a0aec3135787856a0a2abc2c28306415bb605e96ecaf075764ba7578183d60582ba9c5970b725d4cbbfc0530b6d5df610e8290aef71a8c10f96f09fa33f440be816d1fd15de60f5811302bd4f6e01593daaeef0d54018577586aa56341ff5771aee2305abb9d40f0b2e5d54b0ec01d005e58723c6c78f0f195dc61898a28aedf12aca4384ad0d3a1a9424391e50a2e086cbb6c30d061207bc0b0576b8336148ab92d5852e495da60ab9257284a5d9e1618264aecb0b1c3385759aeb233c2bb1c4bd1f855d862cb940f0c560874baa52a187ea10828d0d049233646849509180ae9f) (ReplayFast.packedGroup 6 0x14a41148bc9046e08e420b83290932091c12c826d04ba47cc4af83491796082c06a8741175e1b24a0981570d4a5bbc1d084da8e8317d435588152bda47ac41285590fd22eec2e685870b222f341fd862a89332f4418989ff16aa225c02a8307029e00c42cc97af0b6e2e7c1bb9618882f1aac37188330ed2250417b926b0932047c26e8815173e50745d742298a521aac11685fb04520ca4371841716f108a611687410a522de42fd86ab082e08a43704741848e09744e28bca84530c1cba293c3175e15641148bbb17961b1c18486a50a6514a631786350c662f2c5e6825d0d8e12c62ce85e4882f20cc41a88370fb2208437e85b30da20f1c33e43e191362d52114c5f52d35062e58483e117a21fac5e4818b09622f3c2fd852905960b8416d8b5516760c4c4ff8b21179e105c405867f0c5e18d43198bcb179a0974363862727965f34145822924ae488a20bc2310fb21d4ca979483053a0d9c5e68099082e2e34214847707e6109a294c7eb17922c241f084b1179e09dc5e885fb0d5622545848893048e2d5412e8bcb0b1218d44e285cd0fd21f9c41b880d2bbe56f4b54867f03c60a9449e88fa89632cec1f08bd1112e01541898b5512c627fa254c64b0c4d062e3f58bc916120f845e8889700aa1a84351869b16760c4c5aa89ff125e14a4186830924ae054c19a8baf16ce0bb42588bcf05c609d403d819103162de406a84a909da56345908741173e427c213944a89631a8c92b8baf0d360c2419485870bf612c45e5859d179a56fc40ac4ed16f112c635595bd2bce20cc41a88150fce12c4a85452996120f843f58bd116762d5418989ff125e161c5e486ab112a224c123825d179617c42948bcf138a18d411885cd0fd21f9c41b880d2bbe56f4b54867f0b4f10c40f197028a532f2412e8bcb0be209541238b3b0b0e1a8435582e316f2169c4b38bcd0b4614a41d594b5104a1fa42e7839328522eba4b3c5f10d5618ec2e687e50fb2520c1188b208b4f2de45e48bcb0be2161c355958d0b4e168c5e6863b0b9a1f943ec94bb171a119421045a796f22f245e585f10b0e1a8429485a7296a192c40f868d0fb21194a5d8b8c925f2f245e8889700aa0d9c4978963179d24be34d86a30b0e1aac2fd85ad125e1f5c5e591e90b3a09745e68eeb0611258e171868f0d1209dc13f8445058a03e406a895f840a253e19b8348925f18d42d687d723d21f8cade85cd0652091c18447eb96120f845e886ab0dba225c02a890f179e253c4b796770b7216fc2c386a30b2a165c2cc8bcb0cce2cec2fa917505ea2d5488480510062042c186830b048e0ca42e694590d331fa441b45d3a4ca4f9a294cb7909ba13b4b1b8bae87c30f845e4896f0da90f869238bcb0d6216242948bcf05c61a3c2e986d50db609fc22687eb0d7613740338b790f522ebc497839307c114a69238bcb0bde18d429482cb0cfe2c8440587d9127a569a294d24717961624358895f106e577cade832906922d9c5908b3b05da08c45aa8699138a1af423d8529048e5cc45dd93b70a65257e31a85ef0b121f743f486fd0b5a542c33e83b316f1174e9238bcb05c6599c34486d5048e18bc35d85d316f20e4c5d7494f8c664fb45e6494987fa14c24a0c60116f124f61188b3a925f17cc2ff8bcb248e2f42487c2e32a6a1a3c34485b9088a50aa485c3070692486c13e48ffab7a4ae4ad348fb81d610c493948f780a65dda47ac0eb264d23be02b930691d7102cab148bf88760ed245ac42f096e0ed2453c095057a0352451c43506a20e5a115c28f051608ac312488f83c24d8a41cc5970c4d032e06580552a2620e2445c519242921ee065887b1116544c474488baa26213c02a892b111648542a7891b11ea147a43dd513123109e612182788daf038c03840cb8dae032c447805500c6018441c830700aa1b34291806300c2017c0cd834504fa151c43d488f911e1b5c065888100aa228c45a890f09ba229c40188e8916b018c030910a914f019403186e5106a20842f488ff24aa23ba451c0551146151c45348a3862620e42a984dd00ca018c030830710060ca4372882f106a20842f488a3117e495445a48bf80c621a44ea88bf05c65dca451c4dd0c0222d2447c0550a8e223a36bc6d7132e220436a46d791461b5c0b4951e91471b5c0b489488daf1b5c02a96790196015444585190aa6262236bc8f700a9032e440805500c2017c065819f11461b5c47588f790e6263c44548eb89d63f4236bc6d7132d228e030805f033e228c42c85031fa1228e030805f033e019403184e91fa221dc4c79525238a4604897921d11f64d32065c8a30196266c440805511d613a427589e7294a21da475c8a30196266c440805500c6018447b952511d621dc497830d2a92229c35291171282451c0d389b091ef23d44dd48a3a232032e0108017019604e243ec0d9006a4cc2065c8f5019626342a0888e819723d44dd888b01920154010887d019626ac4519263136e23dc25b9147034e24f247bc061129e44ba475c4eb02e644ba065c05509d2018c8c08061225e01948e288fb019603240108017004604c49318169228e4a4c392927d25360a2c8cd487d9116015448584e910fa23dc064802124c6451c0d388ea929f139c4b149498042005c09848f58906253a440c9491382220489089d711ea01548db895f1362)) (q (ReplayFast.packedGroup 6 0x19c4135903b0b8a403a492c9db113624929a6c02f005a0bca70dc12d02a214340cf4b6786f65514a0c4b639c362d9c2a18b629c37151c2a58e1aa64f123c2985323acfe530a862c5ff21892f465d4854317a138a62a3854317412d969918e290a8e2d92991c5410a762d9a983cbc70a8e3d7a97cc095012e4dba7acd65f179a15047ac52f78bda488c31252e58a221612963c57103ae080295ec44926c14ae61238274a563112c99b52a986262b1a8f8d1f12b4d49fe93f85aca4e7062c5e95271a64a01ca932c2070afd494672c85fb1cbd48765d48127168946de0af802b04d5442632b868898770b7412c827c95ab13e461d4abd8ca65f7253dc6530d112946b7e973915b5219607591088feb0bb414183268d271674313405590ca01545284619821e00c202ad6a100aa46dc56a449786120c340f7975d2992058202aca37243a0154569858b299e2b5c2fd8a7b092e499434986af157a18643eb92510b5d18663bd87f50c31125e1b384dd092e2ab44d3926f959215044ff526580aa2b4ca678ad70bf65bfc928c23114a1186614183270c320694295813b1591487602a8ad3299e2b5c2fd94c30fae1fd42c58a7b050618641f289ff0a82152c56494031559486e32c85e2a2d300749b34865aa322b6202ad1690b2a16dc1bd8aad06fe0ddc50e886500aa14f45348ac92f225b0a8dbc6592b2d45a654d854d13fd44e61bd84a4a22f5efc01850ff8bee45a2688cca11a220a0c6c350f981c619ec4ee50f585a24bf2878c95f067253cc1a4820b1269434e24086c902ae135a863c5512a654316a6284f92cfd430ea4385092177014425250b98b3a5e5a859c10d022214ca858c5ef0c6a1ac423c50858c8e4f2a83dc2af049d3f8e12792b12b1d3f7e34e97429fa7171c4d24fcd8b8e0abc97b4fcb887a56727e3c4dd0d9e1b6c62a4fc18dda199a603c2c1051927ce22183ae907b097413b47c9afaa1bb239ac36b0b591c6e38d81c10376421238dd07b038e44e2195c32b20c51c66336936d0cdd1c2e138910a882703e48fb8029003e03540408335180d0e4683490c5037a434a195d0d1037a430a0ffc9cd11ce08c448641ad81b6071caa6937b040505ee163866c82f31ce43b0416382e206040c28fe8825700ac9214107805604c2082c10f026100f60f9803d094615fa04ed469051500f60b1817b0079022681b852d206100f606d87190392058c01e84950ace04140bc81f3236e521c10187370e6a1c6c385812b020e0274081840913d61604ab6808902c207bca1091c48113036c10187330f9220f40448feb1fae3f8c0eb843b0faa06dc293856113e606cc19581ed1fbd05e62b380db02c600f40e4817904061cdc381806c82c7058c0f9858082c71c640e481f3236e058c0d6818113e906b60f994870afe3f4c24e956d16ea3f2c25e8fbf138a3f04ab9945524a22dda0b1c1f30e3246dca4381c90ace058c0d289c5035a07fc7df8fd3097a445c4fd41ff835a0f144e281ff13f605bc85d41ff878a2714ab6921b217506b64e2956d1f9642c401a81d3258d058ea43956d03e61c648db81c9218e058c7e5957321f247e490e90f482c7036c0e485670e32521c86381d103fe1cd43d681632ae63f4c8fc843b1f9a0d44296841307d1058e0b180db0392159c38c948703e646dc86381d103fe1cd4385872b006a0274ab991f9035a0e440f790ff02c2040c0d54391a172487485941ad83a20424991416381b607242b38719290e431c0e881ff0e6a1cac0b181ad021206ac29391f921fd06b68788fbe82c7017406d81c90ace1c64a4381f3236e431c0e881ff0e6a1cac399956d011255cc8fc8fc721fe2eb40d581ad0722040c3ea8163065652fc5e350ffa1fe0f147e992518a5a3f3287fd1070a5a43fa90ec52d030227f2863d56d1f82430c1e290c6a437441c25e90faa1e30f1485d50efa8d2490a168d2f905a13f1e7e390ef078a43c290ac7390401472e19495b2a38b02f40688474a36f145c0d15175822e059a890c4412d71447e0d98eeb80363baa88bc181222e27147e0511982f6445e0f990ad2a45442e17f8348a2130a9c93892a882d7085c14993fe820b04140b54eeb805a0e1a3c2d05f20a641643c2905a95e300bc0168eea8e3307cc57880f90b0105ae0e9816b038e00f438c82009dd70bcc99d4b9f96a614fc5a64b3b83a64b940a14af183e6556c4f3c5170afd277615082d693af03e404249d584460af413149c582265e024e0c44706b60ec24ddc0ff04e202024dbc5c52a061d2c3f986049357171ca888398934b4f8c1cc899b801a004c96149979e422bc428b8f86931f10fc322498d8cfa55ac30945558c6e155437049898216058a4b3c2c504d1258e0f781649283581c298493d85961a0a497c1570341242e3f596ef24ad23ee216845c912b014c121489384be08ea40ac6510bc91fae2cf83a50bd11d06356863b0dc114a6350853289331a9434f84d48317062c59d43e18bf60db427c85b323e257a21d0c6352b4e529caf1422984ba0c1a0c5c18b16122d9c1148bcf07420f845e844178b6e5d5420d968c874308b41898b5513fe015444b82ed0d560b8c4af94230d1e18bc22283a106520cd437197dd01aa20cc07c876904fa0bdc17f97e487430d24bee8259121508a65b382ed045a225c584805507c22f441898b5513fe) (q (ReplayFast.packedGroup 6 0x25a6450893b210525961418939812e024404a80930136424c83c83e7034e24e21c8d07f07212236446854b0a9a151c4b4948512fd223644685490a862224a42889692a714fc29d8943290a254a4adc5470a82522ca42899e9187230c97c88bc928f0decbe549258a7a251a30ac61512da14ec4b546158a7e15144cf416b81d605aa2f4c3470d1d0a6ebd589790a7e25a2099c0870bfe17c44ad40878266021c4df949f010e04cca4e4087810e00a40128019004e491ca7d4279812a17a47e241c5852e0a5486d4133810e031c01481330a1e0ea2099c133290a25d40e288570a92261a0e2c53f135904ce473893f13ca021c0e2832904f218544f488a513ca031c0628091004a006404a80930c1a0a0c319866d2282425c0d381c1037a26b4874915310ae04ca13cc0c700520a6a0e2c8a5012a220c49f827901260714acb90bf067219644d689e3034e44fa0e2c8a5127e27940e2861593c64be449241c593ca27a406380c501220254049860d050618cc3369141038a425a14dd395075109e604380290032009c01294fa81131a7c35185e2810f3ebc0438067018e031444180890d8e097413c89e10bce0b8c19c87188113021c7d7808911ce243449f82ed00ce006401389db12ca0b8c13f822d04864be4a1189e30c5e1644141877f0c2a1fe43fe876b0eb2229417b81c10535259604489649387097413e42798032009c363825d2a2a09e2492d137139920ee1e291b08bd3025484190cd215e05bc420452ba2ca42f206ed081226a070486540899136220a043c8831f5a220c44d80890bd2239c4e189db25f2278c41d8883018e031404b8091010e0254049893f05063ecc4928ff51f6a407480d901701ba170c21a90230ce219ac295867303b637a27d9c0890bd2239c97c89e3110624fc14189c313b6031c0628091012a3ecc1378fb70cd627943189189212e0a648b14fb7921e16e42df868f0d860ce435191fb069206341854fb38112239c97c89e3110624fc14189c3018e03147d99423297e19c27d9c9c313b6022497c89e3018e031404a866b13ca18c48ca85c722f117a62f4808911063ebc44d89c311ce276c97c89e3012a09b41398fb7124917a604488831f5e226c4e188e725f2278c4ed85b90b7e1a84be489ad1f6625d41f385e91f6f0a0c49f4fb386f614f44c345e9812e025480e82710bd125964ed89e50bee25927d7c8831f5b226c46649c38112220c2ca8f5d04ba2666a9a8019004e08ea492d01b0b8e402a195d08706551be649286f91f660a4c7db46f9852a0a5c80340898112220a1c5c69f2b25037e82b85ab20c1022644d80890716273437c899913ca17bc4ed86c704ba037a4ccc9cd012a270c85c89989387278c044838b0df227a406380c50032025401382e3127e239c14181ff048620f44ed86710c76458a4cccff913b50e2ea8c89cd267a276c37c825d0716179a37cc0b9272117a604b80952322171c8bb452b8dba025c04a901d203210d417f8fdd203e04240ec84bd0a5a159437c888e8113220c044852b0bd224b644d89cc8bd3220c2f9889b12c914ae44d89da81130314061892d200a0224363833e81bf031c06293c081133eb406f813d011217a435084db0daa025c04989ad133212f481f852b1ff917a62f49005125a031406189c29f5b24b480280c50186025c04985370d3a1a842f489c3867e097436a88cc81bf40144968097012a024c06f8ff5203a3f7480f852d1fad037e802892d012e02440498fad1fae037c7dc8faf0a5a3eea06fc92d200a022406280c3012e024c4e18ffb207e10ec0ee833f0b82031c0628097010e1b1c17f85e70e324044154928901ba037c81e9024938724b48028fd70112030c01289c307ce3efc0b386c705fe3d742ce86d513c53efe7df8fd7818a030c19f809701261b1c17f8f5d0d4214e436a89ac938702241a88435200a24b42e080c3004a270c7eb83e90f5e4acc964839f073212bc1db816705fe4a6c8064fd786a210d42e080c3004a024c7df81671fae1d2c3d08399076e3fdc296902c9f7f0d4421a85c1018a030c04984af1fc20e7a4e1c089200a17047df8527200a24b42e08089018a030c014801901260e1c1c489c31fc31e7c93e8fd7067d270e1a884350b82031c06280c3012e0244012839f073212bc1e0816702c21b1c17f85e70e3252144e184252f821a1428c827d11993f5e17f929b1fe614b480a4fbf86a210d40618029004a00641f487af25664b241cf8399095e0f040b3816107120bfc42b929b202614644d64fad8b82022404b8091005200640498fd71f5a3fac7f2852d087607741a8903107d21ebc3d892b30e5a0e7c1cc94f509660edc7df8fe91fc2128c1c45031812e3f940488fad005200642048411070e3f82802d2472009403e9598398a00b220c36388cd13c309742f486a3061124b6a8c89cd125a0e2cacb48b3918622ac14188b2927723944f08283127524967da90050532405a327c6bf0b3a486a044c925248e273404a901b012e40c49c489e30c1e40ec044838b8c9e44dc4f24089812a406c04b90310c1e40ec4e680c7018a02249c5948512ea0e2c4b2836b20512496492900f267b27347fcc5f312c90e2e014801912ea0e2c1f38857135902264f489bf01263fe404b90370112154c4d6933d1331403ea8c86d5018e031401394910d7a) (ReplayFast.packedGroup 6 0x2fda811c4c50752030404049ab843609bc13243b5a04641640bb89ab20e202ac05880b505420a9c0a4905b20de48a438292fd1f560ed483383bb114640bc83249ab93561e72838c17720e23eac07183c325fa1bfc38e8147029200440598396a0e305dc838842f077603ac1cb800d254a41541ca906ca0e3419c1da9031887641aa1dac4dd076a4184023906d0782228c1cb9065069646ca811c1770546561c3a389aba45205243e1c1e120d51ee600782488c0b0d3481e842f010e136428385ab20ba03ac33d87c30b8e41641628605072e26ac224906511f61ee447549ab81ea4cdc3e2d65320a118162d5803f069a1e643c988eb20ca1e84384879f0fe240f445a8fab09b2141c224905d0cf61f1430248b581ca01c23e2c5c320de171c82c82c500c61e8438492b3010e10bc02e80eb279a40c47d580f501aa073c0f492b5054a417a3e1d0230731141e26c839520d2478c830834d033203d481e842f2476415c06f89ab20b209c403e801d2ba21704b2a8399181a287c3cf83132dc913661ca906923c641841a6819920de23d433a905d247640921cac0f5072a41841a688b520f2417402284d920de19d481244d981be415c830834d071e1374043903d085e0aec83584b3072e1e643c988eb2ac64194204844929b24cdc2dd84d91cd10e5604380f5207a017c217805d008e41e4006835120ca41fc3e1844920ea171c1ca9059058a4cdc06a9051039e07a4835905f0ada483482e90710e4e1b3c0bb87c50a0d41d681e842f20e941fe81e842f20de170c83f9075a0ea0e7283fc6750b861e7c3f893b4a0f340f421787c3072e41d6259906aa0e303d402f82bb01aa4cdc83581e520a250dc44747c3a5661eec3cf927d0f3a1f0c07a903d085e41ac259856d207e4174367850702d248ec03e905704e24164aba9045868a417a81fc0eb0cf6118245ac8f520de19ec81e80eb116a11248359065096623ec90788a2916b23d4837867b207a03ac21788b525661eec230856d20d522d61a680f5207a10bc45a83b50732414425785c703ce0634a6882c520b140f61df83bb07663eac81dd06923c64182818c08f20ca023482d88f50b8e41bc82c902f8c424902816d50d010140962e1906101be0edc9fe9023aca2181280fc27125ba020280ec5c306a2183c414931b0f5e12f425992b320a241a49fe83b7078a41847d5819123f5406e1de922320c540660b89292a02f016c38b92c30f66004c1f75015811a54e2809c08d011e416c832844128753fa615885c9087a18bc123838f008a03e483685e703123fa41db83c12522418483491e30322415482880e703a64a227f4d06d0cee01142e4843d1fd2039c82a921720d21b3c30487ed0f2e4a3c8094fe9a0da19dc1588fe90b9210f495992c920270e640099500a023106c8904fff81ce075c7ff500d810e41b2805c2130432416c15f828ca00f4dc4802c43f20d53ffe33b85c505463ff4046800b20b6094415f874b051e1e3c306863e9ffb0a8c96195570432415c7fdd52920b5276e2e289db0002002c9d44ff9811e10b438647498e9241427fbd05102ea4a127fad06d11eb170c1de867901d610bc7fa8399256623d27fac67901d60ef42178ff511eb1eec47a4ff5869a418400980070cf20a9c0758ff505aa170c1de842f0e064b243f7807104a218147d590590b52011c7fb90570526416c920860d277e1eac3db88f49fef09bc9994ff58b860ef4153867901d610bc3af875b0eca4acc3d587bf073a190c230855320d53fce82e82a70cf203ac1df906d26be3fae3cf870727fa001c03848f591ea15142304fe98ebe0b5a7f2c19120d20f048364fe1878a41b27eec2b308660ea41d584af0996170483590690dbe078c7ecc6430ac61f2c4004fbf8866039433c939300e913de172868f01f209fa27ac4f7099313d4a9e850509fe2ab2262c4c9098a1a9a134cfbf04d13f5e7eb8fff02e644327ebc1871fb13f167e28297052641d27e2d071052a44527dfc66904fd3eee24c94249f73133c3534fb7adde50927dac15d0d92135220ac5df28a5102e20590fd0822419a205c415081641927d9c2a511dd3ebe072935711f53eb60b781489d4f079c0b04cb9885e15d41dd846093cb007c1d549e380a204e247dc40b11f5276e158870c93a7011c04049cb855a50f2258c647096126a65018ba3024e2cfa4c2d77b047925fe67f8cad046237ba4bcc5430a8e2c124bac119036525cebc4864d0d1125b665c854b163125ae4b58e470a9a2de24b5c5470a8a2dc24b0d0ad2232443a4adc3bf076640ba4a9c9950705249682283c5237d248628a86da91cb0d1ca9048e388d22246347888d868e1602444c54b0a9a3a9a043c08711c622244a3888c9113238c448852712b614fc4444133841a0d22043c087026617fc4718953112104ce45e88e30032009c1718243026620f449048e391c6249447289850a7a2242492c8e51122021c300892491cb239444889470a4e2582472c94725f22244043860111ca22824b0d48b110d04ce043813312aa17e44e34891a17e2242471c8e3010e17fc30089ca91c7021c4b085fb12a922464718891290a267c4b5854312f125ae0438947134217fc4a54891a9162242471c8e3010d24ee12e9744927304a486448e3935218044a5489d913a274ca4088e291cb239449d893912e5))))) (q (q (q (ReplayFast.packedGroup 6 0x41a4367824f0e961fcc9b5926726c6419a9b5c5c520c20f34303921101bd485e83685c5056219dcad490690d9e093c3a587f3276a182483383cd24ce41824dbd05701be26da1b9d05901ea485c82e95a920d20dcc831935320b602147f1c219054641b40b482490e8e1ddc9794373a0da56a483482a3072a171c1e0906724ce41841b9818d20a212dc7f14373a0da56a4834839520ce499c830834d0782171c15180f500fa513c019905701be08541b9521781ea485c0cc8084a42f0aec836808701ea4dac1a283072562485a9b5d06920da1b6c3678c2ca42f0c1c0f3818d25a2006ca588160a077007c04044d981ea4db4040936d058607a407a805f04de09c482b905d20da021c9b580d520c6136422290670c0b18141ca903a89b341bc26c85c30cee419c90b844120d641a483286cf078212cc45196510c114db616181e900be0064022804720ae41849b6827120ba41b49b59063069a18148339371afba41bc33b9024a6db41b4161801d04ca011c830804526d6037cb2a9063076e31029b5c05f01ea07a404382c301aa110c833844b20de19d4223906520d610ac1a2905d0d1603ac9b5906923c64184211840f079239329b5c6cf07a615b423087bb0fde182c9da85a90b8226ac06f8353008e0e241d694871d014d9e9b58148a6c719d49da473f8332478c91d9655208a478c0cc923b20da037c83080f7027a0ca49b190630e7e486404284af003e09c491191f7060e108c2058dbca6c7066483691e320c210ec1a68507076e419c7e689d704e2416239fd23b20ae03dc39f80850e4a09c493e957520b14d86297906491d70f443cac3ab06a641823c3c1df054a1e1c7d580e325fe05cc82c929f0f161d8c19882d70dba19cc8f9905b011a4aac215863720de0b142ef866e8f0f0a9416581df01ea06648f1930d25220214835906120ae006400f87950f0e4d8419880d10dbe0eac83785df04ed1e5695187950e7e12bc91191f720ca419c836834f11d51cfe03281df00b253b40a494e320a605a40b8817302060024001800f20aa3eac8f181e501ea41ac986808520ae4d8c3c3878b0e7e4b24aba905904e241b482e80df054a08d4149905b114e10ac221871501d6419a9b1c1731f5605c482a80f502d20214948801f003a4c340f2809303be04f4194936120ba09c482c8307055e0cc436f906f24c60bcc9ce96a50912176a9b0c06505960a9419886df20de112c9ce80d504b609da9abc4b702ee05229a9c44b01ea017c04a94b70582417c06a9337055e0794828906b20a650dc99e872524fa561c91e9056a67b53b49d784af20d2486400f96a4a677021c2e385c520c64d4c8374fdda0de19e421980eb0b820a7c06984af1fba414402c81df264a416415e905b28ce1f3c32193338dbe41aa992c1df00b2400495a92c5259244fa800c009001640027eec3a51fb94c7e04682192a0d4c6e128872329d94c2633c9308a5bb1f0c828528188ee419a90dc1d303aa1f16828874d85fe417a380c08d0bbe418c02e906d01ae030405e80bf01721c047d580f901ea44dc833905520ba10bc33d82a1052646fc95d4701842e08b42ef906320da170406b80c100720f1403893d50dfe1c0438390650e9a1f1439e876320ba0a841498287046a0b5430680df0cf60d54833841b08011f1607f90670f8a10bc21990630bbe41ba3e2c0fb20aa03fc83380d7017a00e42e0808d2436418c9e884af25020aac156905f20de175c2ee87c5252f0bfc0b39285822a5d6a940c057252e1f5482881d103aa414c82f82ff27d1486e07d905501ae015c04685df20de0ab4906c7d5237f075c83551b381fe432483351b182d205bc0af9050a05f12bc25e902e9f6707840ee81d720a2414c82a93431f663eaa8c8c2c3005604648c886a72eae1b141355191805a00ac16185d704d64e74ae651898f2e1c748bb82ff20a245e60b98148a2ef47b407690630b823f841ce51658c1a0a328b1c5c520d94506158824ea27f003c128513780be03dc06a501985fe40648284ddf81fe419c07d905501ae41842078ddf07961c243df845b226b15c483551218ad6080288cc1d5054a1f5288ac3c507324c9403a510f8366414a886c621051943f604682ab256910b6802906e8827104c7d580ad016a10ac0ab816921fa419c217842d0866418c832906f26ea270483085c10bbe377c82c86ff251e093a87ec4131f5602b405a842b02ae05a485790e9a6ea27cc1d490610b821b1c1af803b05fa4a0482c44138322104a86dc2a30552417498f905a8827063486d841320cd436e0ab842f085a418c866d22320c9432ea2190c9886241aa209c1a302ae054c030842b082642be8189062a15b0d6c8fb5087a67650d2841c06325fa01b482b8033043600ec018933b20c142061cc93fd0b82171c837905904e2574400e807ca0ff0bfc82c5079877a41b283ad051032241a27f9c5c720d93ece81e905d01d600e403886ff251e3ecc82c82a32b0d3ece81e905d01d600e403886ff0f2e10ac83a85c11fe641bc224906b20ca023c45184af097a12cc8289069031e46dc4e282ff20a6417c0ed8fb2a0eb4c2c83284491fea41ba838c03927a940be0b39050a047086c82b822527f12fe682d905720ba0a4c5fc4225803a00bc1138225204603d407c80f720ba088c82d829320d2419c82a85750b06) (ReplayFast.packedGroup 6 0x3a40cc92a30e6e0a120ccc03f20aa074c0cc42d3807e4154074817103a61ce4142c573040103ae01f905502e2074c0759059042a0abc12482178e8e48a40ccd653029103ae01f832901d641840cc926681d703e4194813d01d65e8c1b3803f065208b483685bb076e16ac620819984e20d22075c03f203e0d2201fd06d001e03ac831819904de00fc10b906101be0edc2df8daa842f003c0cc827120ba09bc82b80eb20c6478c4db9069031a414425b83b4807f03ac831906d001e1364835803f23c626dc834924d2f760f0436784b31cdd00fe007819904b203ac831906d04de415c302906704e24174043805f20c20d3401f905103ce4dc201fc00f033209bc82b9061007e03ac831834d20da0edc06f860520ce41ac21d84d920be078c138905d054a03d410b84bd20d20e5c2bc87990f3a1e4c38783710662102436f8473088a41ba0ccd06d01d6418cad490690782306483695a920d21b3c0759063072a419c9339061001e136482f819901be085c82892d1060a007436c8c852caa574464585c320dd085e0ef84b726ae1c9c3d088bf20d50666075906320da56a4834839520ce499c830834d0782003c26c905f008a086c968824120a216a40ef93570e4a1c9c3f887a1242e4ff42e095d120dd051e9bc905681d7003c836808701ea03ac0f3818d136e41840a3905d04e20adc98995a91026111c834842308163f1a0a3c0f520da021c00780eb033241bc0c689b709b2417c33b8285042e051a142d06d20de19dc15282cb20c210ac221844720d6419c34590650846102c0f183c9011e25c49844217801e09bc82b84d920be0a940f3906d010e03d402f80d5114e096482d93430526085c82982d30e9e0a120ccc2c52561051e075818d2acd03ae835800f09b2417c82881df01d641bc15986df028e0dcc3b887830661051e82880eb0332170400784d920be41bc36f81df01ea56a483484b5028e141c3e6856320ce180e81d91fc8a0f003ca38905b01d641bc21f84d920be1b7c83687cf0a0e110c223906720ca19d44e545078f9e1e2c007947120b60234075906f087e136482f86df0566077c02c906d010e03d4989905d0cee4c1432089cb05064194b80835b23fa419a075c00f01d61c943bc837320464b521b9c00f09b2417c836827120ba1e1c834817725e5066600784d920be41440ef906d20de0acc36f843f033209c482e867706621e343214199a0de10fc00784d920be1b7c159905103be41b4ad49069096a051c0cc844320ce19d47ec4199887e003c26c905f0dbe0acc836808701ea017c98988a720ba19dc32188010f96158c833926726f2037c2df8bf8828f56a400784d9019e408c13282630bc21bc47dd8c6a81d7003c836808701ea017c162844b01aa079482994372679003e83680f520b2051c1b990690332478c835800f20c64d4c90c930d20b6007c019905701be08649ce96a50b82132c94d90510e861cf411a82930e7e4172007c37320d241ac8f19061028e4164836808701ea017c2e383b7069a10ec1cc879f256649f43dd929b20b60b04007905103ce4cdcbee844920ce4194283905d01d619ec47d400fa0b241b42e3837320d2478c83083b7069a41ac21d83990f3e49f43ce9229049a003c4474373828e416483680f500be180c83083cd0fda419c222837320c60d343c2905b296e417c835843b1f991e1682c906d06e6418c2e381470fda419c3019061079a021c07a805f0f0a0b1c15d905f20ba3f8c416929b20a21d2c3d0958f095e27143a29052905b4c843a587a1096e563a3c2d05904320aa414084450f0a5f723f6c14720b241b404380f500be0e54831844b26a6416c15482190fda03543c2d33703d20794828906b20be414c3c284b5263648bc30685c10dba19c23f6c14720b241b416382bb20be4174075867b105a48cc9904373828e112c1b9906d010e03d43f69051031a4cdc98682bb04ed1fb60a3906d0c0641841e680f50fda4c3494880df003e4e74b2a817715151fb682c814726a6416c225906d010e05a47f1905d269e0aec82981e5226d180e26e814720b241b44db86cf0c06419c1ca83d320c64d4c1a9905b273a5a947f1921320ba36cc1a297448c0741b44db86cf20b2063482884dd0db6180c83185c7078212dc7488db31cde0e2c92b4603828e26dc0c6905102d241649a992052ada416c2e084af25364b74abc4147a0b241b4043805f20de171430191e3008e41a44db8169031a41443f6914107a60f043a3906720c648a4902956d08860d4c36296df095e1a843518147020655c23f6d06d0c06478c83489b70d9e41640c6905102d2011c83785c50fda415c10a95030e961fcc8a186090c0e418c33986750b520d4c833838923ee521c90049b7808e4cba3f6c60323c641a4836905920de1714158837304e6417433b87ec8c0741b482c906f0b8a0ac41b990612102180c83483cd136e09cc82e87ed8d9e18243f6928f0f5641ec128905f201618348034603a0de4204830906d20b217140cc934b20ae037c4db950307921d2c83387f30af2180c3669542a69706649a55081a0c241b482c85c506e603d433986750cee419c82e827320ae037ca81874b0f421fcc90b9069033215e48359201087e418c1db834d2101485e1e686cf0c0d0dce82c80f506e641bc042921720ba41b42e282b10332)) (q (ReplayFast.packedGroup 6 0x9b482b803915fe55940399055078a079c83190510bbe029c837439b8192002406880cf01c64f3403a92fd20c20f641e2905720d2418c33485df26ea41bc26580a720a10326004825d07363eac064826d20ba41b40718fbb0dfe4f3403a906107ae0f144e590669f770024064826d0e3a20b44a740c987363eac004825d20ae00e48368aff0dfe1c7438880c895ff01b403980e507a20f148338a29a0c2272e902906281930e6c82b906d1f5600e40e7871d105a415407084152aca4144382815d02a61ce43bb820125e60c642b380c8905b079c0f287eda0a24a4c829471183d207bc0f69055105a4142302c0e3054a0dce87a829306e50e6e004803f04e2253a064c6cd0a4641a2004c00901923eac4e5815307350fa636f8a28873702f404240c98012079c82a8181019200240f3905501c2015c83581ef20be073c05e80cf00da1c1438387030e721ddc3b1839b04c6275410d905b20ae4d0487e905d087e10c4174906f0d0a419a1cdc00903ce415483581cf02ba054c50c83190402154ca5f97708193002406780c9018600e401d905720c2086c13282630d8e0bf40ac9086801300241cd90630fda0fa21cdd06d139600fc82a839b20de41440e79023096a417407382a70cee05c4302814905ae1d8c39243e9939600fc82a839b20de41440e7843d07d212d482e80e7054e181438843e9817a4fe21cdd05107d20e6c3f68a1182e63eaa3f6d051007e05c482a43e9817a00740408009a0a23eac1f4800920a10fa60b9905503d2417c83581e520a61fb41cd906f25260fa439247eda0aa07a482f81e520a6088c82d831f1422081c618854715fd00267d580e102de0024837839b0436415c01c806d0dfe1c743f681cf03da1904a1b814480133eac0b780e1039e40140048001000600e484c9057054e0ab47d6d05d28a2416a004c16f01c2073c7d6806d001251ba7d6c8bf00ae073c0709331252a414c15981ed20bd1816257860517f3034405e95590101272e05e80cf20590e6e067826520da4b5483180bd0736272c7d583c51425272e836807d29fa0114b2a80df143d0e6e067826302a64144b2980cf04c6054c828906d04ca17040e781490e4e48a43d0870513963eac1e28073000e0e6a4e5c0cf04c6054c25a895e9377079c0c29054936f1f2c3ce4971a0d205d40c181e720a922fe0c0905503ce1e0e0b990508e7f12f41ce40a7814e07a40f6905520a641ac39f808b02de1e4c7d540a7839e417c15980a7007e09c482a906d20ba19dc07382d70eb61e0c084d3330661029e82f8fab0212022c0008009014e414c0f2905502de01b437f871d277904267d581731f56417c15987ed20aa0794829906b087e22fc01c905704da0424071905c917f41ac36f843f03ca50dc82982b300b2073c94a80e320ba4ef4392878b0666416c11197868fdb1054836473f83da414c835808b0e7e1e4e21f827120da4174153867701ce4d7ca75473fa0d610fc0f690530116073c0688fab01c21d3cbb1873f20c51c467e192a5011a003482d839f0b8251c220ac7ed20de3eac07081cf0e22415c01c806d0dfe1c748358fad095e12f420a90628e231fb48378fab20be1e4c831871120d520b698190528fdb3eac3a7905f20d61b7c07081cf253e1f363c583308f2707cc2ef946d06911c4607081cf017a033c1e284bd08761c4449482b3054a419c837905d0d0a09b4174478d8cee0b5a3c3d75707510426084808b0f0b073c84c474f81a202f40648fab01560ab415982a720b6417c82e94b703de07b482a905120a605bca28905700724cc239fc08b124e4ca4257803b0e534dd48304557856210ac22184470c8641ac833906507ae03947fc855708c11b662e183c524e20e72320c6410bbe1812320c4af005e15cc302d65320c516ae111905b095e00bc156906f20d612f483185df0ae7112c1d844c583de059a113c087098a417c26c905b016a02ac14f80ff2626204c222844120c641bc83285c306a2089c7d58507101e41c482b450785fe41440b99114844f088c13889d5044e12d2262c2a50566131226cc2a1055a131682e906f01fe111498944b7878a171c9e944b581ee09c415b8265010241b402280472caa011c830804501be007c828803f20aa486c13882b7010e05c450f819d18820f241db906720c6177c40991f70bb241bc25784c5029241ac17c872520be0fa63c591c8844f09c493380ff056e41b4182822704ca26ec02280df2caa303444d8c850d9e0c4c8348191143d089e836801d044e086c03e80df0b76064483486d90d9e32121e0c0fb266d07ee217803907ae22d438487bf01ca07ec837867508c2151422e41fb885e00e41eb88b50dfe1e5c224906520d60d4498588a3096612f4257906920a21704068803907ae22d438287390dfe1e4439480e5056e0f040b4818f20aa075c2b881fb0a9a53fa1e0c161236e271408182ff20a6417c0ed852d076b06ac2a683e8872b03940c092c686e747cc82d4371a0c20d3481242d384e23fd482e4217877a40fa0cccff3042a0934169874681d703ac82f803f20aa05c40e9819920b2085c142c2151fe609320ccc03f20aa05c40e9819904e24174073906b097a052495187372241066616180f9007e41540e992670102418400e906b069a099425e85c12aa60522075c0eb20ce00fc82a81d302e2) (q (ReplayFast.packedGroup 6 0x1fc83380c9014e418c004905901a2023c04580af20ca414c1ad81eb03da414482f9325095e0ea2007c07f20ce03240049059039e003c0f381e91f564144aed905e8193039407480c8827b170409e8fab007e4154053906300fe419c004905901a202f41d583af0a5e007c1a9835d095e41942119291011e103c0b4815520a244ac82f81ed20a614e4835852d1c8904f62e080a720c6073c068813d075614bc1a9906520c2023c01d88ee827b002482c82af20be19043698710814f002482c80a720a207bc82f82af00fe419c0f3905501d204f47d583bf085e1bcc0048ff320b104f6004905900b601fc83380a720a2079c82a80e9085e07ac829808b039e07bc82f82af256a4b240a481910279052603f9067014e41440f3905520d615c4834858302920eec2598a8902aa399a0a4d069014e26ec82840a7aca6029a09ec00920b202f4986957520ad029e03f9067014e4154074842f027a417c0f69053029205c4493414980124164151905d00fe419c0539055085e03a44948fab00124164908819920ad04f603f9067014e415421780e9001241641578ff32649029e03f9067085e002482c800f03ca07a47d5905320d6417c07284bd103501fe0a4823520ba029c7d5800920b201fc82881ef20be55d4908905680ff01fc0538fab007e052411a905d20da002482c80bd027a067491d9057042a09343998285803e4a4203fc149046a417483680a71f56002482c80d1017a484482b82150492093414282b10b821ccc831906f003e0ebc342807f08ed05260538fab007e41540049059039e03443a392290e1e0f348288171252641ac8298143029207b408184af097a417c1839063055e0ebc8fb8331005e0d7436f82f30bb641ba1e6d06d014e3eac004905901a202f43a79069079a17042e3873320c6007c1d7815525211d3e004905903de417c0f59053014e3eac05e80cf03224a443a2801d0e7b0a2c82d43cd8e8e1ddc3a5906d014e3eac1e691fb02d24bca1e6c0a71f5608d482e92110fe6272c8364235814e3eac01f905501ce41b40049059039e034405e874f08ee159c11a8169079a1cf43dc905f04021cdc3ba907b0bea0c623dcc1690ace00fc82a80e703de07b48288761a86e2cea39ec169007e415407381cf242a1d1a11ac0d1017a1d3c8e2800920b20a8c83680a71f56033c8fd9291261a037c2df801d003e00cc82b82150e6609443a1873d046a0a4c82d828d084e1884311906f2dbe19dc7c747338b82171c399474f8ce60f32399d1fd20c50f3600480a71f561ccc1e682cb04ed1cce01f905501ce002482c82a3039e02f4986816905ae1d7c3b092a325921ce4100906b0ade41a40c890510f72050a1e6c00920b20a8c83680a71f56073c05e9267010a02049bc906101be05a400f9057042a16fc62083b7079a418c83491f7032247f425790510b8255e412840a7a0da002482c80a701c241540f381e503d24144829905f117e20b497487252452001493e870515fe170483d44158d0a11da053c0a7001241640e7841520c6171c1e289a5055e417c3208fc30da74a0c03a4415917e1052320c1e903de41540b79050882b1054832808f0012416483580a7039e190497a92fd00da418482b8005240a1704961950705523eb2320c08f0012416437f87030e3a516c82f81ef03da1fb220ac35b0012416406880cf0a5e488c91685c1082a418401d83d100e21bfc947929b20b6190491c8489278919062ce86210bc91056911852f08365bb4b0894870b3a254a053c0d1017a4014837906b087610dc831906506b6029c1e8852f20c2106cb7686d308e9029e802906f015a41ac21d9063014e1bfc21b906506b601d40388971006600ec830922308364c54b7640a7a51e02d40049059014e170494d825120b6084c067906b086e0e6e8869064814f41ac21b93608013029c0049055007e079c3c18faa8013029c00481f307363eac138817120a207bc1a4439b8302029e00481cf0e661c74320905d04e241b47d580a700ae0e6c83587050e061ce4416905501c2080420a83950ace414483381eb20a6022c3ae868520de1d3c21f92b48ebb034405e84768c831d740a2c0e701c6032682a803f1f55029e399871d019200240e781ef03da3f0c828943720c6029c0a2906f0c8250fa3aec7330e3a073c3ae875f0ec21c0c39c839b1f5600fc82a82011f8e3eec8314fc7807e0b2c7e183489f77159c004906d0e661eac0648fc70b82177c7dd906f014e41440f7905f20d61b7c21f82a70c853f1e06880cf04d600bc1d5475d85960324004875d1f8e418c13f821b287e41b43c6906e9f8f1d747d5839b0e06015c399871d0192073c0678fc320be0a947e3866920da1704835843b256a003488a4fc79f56181482b475d8e661c740648009019e00fc137905520da415c3c6906f0eba416c11191ed20c601747e1905f051a1884832808f086a44627e1c1cf03de07b482894372a9e41aa399c0c90012073c37f87330eb60e6c7d5803f04e209bc82a905d20ae039c10085671f8603b482d875d85420a4c3ae4fc3801241b4138905d007e4154073878d20de033c2e082570bbe17748318fbb1056277482f905b03de07b4146950920a2414c835860d20ca12f4b9a4fbb81a202f4339867b2501272e83080df242d1e36153878c873741b4004839b20ba) (ReplayFast.packedGroup 6 0x12d4075812a896b10f401580c920ce1104832906b20da0d4429683c5073240743cc905b0f5a0b4e8b283ee82570aa40748fab20de10f42e0808b025503a6837843d00ba0e3c045803f01d2415482e906d03a2039c38a82ad8ec61e3211ac117022a00ac13582a920de098c01080250012035411a8fab05a603e48334235804a008400480d501ae045c08a802b04d60aa4837843d0b82044c829808b01ca03ac095cfe10ded03ae0ee906a81cb00ac14f812b055a41bc072826b01d6414408a8117055103ae012829f0042002411a82ad20de00ac09580e504d6196c06a906d0c8e098c25a9063020603ac26c8fab02e6554483544d9807e09c407c807b20aa417483381710cf60ef454740eb804a0a7c0108009046a0ab4837802b02560394135865b01aa41b42e084b520c602d4055872724521e8438280eb077a1cfc83540eba0ce510c07c90551f5605bc1e2807481cb0ab483784b520c608d409580b50206009400482f101ca1704154906d022e4144835888f279e1c9c83287a10c421cfc82d83bd09b2419a072c2f1055a41bc25a9063046a183409580b5016202ac14f8103005a006c010802500560994072905d05420a9482d905f0c3e188417f83010d4e419482891e502360d4482986411f5600fc137905520ae4fb480c871f0f5a03ac1c483eb081e419a320c173028648a438282b39fc201d2072c00928da09c482b8fab20da03941139066855b12d48318235025602d4055829f005618bc15982a720be4174156906506a2190417f9051279609941388fab20da05cc2e191148c83418c1358263101e170407490571f5641c483642ad854e4174156905b0566417c31784b520c608d4095829f004a00ac004864104d6098c40780e920ae3eac836864f2a12089c96c97b720ce0b840fd93988c8308d4156905b0c460a9c82e82b320be18bc25a812b01560a7c01582f105fe0c0435390510236414c2f1826528da09c482b8fab007205cc99844b5846a04ac25a90650e0219048374701805a00aca1f85df0c3a0bc43804641804a0a7c0108009096a419422380d5025600ac153905d0c820b841314641896a41942238235055a416c311802d05e21e1a25ac12b016202ac081802b0c820bc4388905f05fe4144392906f055a0a9c82d905d28a2415c25a8fab02e600e49a281428e4b00b42ef8573091a464408e471185e208d4095802d05660aac837905b0bbe187c380d7570ae51b4e010802501f24caa320c3e5046a04ac14f802b04d650fc9e54235825608d483782ad0b43490482d45078b42052a11ac1030a0e1114225844920ce418c835906520f208d482884bd111e168691588a2846b00ac095829f0b4209ac08b830505fe417c9e382348b43141c33185c108924194835844b20c604ac14f810300560a3482d82ab20be4c5c2bad3cf20a1141e09580b501560a7c016801b00420094015800901aa0a3482d82a10556417482f913701f63eac82a85750b82175c2ef870120da418c82b880f2ebe0bfc283818102364144003933120a515d633582e504c90aa62eb97a082574164157905f055204ac82d455f856241bc004844521b5136626c82a920b1155e224861d28bd11762e282b104a21d2c3df878f0aad092e31785a104961b1c12f85e484971684317802b0012059ca7286c524ba1792011c5a10c5e00bc0158009004641440b394e5074e1b1492e96de804710cc06485a10b8218bc01780590f86008c82c82b70446095c2f094f120b641b404682ad0cea1c543ea87cf0f6e18fc306860f20ca111ca1c84010912102480d845c80471f0c0648213004e008c00482b104960234047905b20ca0ad410e844720ae44dc06a8fab01f64154128816f251e1bfc97e424b8562016421980c90426092a1e6c2ef2cfa5a3a1e3c2b1097a172498d43bb80b2016c83f90508663040c0d9943681cb0024836808701ca0b8498942358556416a072c44b03f6418a037c0e500dd07ae21982b32569066601f905520d215d4226815520ba075c2c184310192066429785c10bbe41b482c83d312a2555a0ccc44d089641940cc90590bbe0eac1a990610846103c1e38e468333023c21880c900b60a8caab945d0b821edc1d5835320c2103c1e3845a82ab112c00482bb201a44da008d059042a418ca8087470e9648a43d0801120d612cc25e9074802310f42e4839f073a004483581692aa23f94828414985764b3a09ec74b251e1e8437f8399000e01ca074c2710bcd02be04682932575029e161834880ff002414f82a7226e4172007d57920f5002683580e91f56003c03f9067017a00240b49291008e41841e4906c801301fc83380e91f5600fc82a857108620324004905900b6073c053905103de07ac82f9053055e022c37a40a780fe419c21880e91f5600fc82a80c9014e418c004905901a204f40f6905f055e02bc2e083af0a5e12bc832808f254904f6004905901d23eac09e82a320ba484482b821520a601fc833803f20aa15c421880a720c6073c06892930e4a1c9c93e87d1049a17041d7852f095e4194296855e827b414c045943700fe419c21880c90f0903a6007807f20ce03961eb906c801f01fc83390c900fe419c064800f20aa039482f81ef20a205c4835857103da1d82072c07f20ce032409e80af8012416403f9067019202bc0e79568815f)))) (q (q (ReplayFast.packedGroup 6 0x3fa483340e781c6044c829808b01ca039c83181518b924a22073c0e30226414c04580e50026034c00480e701d64df483684cb07b241a2075c70d11de1704074c03b0f29039e01681510751038e08980eb20a5004e089905301d60094010800901c603540e890552886039c83783c120ba10cc06b801320be03a482c811320a6022c0ed8ffc83a3039c837900503a1076e0ed906301c600b49bf41d18226414c0e880e303b6418c016937f01d2416408990530116039401280210012038c06a80d72511076e073906f004a008400480e301aa035c07490590226414c04580e50b9210f40ed905503a24a220edc0d7007e510c81e8fcb1f55039e01280210012038c06a80d70026417c074905900b6044c829808b022e0454072802d03b608d430682d320ca07dc07384d90d4e187c19f905b02b60864990874325924abc3d692b5051206a40fa40e78012004c073905e83ef002408a81170026417c11a82d320ca17042ed81f720c50b4e30e80e70d4d08d60ed80e30026417c08b8115022600b4bb285c10bb6418c0fb856120c907de01280210012038c06a80d701d24164089905301ca10d4835808b03ba4a220edc0250042002407180d501ae004c82f80e920b2016c08990530116045c08a80e5005a00ac36e86e70d4e41ac0ee81db20ca10dca2e852d016e1c5c3ad87cb0f66159425781f5051a416c80a85c10cd619cc92282d720b907d6306859d07de15cc1a8906283b718742b040e78dce0c0c19f40e381d2416407181db20b60864215811320a6022c07280e720c6112c835906f03ba458c96140e781d2416407181db20b610ac02d811320a6022c072810301ce41bc224906b20ca07742968351016e1c5c39687b30769039e215811320a6039483585c903ba4052071c01320be03a40898117019206ac83384410a72039c7d580e301c241741a2905481cf414c064906708824194835852d088641bc2f3803f20aa039c82e90590192419c22190630b922efc63781f504e62b34008905683b7044c82980eb085603a482c805b0226414c04580e50e2a1c5c3e787b303b641bc0fb84470882418c83382350c1a4efc836423580560a320fbc11320a6022c072842b01d2416402d87170f66076c015828d20ca10ac04580e500b61c5c3d9860d281e07dc296906a83ef10ac016801b07de0fb41a78409070e41820edc42b0056112c224906320d64194296835105a5004e074905900b6044c829808b01ca040c01581db002606ac11a872d0aae10ac22584490e2e418c83590650f6614b4a778351063e07dc1f74557846a1cb400981ab0226414c0ed80e920b2022c08b811501ca00ac2ab85c10bb6418c2b1905b051a1834310906b20ca10ec29690168ac7076c0728103005a086418f9015253606bc21a87430a4e419495784070c1a0a222abc0130356044c829808b01ca076c074905900b600b408a811709b21c5c3d982350e5a040c015906b0aae419429694ef063e416c146861f0c1a1a9c1f7835120c6133c2b94557a0a6155c2b0c533080d155e02d860d0c424b3482d44d9a0d610ec21b906320ca0cce2b985571f7108d600981ab0226414c0ed80e920b2016c0458117022a039401680b720d610ec83185db273906ae01080250012035c06480d5088a419a009c11320a6076c074905901ca040c010802500560024837801301ae032406a906708861104831906b20ca172436f852d046a12cc83481ab10021ec44c7882903ef1834146905a83570324833906b0882419429680ad0e5a1f2c0d585610ace07dcacf9054846b51944db8822802741bc089905303b603a482c805b0116039411a90050e2a02dc95a927d0f964acc19984af09b2418c2e4839f0026094226cc4af0226414c0ed802d099641ac83486df0ac64e9483343338226414c04580e503b603a482c805b200a1c543e7927d005a41ac19985c9075a418a199c6df01d24164072802b131e1834146929b20b508d683780e920b2016c089802d0b820ccc36286c7046a1364219843d20ce47dc83144d98c1a1704837905303b6022c07287150f9e4ccc32242358226414c074905901ca00ac146823520b50cce2e0906f0226414c0ed80e920b2045c08a80e500561a9c2ce828d20b60cb68029014846b076c02d808b063e4a6c6cf874725921c3c95a863d066503a608990530116045c08a80e501d20c1417f86a720be076c11a906300ba136412e82a90b3a41bc920843d20b60c7c2ec87150f160cb22ecd24120b60084012800901ae032406a9067088241943078c3289b308d483180e905fe417c0ad83050226414c08b8021004a002426c80d7019203548338441088a419429c906f20d61bc429686df263a3cca26cc23520c60174089905301d20bfc82f81db022a045c18286a70116039426c906f0bb2419c21787150f1600ac196905b0c3e301a2ecc11320a603a417f905f046a418c26c906f0042009400497dd088a035407f910a89b301740ed808b01ca00ac21e87150f160cb439e44b58b8641b211ac11320a603a417f905f03b6045408b83050d4e056c04580e5005a17642b989c1076241bc832842b0886419c83585390de2032429686df135e1f3438a40e9822e0454015826b01d2418c095c5d90bc21a9a074c117022a00ac13582a920de1704131811320a6039411a80e91f56) (ReplayFast.packedGroup 6 0x2b406b834520be04f482c806303ee0524837906b0dde0fa209ec3c50b8e04f483d400f9f56038482a814520ba032483380ad01ae004c00480d305760adc15a906f20b2416c2e2929b0e961e840079063078a039ca31813d06a20d34257816920ca41840b0841b02ea15e4239400f9f56051482e82b720b20aec83785c5056a416c94d928f0dfe1d2c3f987470f961ddc15c905f01c241540649067001e0cbc0b4818f20d20b4c36783d9062e181c03985a9046600cc01d90570482092c830432f802600240b084af20d61b7c411922f0a4e06aa007d051028a417415b9059057641bc2e282b520b64a6c94786ff0e8e48a415c905f0192419c0548173001e4ef4257800300e60f44ab6906085a73eac0fb9059010e051482e80c920ce035c0048061029241bc2e2907b0e961e8416d82348497092c90242358012035c0649067010e051482e814920de204c06a90630882039c1a8906483ef021c0a2905d0192419c05580d70012018c15b8271262605244098fab088241bc835906320ca1b7c2e1835101ce1e7c3e7898f0c1a183c82d8223051907d6a0090528357498c82940e7878a4ff2072c00900c61c1c3b1808701aa4c4c162905d20de05143c640b781fe0522037c2c5100e4162009c06f20c640c4009906a80b305cc03a401381ce416402c82c3002641440f0806f20c612f405b90530236046407281030056223c39387a103564b14046808f001a416c832839f0b824904135862306021a9a0d5c06f20c606ac0fa405981ce4164037906300420094004805901ae03240a2906720ba052415b81f5a0de12d40fa4059a0be01bc83181030026414444787270f424a8c073905903c212f405b905302320164072802b258a43f4006905b073e0af42e0823504d641bc18594250d861b7c4ce40e783ee4174037906305a641bc2e480e7002641440f084bd01ca040c0fa90012589039e03790630026414408182b520b6039c44742d383ee4174009905103c201bc83184bd01ca040c15d81ab258a08d6015808d011e0e6c82d41f7802641440f0806f20c612f40728103028a07dc7d5803f20aa08d483782d302e21e6a169c02b011a023c82d906504cf18846034235828a004c82881e100de418c25e80e50b9205420fbc1450026414407281e125fd05469f1899b073d02de0fb815120de02dc82c801320a20764072802500120aec0d58235226e4bfc7d5423582a241bc009905103b2022c037906300b203942158449088a1c5c832906b20ce1e841a884bd20f20e5a0fbc06f20c640c482e8145002641440ec808b00de07da0a8c23520ba05140a84235846a01bc83180b720b2004c82882b520b608641e3906a846b01bc83180b720b217240fa815180de418c21e801320a20764072808b016e054482c41f580de418c009905102060084012800901ae032406a9067088241ac9e79064816f01bc831801320a2040c0108025001202dc06b80c9028a419c82e931302921104837906b20ca41b42e193ce816f022c009905103b2039402c8235016e48a40379063020607d211ac06f215d07de831805901ca040c05b922903eb223c83541db8886419a0e8c6e9067d052e3b189dc80df01bc835801320a210ac0f0844320ce032408180e5088e4194047909902d2030400d9291142101be009905101ca00b400d800907520eac25785c103a2419c0378fab007e1b4c07c905501024a440e9825b02d24d9c82c406f80de417401683a9091a12bc1d5801320a2040c83581e1029648a40b981450b82004c82880e51b5e416409585df023241bc829843f124d01be0e8906700420094004806f01fe052421641d1a0d6032401683ab0b820ea424684af00264144072810303c210c4962808b2002414c82c81190255045e08b8070835f1b5c08bc005049101be0099051020600b403782b705720ad482c905f20b60ea41d584af0b82538c073c723253501be009905101ca040c010802500120354409913701ae03ec8338fab20aa05bc0e98143213248a4000870500dd038e09583aa80270394081802d0226045408b90530116004c07180e720de0aec16382c1058a417482f905b20b2051418f805b03b606bc831906b06664194a778437251906be00980e720de0b1482c82c120b64c8400980e720de0b1482c805b0226414c163905f0582416c18f8219057641740a280e301a6022c0728103005a1d0c96492af0e564ad414481af086a18340e841db8026039c83782c520b20b0482d8219057641740a282c720be034c0899053022e045407285c10bb6418c2b1872f04a1039e00980e720ba0ad415b905b20b2076c3a181f50b824a6a0fac1db0e86004c073905d056e416415a905b03ea206483141f58026034c99f41db8226414c00980e720ba0ae482f82b520b60c7c15b90590432038c06980e5020600b4957872b051206bc306860f03a3149c203906481cf004c0698117022a00b401580e720b2074483181db02560ec40ad826683b7074483180e720b2004c069802d04b60eaa0e8c11320a6004c07390590586417c15e905b063e038c0a2808b01ca07447d58057087a02dc3879333065d074600980e720b20b0c01f96c681cf0514071801301a6044c829808b01ca00b4835843f01ce3eac0e8906326fe051480a905b057e55a482f41d1828a1724aab90571fea)) (q (ReplayFast.packedGroup 6 0x44da053c05b20da021c02f80130ebe1d6c96493df04a2540c832821320ae0d6c0228030802341b4043805f0012029c82e827304e2415c82c8179015602a40649067016e41bc2e295030e8e1c3c00888130572042482f4011814e4174004906d010e004416d91368023418c053905d04e6415c1389059001241b4043805f02f2032483380b720de1714a81874b0f42004c220906520d6519440b84af20a200440b04179814e4174139905704e2416410a80f720da021c02f800902f244dc21581850abe0ac4157906720de417c0aa83972676418c83283bd06a2543c1cc4185a0da021c00480a720ba05e489b842b04e2416401f905500be061483780b702aa419c831906b077a171c0eb89a4830b41b40438009014e41740bc9137085609c482c805b04e6415c01f90550b8a540c9648185237e4ad20c2d06d20b21714317808f0312419422385e682f3029c82e827120b241b401f9055053e0aec15c82b520de417c82d85c503aa0cb2053d06d010e017c0048145030a419c07c81790886035414f819120de029c137905900b617141f7878d20d61d7c3b1843f25924f8438a40a7a0da0644837808700be061483380f9001205e422180d5059600fc82b8199014e41620ccd06d0cee0a7c0a2803f20aa171410a8251246a4b24149875f20b620ac15f905e832341b4043805f030a419c07c800902f2110c06a82c720be0b1482c82c120b6004c3a2910e82f3061483380f9028a41b4043803f20aa017c0049063033205e4837844501aa0b1416082c720b2416c82f808d04320754818950682f30644831818520ce41b401f90550cee0a9c10b837123f605a483581d7097605e42194217830a419c1378fe920b106460c2906720c606642b38190833303e4836808700be00242e385c320b241bc16292ce8323418c0c89051030a419c07c906d010e017c004903103320234047818920b6419422080d5114e0b042f34199807e41540cc905f054a017407c814520da44643ad84bb0f1a19ccb56906e8333017407c814520da021c01f905500be0024809934920de19dc153843d097648343ad4191859600fc1a4803f20aa074c0c2906701f20514836805f0012404c0c890590abe171c81892888323002402f80f9202641b4043803f20aa0b0c06a906b088a1e4c8374185807e41541ca9059030a41440e9817120da19ec0a2803f20aa0c74100873b0ec62774415833320b5061601f9055072a4164836867b0026002418e819102be486c17f905f054a20ac0c2876520c61efc217821683230c7401f9055072a4164137905720da19ec0a28169032241a41e986cf0332418c65c87bb0f7a1dd43f787630636182c11882d8833341b483483d3089a00fc82a906b0b0610c40eb819912a22534259c86520dd0e56836867b007e41540098009054612cc828831d096a418c25d87650f7e541483483d3072912ee0a282d6896b0a8c21783bd0b8e40fc3dd92b325924dda259c2a3028a41b401f905503a612cc831842f077a3f4a259c03f20aa074c151805b20da19ec0a284b3219249da259c08f20ca00fc82a81d30546488c29784af0b824002219c14504010fbe01f91bf20a90e5e22482bb226d061682a80c9089a004c0048161099641a48358583030a10c4431885f0de90c7601f913520a90a1e21783b326a907de01f9055085e41ac83c8571062d045e8319059054603242158ff520de1124832906b20f2045c7f989a4822f075c0f0905520a200fc0fb8fab11461e7c3d0927d0e12045a111c1d720a902be165906f08924194835907906a2023c109805d019210ac0098009048e086c111905720b60a8414983ef015e1c5495a92e70cf61d449598287072e0e64308902f097612e425e93d920a20c743a643ef81a600241e38fb287d3417433d81450896111c837906507d2086c11190572882416a1f4c44720ca023c835844b20de0514009826b04ca0f1c1e18fab007e41543c9870b20a10f0e1eb83c2878f07840f187c48787015c04782a708564c24477840f00660d4c91343b5a0d610c4064946d20ae00e41da844b088e41bc832906d07ae19d40388faf0dfe1c24830871d0f7e0d4c230856d20d20eb425784cb20a207848bc43b5a01a0cc6004834d262509e682e95b30302486c0f9814500ce004c17f830105f209e4828819b0662420c422825d10d90cc600486ff0e3a0cc40a142798302486c0f9814500ce004c17f830105f241440cd929f0ec61de418c83b504f2420c1e0c6ff0e3a4a4c0fa43b5828a27741cdc5f520d90d3607d905503020d321cac83120d50d3683680ff20ce03ec82a80d707ae01d43828739072a41aa199c2232486417a197c2a30e064b240d74317a07e41b2125d05103be3fda120c3c3079e28a2119d20520c105262cb85bc827b1d247d540e18f12417a056c06101c24154033814520ba032483380ad0156035c0048087001e0524409823520de418c835879f0b860f1493e87f103ee04f483486cf0db2181c0198005007216a4128905720b2086c1368240827b038482a818f027907de0098009095e12cc0b0818f20d105d6835878320a2021c0a2905d0192419c0048067001e204c83183c5015a05d411a873f00c6171c82c4175878a1e743d092290e1255440018072827b021c0a2905d0192419c0048067001e204c83180e120aa) (q (ReplayFast.packedGroup 6 0xaec9a8400f801e00447d5806520c60f144ab800f00ca018c030838b2c7a003c03280111f56418c1e28912801f00fc837808700220024011905900b64c6406a905b001e0ae4046929b20be4b24802945b20d5008e03f803f20de021c0088fab00260024989842b0046418c04483c5015a419c220822720ca41ac1a880e70f421c24064880f20ae00e4055807302ea05a40af40c980223eac1a880e70f3a1c3c04783c5078e1bdc0ba82ff01c102b60088fab078a021c00980c90156415c407821b0d8e421c830828700761e8438488b4804710ac15b808700260024409844707460e9c833906b20ca02b4019922704be008a056c08f00223eac15b80870012204c83383d70cea032402b88b50e0e1c2438187f10f7e182441884610d9a41542b3856d20d2148c0c7905103c207ac822407f810e00447d5800900fe416419882b728da415c05680ab20c6204c1da9066815b00447d58013001205d40568169236e05840c382ff0d9241a482f84c705a6037e92e8264815700447d5803927aa419422080a783f6419a03fc03f20de021c0088fab00120ac402d931901aa416c007929b251e1bfc03f9063087a01f203fc0111f5623ac0088fab01d201c202dc2b1010e00447d5800901a610ac02d807d20c6204c833867508ba086482d9451042a415a03ec3c50de5016e0088fab046a1e7c93e824e807f021c0088fab001202dc15d906701aa0324215844b0892418c832906b2616023c3cf92b324fa00fc9ea803920ae51b482c945b25363fec82f403f8012021c05b906700223eac22490650896418c98587a10e121e7c93e906b08560f5c064803f20b2177403880111f56004c001803b0072418482b880f0436421c17e8574807f004425b8faa8023029c2e0803f002201f482e4011814e170402d9063002241b403f80ab20cd01fe01f80a70b82016c831807f20de41b4043805f001210bc1de867b022e0b1406a844903ee41943dd8351201d00fe053807f20de037c82c85dd0bae41b407b905d01f2419c33d805b20c60ef421785c1007e4154004814720a20c7481f87bb0f7a4acc3b1839d105612bc0aad29720bd051e06f905920da03dc82e80f920ce016c83183bd085e035c05385c100ba00fc82a805f0026074c0a3903f0f761edc9598399050e0e74006835120c21f5483280470b565dda0a3c0f9063a419a06fc05b20c6051c83640a780b6418c83680a720b2037c0a3c0f701f24174833831d0969037e02d906320da029c82c85c700fe41bc043803f20aa017c00480df022e417405b839720ce419421783bd06a241ac1cc920f1061045e82c805b00fe41bc836808700be00240a380d5088a045c8334147a0da016c83185c700fe41bc01f905505820b1c82d905f253648cc41540df80b6418c83680a720b2171c03f906f010e00fc02f800900fa417433d9067088a0354163834880fb016c831807f20de00448368087007e415402f8009016e0e5c8339065019210bc1de835120d60e640eb85710f3a4acc39c87bb0402116c0b4840f008e01f2053c07f20de004401f9055058a259ca3895d11356486c82d801d20ae0204046805b20c6017483680d701ee03e482e906705420a4c217970c80b701fc837801100b6029c0a3905701be416411295d081bf41b403f906f02aa417402d80f920ce19ec06f4147814e41b403f906f02aa417402d80f920ce19ec05f89ab20b2037e15180df0f7a1d8c25d40df814e41b403f906f02aa417402d80f920ce19ec0a2844b01be0eaa053d06d00fe41bc0aa905d00b603e4833867b028a021c02f80130b82177c82c82a3014e1d7c3b292c90f7e0944109821520ae011401880df86a60d6c8309065079223ea053c07f20de055482e906d0bbe4164151805b01f2419c33d84ba80b701fc837815520ba112c008906d010e00fc82a805f0012035414f82c505820b1c82c905b20be086402d85c104a24b243af9341028d016e01f905500fe41bc163905f03aa0b0482d808d02aa417483682c520b2016c14f81450022029c833867b10561d6c86487d480ff0044836807f0b8217142e1905920c605e482b89ab017e037a0bcd06d00fe170c83185c520b217040088179017e08941324179a0da004403f85c10b86418c2e280df20b1042614982d481bf02049fd89e4814f03e4301407f814e419c836807f20c60044055d26720c20edc008926701f241b49bc80df1882595462140a780fe418c83688f520ba03dc33a80112422274c1b8407f80fe029c82e803f20aa41ac22190670ae20044055858118ed02ae22390650886419c060801120da48444e980df0846103cb2a8c50814f01fc2239065011e00fc82a906b03ae110c833857120da19d4064842b018218bc00882cb054e1a2c462845f13a6103a03fd06d010e0024053905900fe417407b931280ff00440539059204641ac83686770596021c03f862f002200fc82a805f001210fc0eb80ab20be0b0c06a826301f20eec833868b118e2192055c43f0dbe20ac32187ab0eb5029e836808700fe00fc82a906b03ae02ac82f810920ba051433b80a71055042683580ab20be1b7c01f905503ae10fc836808700fe017c00480f72632416c94d90150e8e1d2c06487cb0f1e419c321898f0ce6183c23b90650ace4eb485640ab887e41b4043803f20aa00247ff905d0572) (ReplayFast.packedGroup 6 0x418c7f9803920ba0a8c0088fab0016418c009800902ce0584209800501ae01f201cc00500220d347d5400b802600240b38161082605a400280c100223eac00580ad26ea00e40808ddf219900e6009800902c205a40b3800501ae030405d80111f5603fc874905d23ee27cc86d82a50b3e1b1c0aa90588017004c0048161000a0044005800fa886068a005c013001205840028011001e002c82e400f80221134009800902c20014165820b0201002e07d81a2800b00447d580130012003c038906300e6419c0058005089641ac83781d703c241548288039011e02b483483d50ada3efa01cc00b00e2418c83581e120a200447d58013001205a40c38161099641a2002c08f00e6419c037807120c60194007803920b20a8c0088fab001202ac37f928f26420924127905b000a170404a89c126b6035483290610582016c83740ab811e01cc833807120c600447d580890e51023e00592dd00e6419c037807120c600e482c800f00223eac265906920d60f542b6832f0f760c5a005c07320ce01bc007803920b20a8c0088fab028a023c830803b0796022447786ff00164a3c124408f80e2418c1a9808f20b60254039906700e2418c032800f001202ac1d5943b01aa0ea482f82c11fb902ae0088fab00ae003c0a2803920b20a8c0389063088e4194835945d0eb601cc833844b27ee41ba047c07320ce01bc0389063001e00e482c82a300223eac0a28057011a405495a85c10e0602248308353273a12ca044c03b079622d2039c06f00e2418c032800f0072416415180111f56051402b8009088601cc836808701aa0b0482d808d01124ad480a87030b824f34119408980e601c4831806508860024836808701aa0b1c055407380e2418c221806500724164004808f015650ec82d80730f5e4b24990407380e2418c22180af0b820eac1a5808920ca41bc0048065011e02aca1d905b002610e4293807320d502be044906520de01c483184430012019404780ab2876416c307803920b20864037800f0546004c94d87430e964abc3d6878f051218fc339847508120fb429381a90355023e0449065011e02cc007803920b20a8c0a2808920ca023c0088fab00ae01bc38b87b320de4f7c3ad807120c6110c07585c1240a0eac4f9824120c20d2c834803b09964a54828816f015e4152059c06f001e00e482c82a3028a4a22055d05f03c641aa044c07120c614bc2e0803900e2418c007906f0112417c0379059054600447d58145244612bc9929051099641a483581e320da0f644ed408980e2418c1ad844300de01940088fab001e00e482c8145001250ec82d91f70a5e1704044929b263e4184947803b0dfe1b5c1e7906909964b72037d06b001e00e482c82a3028a00447d580ab00de092c82f807120c601940048431087e10dc833906f20ca0b1c953406f81564144215807120c6019400780111f560024802906f20d610c421b906720ca4a9c297806f0ca64bec82a40ab80e2418c03280111f56003c01c905900260024055815f02c21334265906920d610c421f843720ce41bc832906d201a0d6c95383d90582416c990928f0dfe1b5c9e6803320c25bbcb379204815701c4831806500223eac007803920b20514009800902d2104c0b384cb20d241ac218843f086e419c837906520da4a9c1ec807505821bfc9cb905a80e3004c00480c9016601c405584af02c2104c0b340c9807241647f980111f56003c151814500fb01f483640ad831e0582055d031001e00e482c82a3028a029e7f9815080e3003c01c9059002204f201cc00f014e0b1483780ab20ce00e47fa90628073029c162906f001e02ac8338679057a416c14f8145059600447d5906d0d160f5c623803904b6415c29780ac807300e414982d100e102ae05382bd20b60b14837800f028a00447d5906d0cee032482b92bf01561834307875f20ca1c0c80893cd20c1032600780a7058a41bc836867700223eac15e905b00c6004c10d80ad01c223dc83083d10192311c85c852f1886170c83140e180223eac162906f028a096c29790630f1a0f143b18fea819300447d58145202241849e6814b0e0d02b610d800f00223eac05382bd20b60b1483780d3018a018c00990650c1e03949e6906100a600c41a9835920c618b41e285c3188a096c7464089811242e480840a7814e02b483140a7814e419c03180090886403406a40ad80223eac7f080ac815f0a9c2bc82d70ce618c4238840907d502b6053906700c641b4007814500223eac004808701aa111483782ad1fd5029e031800f028a0b2c0088fab00ae002483680870cf60f5c06a842b014e0fa483188f520de02bc224826b20d641941e3808f015a414417f8de920bd02b625e85071146000c3d0870900fd029e0088fab20da0f5c007867b089a05141658013001202b483185df088e0e9c837868b20d64194623825d04ae059c05383c2815b17040088fab001e23d483784490cb64194985879f0ec643e42d040ab85420422007d05d001e41b2053c1e120a1022620d847480ff0efc45a407383ba06aa02dc44d0796102c7d7834f116a18c437f879107d500fe8d8905480470f542b693931169003e0088fab0012021c00785c100464164031833128da415c01f90630b8641bc05b80a6807f00447d583b503b5008e0078087001217142e3906f20c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17920bcc4832819008e2cb8033029252cc10e804b004505d6bea939482df1afc33186e882c71ad425f85ce82bf0144afb8388813302647e29113053244720aac35f07510546015802f2db6501c1c4414b9a4634641b78d1a81df26a4077812502522952077cab102463522051c0ef0145051e31996fa828b0634183413d85065b4208bc20b24b1042612c83352e89040627683932c964952075c5b7271e1664b0040e986be0eb2073cf071f190016002958301ce17fc2fc8f8e81cf560c7cc85a92b065c6a072c0390bfe59fa071c02f05160a44160956081c3011404140d7adf216ba064c363080902d616e9108816719349c240b186fa12aa02ac0b100aa1abc354932d0dd60ce46ec40b18d5e1ab43558f5f1e6637b47b480b115a2055c2888c7323de58da058c6ab062635ba057c04f008a067a02ac6ab00aa3d7c6b780af01621aac0598c7281631aac6b786ad1ed237b43578f3306262b4463982e304ba09dc13e9257043e011412140af8d5631cc3558f6f0d5a3da46f6825d015e35bc3578f330c5e1a440598f651cf602c435280b50b5a1f64405867d089a0c4c568820d25c902d61b3836d1dfa142425240b18d5602c46b740b38d561ab47b48ded04ba26cc3578f3313621aa42ca87eb01665bbc11c827b008e16ea059c6ab01631abc7998ded24ae0c4c56840af8d56180473d4055815e02c402a83391bc5015605780b11ac61abc7948de30626015449d8c6c8163198c33280b105f64e54a5f891d1236372419e94db2e2d02c635794bf1bb102be35694bf1bcd02b62a58b76815700b400f8130814f025c03182c52c41001e003909d21220a4c84a408f811e42d40be8fe6811f05b40b98fce8117153c7a840899e5a154c7ab407f9eb63cbc7b7407da3f215ea03ac69d0d4a0c2a038c07115e901ce1c985d080e30c4c6cb400b80c6002a037c1631fad016e24186ab0afa12ac26e805986ce4c8a02bc2ed04621fd4141959903820bda01fc481227100ee34b858706f65064255822d2cb900e62ff85b280670fe43154023814202fc07988090519004e5e8854b2c8d00462109301084d003e351869b061100367e88177030e05fa004c2c728ad001e0039187052e459a003c299052a4582002ce87289a3a2474d40038cce19bc224862a8003000482880111f56002482a816f0006001406b801300724174152800720be418c83683c5078201d2004c003000a03ec82e82a520be0a8482d82a720de0a8c82c80b50162000482880111f56001c83180090dfe594c8c44009800a510c0088fab01f641740039063077e000482880d700b1001e00182a520be0a8482d82a720de0a8c82c80b501620004828800501ae030405c80111f56004c2ef91ed05f20c04b798173095e420c8c486fe8007001400390cb000e0044004906520aa40c4831800120a23eac011905900061bfc38e928f244614bc25785c1227e2042004c43720d5000e82a802320b2000482880111f5605bc007800502020034003903120c6035c036800900064184902956d0b8212bc6d792291021008e00680072062418c0119057043650fc2164023800241440088fab02de003c82e800501ae0dca007c00723660012006c007001a4164864800120a200140088fab20ce510c07f9055100e4172006c00500223eac8649067288603fc13c9054800f000482880111f5605cc006800120a20764829800700265002006c007001a0004828800501ae00447d580570e410036009808b03e900260088fab0076001406b80111f56004c004808900da510c01f4007a0be001c0459053002600240d94007800241440ef80111f56001c955905c8017086c8434007800a035c0088fab00ae000482881df256a4a8c009800901f64154981910e800300140088fab069a002c0039063099641a482e800120b20a8c0088fab000a035c00783d520ce510c006905504821ce40c185c11b5d003e005800720c641ac265906900223eac82e800120b20cbc39b87bb001a419c218856d062d0036005800720c641ac265906920ba00447d5800501fa41540c181d70ade10ca003c0070dfe417400090590546002c2578ff30019001e82e800120b2002c257906b054600447d580050876003c0eb9055288640f403f81af000e4eac3a5400f800a035c0534001a0ba002c257800501ae02e40088fab00ae004c004800f02be1b2417f82fd20be0a94011906300661bfc841818120d6415421d83c7288640f49b2800100fd00ce011906300223eac82e80090026003c0af82ff20be0a9400584af000a035c02b879720da0f14835843b078e5652006c00d20d5008e0048013001e057c17e800b0d92001406084cd06be038a007d05d0016001406b80bf017602e40088fab0026055c02d906309961334267906924ba41ac135943f074a41bc018906d087e00cc33b8023001d016e0b4800501ae00447d5805b0dfe0aca02dc7970016055c82e84af00223eac835843b00b60a9c150906f22ee416a02dc011000a02fc00685c104d1003621d8797000a035c0088fab00ae0e741cf83bf001a510c11187d48017001406b80bb017200447d580130012059c0b081690826002c831803920ba016c82c82ff060a0bf482f82a521061c1438387770ec60c6416b806f20ae086c843906107364f22037c169002218147d5405b8016) (ReplayFast.packedGroup 6 0x4c3c159903889d70decaa344e5821e128411744e18b36086c2dc44d99202184a0e3ce291dfe152c5e441bb9626151c64f40dd81ba14aa0a5c14b1a8e0da469b40dd81ba071c0dd907688635b2c2188d6289a7134cb8c957d1905134e648957b1891133e7c495eb1e09131e2a1853b1ded130e72d853d1ce9130644f88a10c6622a225fc6c909ae44ec35284b68977479425544b7add2445a131c2c504c5060e3578182896b1a9c247c491091e00c2259d15f22ae17248a74461822244f222fc59706e2075a22ec4a12441116e376857f001215ea223d13d13c616f2221c6bd294910fe2a2854d24e510f6237868c88733ddc7a085531f3510de1898d80886b3e047c1434f869e2e542a38ecc886711248be44319af615646aa442facf63dea216c5510a9e39c2215c5a30b4a0af2211d1b9231a183c8da441f80be010c30c4419836204ea20ac54d0a922dca209c48909a9103e2a68a94881728f45208a391466470c5174405995232846528c972386326a1f7c00121ce0a5487643edac2e152c2a48b9687d70fec29a43e9aa36460a1f1c3e307d229cc2718a6487d3139427e8de087c7298c6e384f11ba907160e2800087b35ad465443d5895e5afc74184eb1521077e0f581de81e311a4347842501e20f1a1e9d6bf158a39bc2808f3a879f1a7c35185e4878f109485b8420878b14f45e243c187822e5a1e1c5f30b121cd21e0c53f17890ef61fc93ca82ab05542f643bba2721a84a0c43b585e24cd2169c5411ad50a963608353288a0eaa0dbc5411ce504ae240947d0a1a0a9415e8353094903d607a9378823706dc08d802d0d920b4c0da81b901a25ccc0f6812b07550e8e67e854116590e7e221857a873b292c2a589ee87372adc2a58a06873327bc2a08a4e872f00b400f8138872b056c08e4373802e008402f886086e319749e542c380ea0b0c10b435f818a5bbc1af436f8a2249921b1d19f13c50d7e364927b1f6d036606c947a86b715046b741298252487409281231a9d04a655b8a070252296216cc50905b2521a1acd6931af50d46718854716d90d3e2a2854d179d0d36b02970e86973c245d543338a9658e2095c12b06210cc6234868e865f0cbc00a41d38562074c9dd432f96d604a470e432d891204ec3609494864f2204a9341d38912074c09d40ed81da09ac1628838863b5364298431b891204ec36086ed2c160c5e0f68974860b52f416ed3c302750b66afd813a85af1224996813b0d82500c9e184db297a1964b0842d5ac062f62169c119036d0b462a68bba857f3c1c7b842bd825a04bc018400981fa002215ac6b32c9d0ace1de895a85630fd499342718d4209c2157c4351fe1077607f81dc80ab159c02a42ad832e4ab2152c50d21a50a8636287ea853f1b74b92426f8d9a09ba149c6c127410a2624090c2850f017c261427985e25d72138c48f2dc509be3558f4a84b70754270425785de5a3a128c5ff190109061a9835d095508d67328e7b0aa639ca119d2232ada1092117c04f2495089e098813500a2269a10cc2050691085e34e959081d31a6c35180e883e71134341414184ca51b42cd85b8827f1cd41b596f4802b00546ba412187264732035d1752706129a034d4a30da100e62ca9418802b09046c981f31b221aac09084dd027e295c01c82191b1e240c4838141296a207c412881d0fb21ed43d386fd0f821a0c33e86370c72085c6bf82271a7615246a585091a4e356c1b5873501ca0f8c34a858d0b1e01a40358015098215642ae8d692596500c1f28418844f0484119850929a6304401c82191b1e09046c984dd03e63644b708d87027e2d042a08d692ae6120cbeb89c5044e08a46824227920a24240f680d5066a341210bc1f31b2209046c982191b1e00e409084dd2dc2361c0a094b5104a1bf433e862f18225ac46824141843205040f9c23502410736055838682432d042a585410af635a40908d4a82835b146c8413fafa608ca090c9a72022500a01cc44d00722d042bd8517042d00e61138d4b0432363c226857b1a4e114c69d8b4109ba09046c985151b221804a5a881f0efa1f642848d5b08b2113c2c08a571206241c482890929a608242a08d692ae6120ca0181a5138a5f5c06a829f027e047c09084ab06ce0dec20f8d7f068e00e42d68ca31a2608b411786970b1a0c9c00a8fc4827f08646c782271a9611342bd8d2708a634ec2c08b410a2a36441208d9309ba18042a08d692ae60694a5a881f0efa1cc43ec81f3039a0944b184015828204fc00a42518432363c300836706f635fc01c85ad1946344c14b95ba849707b40da4241a97e3412004c445001106be0d784a4846b1454119cd4b044f152c5a04225a6d254fa111c3470d1908665a0854d11c634ea10bc54b1a95085624280ab2e0d08061bd953e83f71a9417781b32f5907de1c4804d084907d62d79489035507ae0f58fa10c763e920f5c6330c6a3e7a0efcfa31f5218c47d341dd888a10520edd3b30a69076608a82f283af18ac31282c10cdd07560ea84ed155107560ea84f109fa394a0eaca8309c62a120afc4a302bd026604c8fc520e5074e9e184d283834f6c89e41af8af6481c2bf41ab85da0bda06fc30b061a0b0c06f41a9858609aa0ccc5471639064611887d90ed25a442d7418d8b0e1a44a478626830b00cc350886a830713a4b7f417f801e)) (q (ReplayFast.packedGroup 6 0x179c22487188f1f15047b0478d866a0b6c099478b85c20d2215cc33504c20ae41a447878c021e1c272478986262aba3c3c6010ea22decbe9854b24a11e162a5853d17790ae636382b9057605fa3c1c2f12f791de66be831315b91d9655f83131aad1d8eb349358886f10dc5704761829e00c23a8c7510ec2180439647618ea2151c5ec475f84f25db232dc0870d8e09744e185e505b60b8432d875f066e03523afc08704fa0c1c170815301a91d6e30684b68ea339f43008f768e9f1834353474d969615346d1467b891619ea38acb190a9a32da2b6c56d0e2a2dda3a5ce4b0a9a2dfa3a3cdb30e5f1c445a5872f0e8d1d265a587478a9636920d7c481035d1d0e28493a2835f521c28481ae8e7f08d42a885591ccd1cf60d295728e770a0c0a3473993aa5cb239ac54b16951cce32d865d01a9080ea8c82028e6307b4ab945db85ce4922101c5db297e1c44a5f82030e5f5f4c2b9472d8a8e2dea395c70906911ca62a38b82865b1434196458d86ce1632192c32906491c9e14080328e4b0b8416d80d48e470c4c54747219f821baa22dc45b0dd11c7e2be90b3044d1c5e35284968e2b14fc5b8402180420c1a388cb4b0a8e36a2387c0b1006105b60b9816d1fa91c361a286ec8e170c4c50947098672220c31f47078cd61bba381d04b02e644c2380c22d000d13962728a8a8def34ac52384f11a391bce2788e428de339fc29d8e748db309ec9c382768daf09ec13b8047270d1b4e73f84e91cd5055635086a502a91b3e13f825504851a5e2f88c4282eb0a4c0ba44e58626348a00bc01709c912ee00b84ba897f005c25f44b5802e12d2247c017091d116e00b845a896f005c25b442b802e10aa095c017025508be00b822e857b005c15e435f802e0d7a0fdc01703f5002600b80088d2b005cb154151802e0542345c0172add19ee00b970a8cf3005c48540b3802e02ca0bac01702e919de00b92a68ceb005c8434665802e23da05bc017016d198e00b8fb68cb3005cbaf464f802e5012322c01721e1190e00b87c88c83005c55e463f802e5f5231ec0172fb918de00b89348c5b005cbbb4623802e5dba310c0172f21186600b924e8c23005cb88460d802e5bba305c017280d182600b93388c0f005cad04605802e4f72301c0172489035600b80d48063005c01845c7802e47922ddc7f70fc916ae29e85491c89080ea8c82028b3f14ccb9585348407080c05684150b562dcc2cf85471cad16ae0568203082a167c2e345a18d820c12101c0ad040616ac30185a10b75180e05685ab0406171c2d0d0bf0b41178611881f48bbb126c0c845aba97e16ac6d242038406176ea5f8db28407080ca5f8db08bb3150c74042038406175e2dd85c78a96150c5bc45c38596578a2ddce570a8e2dca2d2c5872a61080e00b85a50bf602b420a90bf29a605bc10184630b761f24bea880b101a1a7435486c10dde1fdc410940d0a6218bc36883e50c263972101d4bf0b02080c2bd45bb802e534c22684630cfa5f54a4944158b56105472045ab8a9615245b845a59cb2152c5bd416f802e1afc0b787c88b43005c35b94a129a60cf43e496d303b5167ea6794bf2c5e58cc101c20d0405163e2a58b7c8aeb0ca488d457399ea0c4c52f40ad815a39542a08b72815b14f4056456fa7ea184a249c02b092515b62a685411c89158e1bd80228abf0e04a6f84aa8a270fe49f885348a173984ae28e8a895f005c247894900610f4e35b851507a50f5600b934687a7005c85f845b0dd10dce1ea83d284071484360813b2ef252f20fbc659299904de1fc940d0a6a12440d940cb83ee202205dc37509490196af48601288e5262031cc8506263032030c0ff2625017e085816080434a140b040178196005c010891900c2143c28596e68043018435e8512802f005c06580610abe080a00bc4af01960184010801710f604dc1b9883f0a261af445880bb00ca018c02f88b880cb018435c80cb00ca5484434885310de17dc87d45138daa01821b9c9450a962212065c0610ade144c06543278b2243fa101c6db00c107f67f681812221018600b802103fa04c42b9832703fa0194031806106e6212c4279513042e200c364820309ba135a1b9c017004207f409883130ada018c030952106e623a2193c56d002e00840fe813111ca15d400b802103fa04c403180610b1e544c10b88030406137425385628407018c0308327060e0ca42b682e303fa01947ae82028b1f213c4254575802e00840fe81310ae707f4439856d00c60184a908345060e24aa0fcc17103f115c60b9817120050dce1a28306864f0dcc0fec3270ae615c42b681fd122915b62ba96d7064e018402f856d033622c41a191288adb06542b64573aa8215ca2bac06300be09f41b9456d80c2017c0108017033655042b8813886e715d4465432780c20dcc2b6832701951636b3f85b28b071b9c1a44575915a0c4c421457380c2017c106819a8ae3032c2868326840721cc43788772bce21a20fec341225102a610180a903f915be28d856c817702ec03186db05c6146cb8e456d80c2017c10681a08ac7158c42c84e310a91596a0f94268ac713f427889768abf1454285887a8abb18c433e4557aa621a84a06452d8fae1f843bd87590ede015a295cc49190a17cc64542b38566411c4de91c08a0f077c8d7409d8c4a18ac160809c8567) (q (ReplayFast.packedGroup 6 0xc36364921f03d20886bbd85b881eb011426886cd0012021c29285232f5e0dec27585bf0b6e5f1c02795cd0c9d0116366800904421ecc28e804505c6178ca114045810e0024022837706fe183426880f5010e16e430586a10d361efa07ac04501ea499c908868e81eb1b34004804506fe021c1bb92ef04421ecc28e81c101ea4f0c0a9823b09c213441af860d2e3e137c0d1830d0d3a0c0c23288050cc602bc39f4663a28e46b48c08745233511961af86cd09be147433980870836119429b860323421cfc77985430cc50c361a1830881eb067c07a819c83d30c3418584e12ecd0116366822100121ecc28e80870b7e16dc351869b008a590c3278783029e096497581a10616067c96981e90f8b1c2c214404589a200242db869b0d461a8404380450c9e1efe0a780de808b134411080090d9a1ecc28e8044815f4f0c29940458b7e011402785b70b36021c05781a302a61edc0078335068a1c2c34747b7aba251b434447b3810e1ec6bd7837b09d616dc2cd82bc8f23143401f431189c20c42110c00909a208823bcd76909c2495a385c46d08ca0352331c5f918ed0d7e6468c4a844308841bf837702ae021c1af860d0cc6119492b868f09c20b8cbb3422182ae16fc2db938f04421a8cbd19769066a0b8c93094228cb71cfc62544d18d9a0024a9f953500a61654363808709a2196cbd78679ad4e097c3ce465b8cb654d4112941f2ef650ca32dd53f2a6a014c2ca86c706ee5a9cb61889289a354fca9a80530b2a021c32d867909a25ebc240865889a31b1c1c2941f0a4a0e942684679aa7e54d402986c7010e19e412f92eb0e165ebc70d80308e1754d4a9f8053070a507c1d294288cb7021ca9f953500a60ddc30685950d8e50ccba5800b0cb60c321afc0870c1a055ca09835f066e035423687be855358b415480f08d2f11bc34746958a922e4227bc54b17a910c6b16846925da03c2154c62f14a509c634a80d508da1a3a113c2270af90026138800908620cd419b84610551136e6c6831315d9118617180870d1e508c22287908863002413882a9072f021c17186890d1e0d24099844501fa082406a817f858a5c72004c17f00120e5c3bc85f909c90d36218910085ff303c1898a2080130d34138846109b60cd419b82a905c61a3c04384450012035407c84f704fa0bfc12a819b025e090a26dc34d02fe09c426d825088c30d34138817f0d9a094417184610a3a178e26d868f066a257c043844501aa045c07c82ff04f9136e171895f0692136c61d82c502891186138817f04a20b8c4af834d0d92055c084868f010e111431e80d501f213dc0cd804f08c24d6226dc0870d1e18f41a4442f8902136a1cbc5f10bfe34941898a8c86df10bc7aa434d84e21a2417182a982fe0946128869704a23102115c22b0c5105fe13880870d8e0d3438582a902fe11bc233820d0572035419b815312be5e8c3cc868506de178c28b8bf923ee0e5c0cd4799833a068402191fe82ff05fc1a685d70bfe25e463a417f84e20aa40bf83370f6211143d9846d0f311ec60bf833704e2021c3db87b082ff0aa4385834d04e2021c3db817f0d0a194c1a4895f0c7905fe363808702fe097c09587b908da1ecc10281532f4601d42f187c326ea488c93684268f7311cc98880ff06911ede13882a908ca1e62154c27105520cdc3dc42a98e160aa42efc20d0b010aa6363870b04e20aa434782e705be021c3db80d5040a054c343830b00ea0c1c2ef82f10f8a49b44f184290f311f160a986cd2e820672154c70b05521eee28b92de8f6f1edc13842a984e21c2c1a687bb017a0cdc102815300ea1f0c15487988f87066c4e984aa8f7f021c3dec6030d1d1eee13887b9810e1a3c30187b78ca21a1a250d431223e55ca154c6870ca21a3c17387b3066e021c154926d08510aa6363805109420dd430682a906111ed632883a70bc51ece043860314f603523d8c6030d111ebe24497328863294418984308e170d3438547ab8c8e1a1a385c0630bfe1c2c60140638d9a018c50f47a189061a9a3cfc04309551e762e3865882ff1b1c0bf479b82a60c1a3cccb8f0bfe25aa304c7510c111e5e276850514311e4e0a9818f0f251e563ca84a7094a0dd415e4795890a171c15e837d09591e4e9f780d48f2311bc06a478f9cd2138c72c47638a9a14fc5ce4207840e068238cc2890e311d4685d84a6869b1b1c138808704ba0d3415082e304ee270c022860d061a196c9ac45ab89f216aa38cc3872745196e35084cd1eb90e2e11784aa869b09c412e86c705c620f44e1804507160b8c4e1883d008a097436380870f060d344af807b0d160cd440a80d48bf70f94a0143cf89061d8a1c5c24300560bbcbb6434d84ba1b1c043830913c20c1c1e7844b02a6194c06a869500f6270a138c6cd000a1b3426982710ea217ec2ff86cd04060d34391825d0d92021c08492570cf25d1435183cf071601e419b865b074e5f4406a42718d9a001436684d304e258143a842d586262b0a138c7510bf617fc39182d50f1e097436387510bf617fc3c682030e3209c42a08e768f1f580c3a8478786262ba216ac7510bf617fc740854705a91d4636680050f0e1e3c3a886cd09a610dc12e851102ae126492b478f8d9a00143c38437297e1e1c3a8820d05721b1c5ec86cd09a6097438c878f04e309c42984719a446) (ReplayFast.packedGroup 6 0x5ee14396c280430c4c0108045057605ec25a8021057617642fc800927da085c0228565151d176625a8021057600249f68217008a2ba42b2c5970f1a48f42b244b580420aec25a85f9008a176225ac04509690aee004938f042e165c02886c704ba54541a996c28043011401082bb02f519e67ef853085770aec2fc80450a962e0215dc0450a962f820bdcf170bf2397a010c051042e011400480870d8e165412e96b12a2a5f44be7844b01aa05ec15d80210d8e0974a8a8595010e1e0c13b8663850e1792028c009042e186402886630ceb18042fa8d248cc7002410b804500a2186432dcd890bf234a2261c5f9151d01461898009042e1864261860100a246f2261c2170012011402886190f0e17e439144bfa7765844b1d44198a862ad2028c2170012014411b823902ae021c20c8511243e12fc2db83530eb510660228009042e186420c85f50c0239fc2a18e5a883312d42fc8e810a86397a17ec5431e2d014610b80092cee16e42cc80870c32055cbd1921f0a22014401885bf0d921a8c9d382fd083217d430084c28833011400482170c3210642fc96f71d0110662638f7e85fb00240ab82170b721a8c92b82592f46021ca70841901aa01ec1a0827e80a316fc03c805105fa09fa30cc59504ba0a84ba5860b810e17a6a9a85e5acee08e401845e38b8e05622b2c003107113ae19a830689a3118c2c044cf989a153458244318a922c0a10bc045042e10c2132c5b704ca13aa266c0cf017a0ba2132c69b0d461a8406f810b02c2033c0f78264896b3c5c2a18f7e88cb31ec2a18c60886310c4366957f188d10c630085f91911085e10b80090b2a1b1c218926908ca5a9a10bc4310012165436382172a2a119612f96f0842f10c493493db00121654363808708ca014cbbd86590016133410b4465aa7e0022218d53500110e2e27f84ce82b30af4bed40e18382021cb3b85c72f5e0562022c04501c22242186c2090b01070600d838107160c32070c045038203821d5c5410a9a3af21d2c25901a9056604385950cb1038602284690012056407083ab1602153461b43979a321534598438baf5e021c2db86a10d360e2a070c46708de5ebc04386c72a7e54d42ca805301c2035433c82c7890214247da4159808a07040ac41e9987603520e0d423072e0b1c19b846082b300240e0804502b207a41d243ab8bf22c342a68c52874b10542fc88891619070600480450d9a05640f480872c5a58bc19884310a420aec9f6864b028248443c981c1060e0bf61a2819a83d354d4934953f2a6a014c2ca86c7010e5a9c0a8860d04be58b419880f1096a191c32892b728c10566004804503d2055c17e815906265d1a17ec6c90b2a0e94150848b05fa1a9a0f4c009008a11941d586870bc6480c26893ed0d925dec0f444d1886215921d5c46908ce507ca1383ab240a5022232d53524d20e96a9a83a50d1e4adc3d5953f00a61b242ca87b5010e054431093d701e10e962ca80e10d921ed4043846908de507c0a880d5074a5cca20bc5972e950d368529049225e21f48a342658b3609940074261866e1e6a070c6c70ca609842f2404580121344022834d01c10d8e36497c4869b0b8ca11890f0d1e5d3c222931101f21e2caec827d0b2e4e3c470968d05f20c043d094f6850f0d4c2db41518b6e4e042dc40f5893a1a9a070c00909a2011407a815902a20d3407083630d420a1c08584a6850f00242cd869b0d461a84043830d0cea0a1a1b1c5b70b720e04bbd93db026215f4a64816101a20d8ca7b975281c303840379231262217a21b1c0d12dda4bc21a6c0452c35054607a84d10d9a149429186c909020024bd7808702a2056c265830d050e014c2da8618850f0024bd7808707160c320a8c1e92ef6054207ac00909a2011407a8417069a053ca0f836324d20704bbd8287270216da143c0870d36166c143846486c716fc2dc97a92c3a0d8c351869b008e11963e681a304160d14ba74417844216dc2dc80530f8a0c1c1a183410f321a3a110c6a308c903d600484d101ea0114366851d04420d369e1957312d617e4637853f18a50c3604385bf0b720e04327422182a25dec0f4869b0b6e128c02987c5060e0d0c1a0819b24ce1a3a0a8c5bf0b721274351869b01bd03d63bc86a304410116268800902a2011407a87c92f6659dc17194230d1e11142369291187619c4181c597082d038607094fd0b7d056650985f91441054600484d1008a0c3407a87c90f7e1edc0a885b52d7e021c1bb837f0c1a271409a87c525de1d7c34e83030cc614cc1a6865b0bf203ba0a8c08700121edc1bb837f0c1a53f4b8f87c90b72182c0a8869b02b21f3419a870b100a175a3e6c3090f970994ae882df0d111ede2df85b70b361edc007833727b605823e4c37b130644e23dfc4d1008a0c34b5f80f50f7e00223e2c4e104751efe04381350bc60ddc1bf971f29fa183400681e90d3616e49ed823b09c20c1c19a83370e1606cc3478805256e0d141c889f48bc716fc2db977b08cb1a6c0f4431186ee16da186c0f500120114043830d2f660b8c347846d252230ec385833702ba0c42186c0f509a20c32188c6c9010e487c2db837706fe1834188875a861b002401f830d02ba056c232977b0bc616d4a63929c8bc7119404385b70b36193c3db804b001e0cd43e24465810e0d7e2df83770c15)))) (q (q (ReplayFast.packedGroup 6 0x22862a689f0913f227c2a685411531227e4fe853f13ed223e5d785411e5122262a3854b155922162a08ac891032a5c2768a8090fb27ec27689f490f70ddc95048778c6626322d3c6332e2656fcb5b85a70cf921ce22b855c90df115c763440da95610342ae42b7856e09aa3f6c54b0fd91ed619f8b9e8d3f019c95c452b8f6a2e2a128c2510a550a96152971e82a31a7c0a842c7858e06ba22ec46908510d5e1ab845c862316641884869890a5c1a0fdc2f103f504062fc810082830adc0a043278d6a0c9a432c5411a65055634e815490c713e42768dc690c32a842a68a04901f203c5c9485fa8061004068885da82e55ca14dd7c90535054635281510a6521661b6836b1529215606884a090a70db41b58e1487171b341c5484f8c221602425c5210b09210e787854b17b121067818547174920fe7c385431e4120ee420854110b920c6983853b0a822f4a416cb9b0a823b92415c53b0a8e2ef2414c8290a9614f45a948299b9215045a7482399c2151c592482196ae15046f2481b962a151c65648199be6151c5ad48179e42152c5f548159572152c504481396b6152c6e848119956152c58a480f8a82153475f4807ad323b2a402ca6910070c4c67f480195a6151c50047f3955e152c50047f186525b1a0f7ca2303de06823f7cee30a9a2fba3f6c54913ed1fae2a08ea08fab1f542a1854b17951f56780854717451ed629d8b8c8d2b1ed444486948fa31f44b128b348fa3152c69747b78f6e2e942a48b928f6f152c2a68ea88c17182c3db41d1888a07423e7cbcf0a823d6a3e6c54716b91f163e28ba70a8e3c123e2c5430a962f3a3dfca010a9a2a723dbceab0a9a2e9a1b7d5ff06dd09a6134827c8e9b16443bf45738e9a1eda2a8c6ad0ae5022604485512b9d1ede7528ba08f6b22245d147b397ca152c78d463d85c609fc13e97b90cd10d4e31e854706a51e4e3c98bab0a922e623c9c54b0a9a3aba3c6ca630a9627c2138c2711b96151c5a747798a8e1514581474d8a96589a31ecb4d0a8a2d52267c4cf1b6a15345a744cf8a9615245a64431899e152c21845f58bea25e462e45f1adda18f22b9c6af1bb9070673f85451c91005e00b81c100121d320e0c1c1002e1de400487b30ae507060e085f1002e00246d541c18f1a005e00b81c10bf2002468147878a7e15147ab41c1802e1de43c381c10f251e6e2a68a9e83830704bd785f90012021c61396770b8e05641898a6c8f27005c2fc800916b2151c6f8478d802e00246d647878bf217fc00b80091bf51de63c38778863b1a6c18e4787802e17e40048dcf0a962d62199c3331a9117ee2fd9410802f005c3bcc0090e5d1c66a4380ab0e31186630c8b950a7e2f0a30cc54d0a823b020a8c3170dd9005e00b86010c320544004875bafa6194239acd3d0a9a2d0a33ac5451b851946683831314e1186600b861902a21654bda8601069d163e41d902b20520f2481942f3857a51f200bc2f30c3254d40a8953f0012005c2c786512d76500c33a47238506026c8494721966614fc59c46758b2a5ed40048b9f00121654bda833f8a9a15046dc4017aa7e5ebca9a80870b2a1b1400b948685e70bcc30c8151299e00242ca97b50ca60b8c347974f2dda508c22280bf067e1ee2329d5b517fd1436240853086a715346dd42f38c3205442ca97b52a6a54fca67800905e6163c329849905c60d4c34796ed067d1266611854715f90bcea9a85950d8a120428686a7043e0bcc08a849886430c84419465b96ae151c6f746198bfe05440048b571a02151c6f783132fa629aa0a8c61902a200246d241518c32054430080091ba519069ca94d30c7d186630c80090e6918660a886010012152c5ae460b8a9615245ca45f58a96150c58445e78a96150c5e9458f8d12203c343956d0bcd05462c7953f0012054460e82e30d1e40442fa929d0662372429f8db48beb54d4b3b953f00a6021c247853082a3163ca9f85f505c61a3c80881510662507c298908882a3163ca9f85f505c61a3c80894230ca619440a8869d0a624a72138c54b2c990546043858f2a7e54d4808967700a616540048af10c160544138929d091e06c429b45f58012152c57e45d989da13e4774458f898600242b2cdcd0a962d5a261c009096b1b342ff874686a7021c171868f0d120d2410c864081eb16d407a431d8d420c743744271810e09c215dc0e10b6d085e361872081c31654a8a83532d4d037e005830880a30cccb228b34808b1a8c06f4021891a0d8a004d4bf00a2008410b80450012038433a865a80a30c4c15d80510c0217d40108217001212d41bd83792f62392430085f50a9a2df225ac009042e008402885f50c021b3425a80872a7e2a3472485450b7e39fc11c82370a2e171c25244b58f6616dc2ca953a8577014430085f50042085c0048619062651ac546405186260142125c4870bc901460288045057601140108009096a17e4125837b1c9a01142fc854d170112d6028804500420024125837b17c2153476b424b8042085c00485bf046e021c11c85c72f5e16dc30685e5057a053ca18811d04965e8a15dc4c315d10146010821701c20022010c02100a219d4022802100a2196a143c2830fea535430b4021850e008430085f500a2396a0bdc59504ba05eca8a4287804201442fa86010b1d014610b80090d8e0974a8a859500a2) (ReplayFast.packedGroup 6 0x2a0e9f680169503488c49d460592764824842458581ea50c2034c6af00d10aee2ca82ba884b184421286050b092756294853103660344200495d8146562c2c24661888a1bba32fc6610cbe0352349c9d50d250f061e0854d12b929ee57c854717ed29ae63a8547161523a66e2853f1bd51de63bc88e88fd750bc3f54a5798aa15345874a558a762c1a47ac8f50a82152c62d4a538e0e505a528c54d1b89293e63e8547161d292e6318a378a962c3a45ac0d1036520ae41588b48e0f033c068833d0e0d28d65f485471f091ad635a89568f9f1f3c2a3853b17851096308842494532fb42a38f8893532ca42a38ce492f322942a58986836306c4b9745bd86fe16f2101c2b3040521be229886e923f14c420080d1123d255e1c985ca924f4a44b4a450b92f2142a254c4a912ad1c0e12a8259051518964d48f96858b18ac3128661247906a613581a905891bae38184ac848b47d412286ea83db06d40f686ec8deb1bd44934421ac02012498080a108420304afa4a238a621d8e8448762871300641c442e585ca2782482c5ab12092886059862684db09b43444945809210a21c4c02907125f2a1eac3d5128a00c250fc68d2a9609d2508cacb0a822802399c2550b8d179e39986268ba71b24182455d8ba615722e6c5890b990d2e2f3834a937b167497b49039206152c4de4a05962e152c65a49f793ee152c2a08cc893f728d42a089ec93ef2c7429e8b1e93cb28dc2a389ec93c7539ca0149e1abb210f24eec52f2805276eb688f1e939718bc2ab49bd8a7a2f1a4ddceb90a923bba42ac8550a6126e6594854119bd263e017898e92ef48444bb49b7a61a484434b49b1836214ca1cfc39f075d26be29e854b175926aebbc9572935338cc1418ce890ab5a5c42a95a2934b2fb42a68ee0929b25348af499d95d618d457b494d82e244ca13bc26b04ed172e2c485cb137216ba41fc98d0a8610d47c0894d107d247678f891d1c4126364c695d71e29168e2d1894581c625124cdc0bf018219ba4c7c5a312ad263679295c71e41249649283d72a5a40da1dfd02723560efc8d34983800a46ba283c0050a0d25e64bc89831e210f161e28efb0a822ea215bc27f056e09ea160c62b058218924c1c36906da3b524bcc36b06da3ab222ad1e108a925de03d974e92e3281c2a38ad892cf150c4fc48878a8e2b6a2ffc8870c0217fc57049658df205cc04c49638a8e3aea4aec5411d851ae635c968692b742e42ce90850c8e5e524abd7550c49246e48d8f1092a30ac485f8030929b18d47be428b8516000a47fc5730c161a5447f879292972aac2a5853d13f925161fb862a92875bfc4e88ae68a9f2fb42a08f6c857f4774073cf0701ce0afc2a78f529257201c1a78ecf2e263b422bbc4570aed1c6e8e6892b209d13ee06980c105d10f9e1f38c8e87970f2c7f643b998c613ec51341bd86563ec41dc871b0002250c0de90c08cf7410c33d80309287433c1dc90d08a03140451384ff14391406282850118f907e6825913122ba429c0fc914888ab3a6c72784551d051ce632390850e7242e249dc64729f124c6517854d13d9249e5478a8108aa2a22381c57905650f2e89683cb224905de381818702ee3fb248ac6f514a2474237ac6f515ae114c54d48dba446514ca0744a989520ffa443caf30bfa2b8a1b9cac5159e156457b408b81160dca3cbc0b9018a0ba239fc7971275163e2c789148deb114422b8aa281175afc04540038006189a160c2c1051518a63138629012e0f52307caf90a962fd22b8c20f0c6d139e4ae89431262236c44389651295036e06d86f486cb514c1b241fd8ae207f226ccbe90a963c7a211c60f08460ee4273442d8cce476a11ac73f046a10b4742403789b2520a01ac037006a00022c7ce93124d0ace2c782b28c1f4104810860f209d24ee51384ef18d124d607f93b092570efc8eb403da00600f47de44e7a39a46ec30791928117022c28084e71589022e56c84ef1e7501fe045807e9253258c37643e798aa0f9c638413f88a604fa493ce8f1d3924761418cd4878b152c1e2491b8a962f6a48cc4511dc11bee31886fa80ff3ce47c5855900fd022e797808b00fd245674a8e98871757ac1c549138d921444484c15708250e2e1c58e5e8b57138c27c84dd0a9216ac25f8e42920b2aac28280ac80ab15b402a89090756242c48296490a822e62485ceb10a822e223f5c7eb16cd1e1e3c38ebd0a763b22484c53f0a9a2f1c5d69649177d0eae1d58b9085a3151429f82d0920f21cc1938eb2920b3b1472296491d791fae1bd97992c02012c05080c101e6101c91f47638ec61fac5c349039756150477e4865963a153466047218e42153443240558d5e01542a0853f1711240601681b286b70d6c5a348fb91f62ce429e8b3491f7152c6a148f7968e152c6a848f5960e14f4582456f8fb21fdc2b794c28f0b1e1477a8541174123be42b88990a822682475c5410a7e2e32474cc4f0a9a2c22472cbcb0a823d5a465cb090a8231b2451c6af1145231e1018d2c918b375c2a58b60858b0b1437548bf96aa15046f148b9928e2d9ca0c812d025e193a420c8410a86152c5e648a9823e22a230ac8570c2922d67aa8541179122c670784ed1c3122b627f84ed1e6d1e3e5cd8ba307262dca2ecc5d90f1d0b4e1698b4291530d9ca1848a782a21a9a451c5910201)) (q (ReplayFast.packedGroup 6 0x1aac0a58009010a0f6c69e8d19081e2284363825d013223ac2ce96a6881f1624b4e43db801215345618b31168622841b5806508a652ec363825d0c5e496c1ed43df810a1c641cbc7d106260da63f6840f13f1052e26794bf099e02140a5836908625dc4031839707870c4c50a854d13d50e5e00483970d8e181404c8720872f0e5ca5a88a1103e1f645618c048757285c27184fd14310da638c84308297133c004808505c62b2c56d814b01460da4b3583130f7d0da61b4831307be0eaca5a879b103e16243ec85af046228b41e18a2e87bf2a4c5208a09154e2bb4563839304620dac04d908d2e3e423a1b4c6cd06d21bdc276850514990da6137808506d252d439087151142207c41285890fb21fa42d68ac306ce3464a1883930202173c3178247143d0da66968d411ac2231c6c6836b07261f5c3ef85890fc61ea42e7869f07bd052e56d82e3010a1b3409a83830a42096c42c88f121e6052c1898a9d155e0da45454859810a1b341c1852104b61f441898865082a257442c909e95b7133c0428acb0e32174c3e8831312952b6631a8100804308342888ab9125e008403c813895970b8c41e4ac38a9a0f0c59848a19a72153459f47198a121c62267c4cf2fa622824eac329059604ca450c9d51142298255bca490a9a27ba554c2e105b6035423a830c90cb21942a4854b16352a5e118809b2121280e18984f119f51e6e3cd8a0293ab0c4c59689498a9a33da49ac02b052124ce17082db11060352495d2912ab6010ca1841cd894e1d440e684a491d7120c4a444858a7623aa05dc485017509961bd8264920f0ce4af844afa17e12ba22fc0d308bd04063578100918f35046c683c3118d1286ab9941709412406480961290ab587c374409989062a5c42a80988147562c05185808c0b421449d860505b2488a482c635293122c6589854d192d1ffe07c974e86c34d341b047979162138cb9d475b864e005238eceb71dc63b7472696491dad0fee1fd9402872f1c5427683968e2b34c42a68b368dff269ca1882bd0a451be6a358abe85ab0b546ae46f59c4a13fc7084363931a13e42c740458d4201120a0c7ff002902160428141006a137437a836308091bd69f6803506c6050426e808528d61d6c30cd4030afa269c1aa885e897f0de42524363828200d426e80852fa60d8c1d5440b89ba51da202c3632d7d0eae43e854d0de50886104894e842f120c49941e183c213a427f8e7083c32adc742414389062a343d04141ac36021401a84dd27da51dc26e86cd04b612fc48240fb821e111a01ad535006901563db860b2e261e4a01ad3ed010a015401a8339042d00d69f68055006a0b2c54186cd125600d41a080fb27da021448389d5157e09bc02a80350756120c29993c32f4903ee9f68085120e275455f826f00aa00d43cb84fb126a16041a280fb04124c4c18393c32ae60eaa02ac035010a0b8c02a83390205015601a82e30ef2021401a890705c627549f68abf150601541718220820716e40a0800e806b54d401a4099952e50c201ac085297e4fb44838a83006a026426d88250dfa59b41a788071da218cc33e83130de9026601a890f0ef100d648389d527da021455f826f15860eac4ea8035280501b62a68aa6806b241c4ea93ed010a2afc54b94312f3255cc9e194a9075a2aa4561901108020c342c080d303660d0c8f1828f0206101404c86f902e600d484d806d0dfe1c749de8143211607848c544058cce1c54205831308090eae1d586188443120c29993c304412b0e04289d5120e2afc9f68a83121e2b0ca018055aee252d441287e90e4201543ff4907810a52fc9f68acb010a275454197d328d609bc3688825103a1fa437e91e9069e201c4b58ed1087e18cc4838eb5056a3b22565c085297e275448797d30ef10d8e240941d0ea20d8a561d58d2f152afea438289090214241b1c36302612af61898c029463051413a4221844216e24f6c9ed0a9628c24eac5bf0ec64fb48cf97a90b72507c00f89d495730834288815703391d6e168875a828b05141a44ab789da3cf226dd4b52996136a440d1f31fbd21f643e850509e22dd2379c8810a0a1bca55ac349060e083410493b702760582558ce351c5638bc71e863b218d021604284ce955730e42768c58816b151c6b94085816a02143bc49d3984613fc60c4085816a5f4c329408181ee02144e980810a2e04bc2564571841215c217dc20f016509de602854d15f502d626782fb2a6a243c17180b52cee09da550cdf509fe36c217dc2fb27da2aac55082fb09ba4fb455582d10afa269c1bc885e955713743da8aa9890625044d396bb28052a866dd84ff1b452a6669284ff1ae51d6e48584ed0ad90bee17d83528e9715a433e4631ac922f9a17dc75b2a6a0bec54193ed0f6a06bc318874b06ce269ca188517152f02ac42f4631835e37046d18dbf0c62228c6db474bae7e209437e87a7103e1fdcb6c854d152e1d2c2068b7c952f019422986fb07b62f7c1c98bb285f754d417d93ed152e15441d54a978e0e120c29981b32806294c01695a32c2611242c0880f86861bba1d5c56d152e203c1d5890b0c62228a54bc54d0a7e01945df863117812a56b598d0a951b25d42994a85a8d243bcbc383488a575c2427f96d483cf14ac29f85451775059e0d1819f03ce059a4cdc3f92a62075c4cd8445078d) (q (ReplayFast.packedGroup 6 0x24a5a881f09061cbc36e843f07be05e437b895f0a66505c02d88228def52d441286fd05960b8c37b97130d06338422b8cbc832b1eaca5f8830831f06540c78869060e01d412c825501620ed491380d48f5751aca5f83590f562cac2a38ce68f57120c004872f103e1ea636886af1772151c79e475581fe035423382e88d23305c5fe8c4b18ca31ac072c36d01c90a76bc98c7e81af08c414e80d70eaa1a44ad741838b3a060a3cfc58703051e7612e806881cb1abc07247618d8e167419682c08e5f1f640c896732a5d1416177850489c72aac2718ad48cf30fe433c470f88d21eacb1687a7002901a600486e50aa60ca4b8280688db3354c2a08b368daf2a04842448daba600521cac48d07291b4e30895cb08511776363860d06120c2c12f87608bab22b4369427b8dae09ec3cf86d88b8728941898c1289af21e41898910874f045c26b83a701a9154636895c10d5e4aa2267c25d0d8e0d2411497311d4d0fde363859d0f3a125c352875086eb120c1588257057a1c3a1b2c3752ac20fdc1b244b580a20c4c444896713fd100e4a5831311f50e8ebe497d701a90cb601582ef04aa5db210ec243043a4d7218dd6572cc235120c1d4b5104a1bf43ef9531065218bc2e18348806f12d401b4059a3e2532a01bc0590d3e01641d180370636100c2a888191036133c2a3823103060cb45a845518b5237cc67f8d9d16aa25fc2968cac899f2cb42a38cfe880705e4267403780b200dc6fc854716c10e8e02c82708637016440287e300b21a7c2678271100a00dc54a817925ae0c6cb7f8547103608c4596431b8d5215442d0932d063626ac2ea842e80b301641d184028aa31abcb67831314c9100e4148059806e133c2ee84030aa215c438f84dd00b115c628b87bb2c1a500a02cc4cf09065f5c42b8037152a534c32185710d5201643d44551806e177420187ed099e30743298c2f041a42fca3c872f29a605bc2a890c48fdb00dc3f6878d06262cb4429c54b19f11fb62ee84cf041a220c46285710b02534c231816f0c7e1c1c49983488bbb133c1fc93f32806231201bc5dd006e1a7a3f1c4ff0a06297a2eec5dd006e0e8e1d197d3062627c43dfc54114cd177601b882882d70b8c234868d0af618bc17d84dd2d9249aa0a3d4b5104a1bf440f87f70d565bfc3199713028e05ac33e43a19686152c6a640378bba00dc3df827107421374a0189a70e5e2a841f2836709fe52bc6f943a1806e52d440f83a110351efe3df84ce8e032cbc2a58d0e8bbb00dc26787010fc652d440f8825103a1bf48f485dd074232bc65888d911ae169a1d0c7f70fb20e8468380150e7633ca2eed4b5103e1aac40988112dfe17741188cf88fc713740e98a030fc6500c397960d09da1eec5324701899e0fe4a0184cf0f8e1f8c38088108fc7218c3974701899e52d43ef881f06521d4c2ee8cf9169e0c4c11881910f1a072c48b81328bbb1f642a58b2d0bba54ba01bc4cf006e194c24c85df88d2177a078c0b509ba2a644d38367124502d6adb80b5167d00de07887e3099e0b8c40d82710906206429883e528461a3c31791f5083a1c0401b47e385c60cc4267464d8a8e2bea078c4cf0c9a03c46118543099e05e460e47df939649aa326c4cf0dba0b8c32687bf87f2500c138464d910611a42ed830d05f61934a8e45c9a34e17248bd47a9890650c429994d302de294a3d3c62f0add15c623485710bb5100e2018e088ae315c42c0479988d2032e1fc80ca8c9711a418685db07f21f1c325864d0a4210922edc469061a52142ed868d078e0fc4301469f917e151c34f478b9196151c52a47198e3214ec2a08b208e33336c2a38b1e8def338c2a38b268d3f14ec5a940f187f203c217dc20905f5133e26783528a5b14b4a414605a2d222522e7c50912261c7a282c25524ad13f612e89bc898701ec06a445389060c7445344158b3a19621f0c09b2b310dae1898a9c80ab01b402a94bf06a501b602a808500da2e3a14dcec90a8e2e42036c3e100da13fc02a896a80db105414d83e100da01541b58e471b7613b4a358eb2882b015421f43e189860154768829b00da0154a5a881f087e0f7e24287d907be151c0f383a116350f7e3ec8cc31d760e860c888a92a5d0dae1898a9a85370154b36406dac36015602a806d2fa610c213bc20d02ae14443cc92de80ab133ca5f806d010a5f4c2b984cf00da09dcbe987d100120154194840b05350c8e31789bc853721943c9860b082a08c435594b507c2039440f836b10a61df40c88b8705da070c1914055899e01b41d0825d04c21b1c13b97d3041a0024099814b1fbe003c1658a8525c60a6c2f380548743021403682772fa61f441d0832910ca08c447f43a180da09dcbe987d102660b2c43286950f26182c11883a084ef01b410684cf0012021456597d30fa215cc4328695046227443ee882525c6532a036c06d04ed0f6e3908313078727ac2a08a1a84ef0f0c13b406d899e52fc036414b841e1e2a036c14b06260f6c0368a0887b7052c18980850f7e052c189839701460f7c267893107b608c400494b5103e1f644e8879b0d8e097400494b5103e1f64118952f032216bc1b3811f0b0e1c5c25543db801221f43798a971975052e0a58d410a9a2d1a0a5cab7010a133c00483df2cd60e5c38a84f12fd6207c41287d90f4e1fa426787150e42) (ReplayFast.packedGroup 6 0x24a5f80ef01ae0c4c47b87d1032252d43e3881f002a1c043fb816a81af0da440a89ed073a1f1c06b40ef80b2000c02880ef0626064400494bf2b82207c3fb87d111ee1c040a3816b00290646589854b193105ae3e882830e765bec1d0862f0bb5051ea5f80090d9a192c3ef83f90ec20ca44cd97a30d42271443540efa97e0da440a89ed073a0024a5a881f0fb2035c118819107f21d844e880ee81af52d440f86ab04620644b7f8ab28007016400184dd00a22afc38f80d7062613c436c40d780a2016400184dd0e3e2afc43e8541157613b454340038b52051c11e805100b20154001831315f6035c0048541181252fc2e795c11802207c3fb8314828f014402c94bf00060c4c0048abf2b82207c412881d0fd21bf48f481cb0d56051c46988d1162622c464d8541193a05e400a8c950b4e5924652870f1941051e0288059297e000c1898abf03960024ae0881f0fee0b04390816b002a051c16982e308d21e9c34641478e76051a0b5c721001252fc55f95c1103a47a441286fd0fd205ac169832f0a82354c1ac8d6703e60cd419b835b8686213a1acc40f1a3d07ce26782cb068e07cc2c0432f966e2ce42ac96ab2bbe18bc59f86c709f90b0600494bf0b522afcae0881f0fee1f6424182c1045a59a4121948313a2095c00a817911410b0602a8179002a500c1f295b727ca184c1418d110c662b2c68a41cb8012000c18995c1103e1fdc028835b07b22d1c2a68d4102f20b0468b400380a200242d4800301ae072ca5f97710d5652d4b7f881f02821f642d785b30b0e0d9c11e805501ca0f0a0e5c2311419000e0e5805100b20024a5a881d23d2209437e87e90d56000c4248847157e24c44fd8a3302f228ec51685a72dfe592451e822d159628e2001c009296a207c3ec86ab297e2afc197839904621cbc4e8869d0d421a943af825923e609744a1879b02d6000a197d4b5103e1fdc241872f148a27bc2a68a49062b05e4160c0150b160a0cb919402839752fc0e541e1890659a402a846906fa251405841cb80b2014400483d914b62afc50485510a82207c56884830e5d06ee556853d1591016602c80510969016602c968300a20c4c0dd926e8387221493941bb8a7606b62a389fc832b359cb708d6a80b352fc02c40d797e60c4c505405980b213740288404816b0974b1e40598906014400480592ee252d440f8a7b0e5e1934605405980a2016406b8179016a279418981ba816b0024a5a881f0fee1aac241872f002a5bfc298822d07ca02d49f2861315960a0c3198d1481af01441ac8313110e282202cc051001216a402a822d079e59a43548243005604c42c6943080a3016406b80512fa623d206bc0510b52016411e8055122606542718051041a16a402c823d00aa065415894bf122610242b3816900121a44a5a81b70bbe207c16581ad01ae183a0d6d4b5104a1bf41d086832e261134065801481af035c1188191035a45320cac1790ae10636158879880b30144205805900a252fcbe98009031a52d440f882513ee23ec3ec86fd2a5e0d9c3b185df29ae06dc1658194836f0834099895f03330cd442741958d06560406b418d80b20144be9890280b747bc1d3405980a208349718051297e149c2d497d302d2002402c86ab296a207c41287f70dfa016c18a87d10ee6177c15887ad0742060c00a88772645060ea5a88250dfa1f7c0658329089a24f4099405b801252d440f877d0fb2083435589132fa6016c4328a050bbe566c4b681830a960db48628b27164a1e7c2d64183a96a20748f488250dfa1fa446e8cc719a6169c2078cd10306333a02dc009296a20748f4881f0efa1f6435597d304620644a9796ff0b5e27441b3849b0b0e016c072832f174a070c0e5911b13aa035a072c3f9101252cc160801d2601016e02a86950f6e1b1c12e82610f0606cc1f5872502660ca4a94818c80b30144be988f700b22cac2a58cd680b308c448980090b521e4c15880e51de21abcb7f80590f323c8202cc91300123c9402d805904c2097478d40e58a962ee40728b8480b73bc435796ff026e3c82028c0510bea01443c585a900a208f402a805b09ba1e54015946b0012269c2be83750a560d9c08f85d50bd61f843b78a7b046206ac37a84e9186103c617786c324ba241a02dc0510f16002407894b5103e0144241805b0e5e29ea078c0510f16014453d848328d60024a5f80f0831735dc2a38b4281e31ea440f872f06b1014602880f1253a137436684df0d922422028c0f1032a4a7400494b5103e1f6435581b70a0a01440f082310332062c2a58cca8333150c0cc41e1ac365bfc2d788410b0e0fe416041b7801252d440f877d0ed21d4c3ec80512c362d8c0db818b0a96332c118819100ae16bc0e188410b0e1c9c9f541b7ac3652d440e91e9103e1f6435585430a8e2e6c58e82b5046218bcb7f85af0b4a21020cac0f1297e0d2a078d46b01e206540f086dd042e223c93984ed036d085e2a3853b09d22eb20f3c1e7090a258a0f0c4dd0afa04b42418751134e085ca01826104aa18b20cad46b297e0782078d46b032a03c4b4183df801252d440f877d0fb21b7438c8b6504621cbc0c889d108f61a941ef927311ca070c2ba92da87bf0024a5a881d23d2151c29d8bad0f3a2efa078c19507be016e004966d02f2005402d812d28060dd41f280f087bf))))) (q (q (q (ReplayFast.packedGroup 6 0x153c2d4800506fa02c408f80490086013c0c6842904fe1504231920b17e22edc5f195dd1705073619a963e800f0f042d4800711d60e1ca1890b3026104fe1218605005604c4a184007878259a42d48483039a14c400382e3042650c4021827523e6079c17d861d06920c0409f421385c659a40af804704ea079c17d910b12c1079e12c82e30d0e10f4a5c894f0ced04fe353862705f20bec1a440078b520f0424181cd09ba0fec051810b134a001413d870323e6161c554827f000e019c65f813f19890646001889b2d1605e4767418d9ada3d9c7168cdf0b121782085c6c704ba167424b82ef031a042c284948701560fda085c59d0b52042c2d196c282170974363859d092e1a9492383c107f623ac08583cf082a0cd419b834104ea01dc06a418da48e06340bc968a831b491c7674147831a226c4ad8aeb15ee1ac41cd895b11362bac52c8a0712e215042a68abf147e2b3c5528a91158a08c42ed862f028d06360c6889b073506360c68191157e497c4b84191913606420e5c231028d06465798a5915d62bdc562899d0bde162414f8a3f046227442e587d714fe47a42ad84b92bbd0636363825d248e167424b82ef031a25c416c85092e4e02ec1fb418d84ba491c52c8a3f0d8e167424b86a515e616a454885ff0e5e202c419832315ee2b1435994990dc22a94a06837282173f7c08541478be6255a085c30701c7271429940b585e2042c05a405b80361d44352976c80a3014404b8091004a00640138093000616a402d91e7041a22940ff824301ba04e4a01947e80b7226c0288003137e14ec4d68857293501460c891e700a2000ca5f805b0042038c171813312be0cd423081470b52072c1e2818d057d051e1718e611a9e33547108ba903aa051c78f862f045658d421e867681c7000c028819102d2016c10694bf23ce000c18c87750e6e1dc494787730f5a04242d480050ace152c29e85490152072c0718259109e0344337915f17c62fc431a8bec81c7453c990915101c60eb48ab82af22b65624259915f1f463e8431c824e839716a428581ca821316a40028f271e323c8c7308635028d016e2d4805b00f2079a02dc25d04c21b1c0ab85110212016a103c20d0e4a06640994185841a097413086c70f0606cca5f82b104260ea43928207026654a419a81850da619b41e695a48427585429a420784c21c940998275066a130a0f3c25d04c252fc8f383ed03ce032e2a585a916da2ca45a28bf1078a2edc176823105621acc3b380cb09b1079e2d491e704ba09841f68f231cc2353c66a8e210bfa2ea41e282b103aa3c7c065c0cb07f20dc430841d5846214b20a3cf191a9e33540a38eee839715244dd8ed91a7e385c23e95850b120bb493f4191800601440a9c89b002501e617186c704ba01e4565414784621ad20a1d2230466109a096c59d0b465a9a028d7d300a1039e0a9820680a3000c02880e705c6257c22194172ae65a2a073c051000605a418c8771251e1dcc3d6814701ce52fc22181910cce077c20484430b520014b45852713ba473415791cf07ea0fc415e821304aa09848c2872504920a8c8d240e7a97e01440a38443000616a4160812d025e1b1c12e868b04c2050c073414780a204b40978003028e07542d183d50c1a072a0eac44303220754b454191825a06420e5c255120d039e2218471047e0932028c0030b5201440738217031f0b8c4af86450396079c0da82bf066a09640c742bf8e160874aec8686831f257c7ef8349094e082c0c7421d8e160354ae483c683cf0b8c4af8483286255cca0180b103660fc420d802b0d0e090caec9765014e28c20e5c2e30d8e0974565946b00f31e0c13e807904861a2c01796c281cf000c22185a900a205a418c87730f5a039c2048869297e51f40e580050cce077c1d691cd057e149ca1882af06ce52b451a40e780a252fc0018443047e11c42d482c10d8e0974126878304c203660d9957280a3000c028821705c6257c09b81e680a352fc22180030b52051ca3e886902d20c643bb87050ee24a3c1688005075a05e4073910700a245cc06c904d00f209cc9758145043a468c8c192bd0546546c12740d9aaba03648d192b721510b4622182d12d1509360b483190ee24a3c2e0825d28d6039c8bf907b264209348d491970426490a168c6c704ba167413081428583199c238800503be475c11fc4551f12246474d421788863b3a0f9c58b0462120c298835107ca0bb414187db2b85079e221968a80a316a4002822d05ea014465341d58856266a0e5c6c704ba1e0c0c8c3752d16146490941478886051a0b5c2d103cd051e0018ece81df02c49ac405181ce45cc1188d991b2a35e46c58d2b08ae42c2001c00300a2035e061809703b6016641d831310fe150447c40518006031405c80910032025401380090b52014411f805911560154a4282e9000d016602885f500a2000c42b878a80a3014400185a90032009c12180552fa60e22028c051000616a400c802704860e2402a40518006215ca35805100b2085c4c8405989d2267c2a0889680a3215ca5f968307be20c2001c00300a2100c001805900a213740ea86c902764f0c209405980060144201800900a20164a5f9771296a207c3ec86ab000616a411e8055142e152caaf96ff0b6616bc0a083670b0e039202cc00300a2100c001805900a2) (ReplayFast.packedGroup 6 0xc02d8d831b0a002427f94b5104a5b8437e8d7d0cfa18bc31980150b3a1514b4295311a6d016e001805b0a8e058444d8003019a0c4c5004161a8d6071a066c00317b5016e44d800300b60334363825d0f06071c12e826101b220aa066c457019a3cfc7a28f4309fe5b82066c673000a151c22b958517ba154c23c863517a9016e22b86731136000c0bb8545019a058402d81c682c30dac76a40cd8a86022c291800523a627cc8e380cd0ad605841b7915d1dd215f49dc957282ef2b941898f9c82c3154c1c98f9282bf165ca98415d850646520a5d38f27da052c11c919f095d052e18893ed281a12442f2410b8c6a1c4a084c4830b2e1e84475855f0c1903967bd8f772b7a3dca065c6a51519020e1bb837f0c19015e35e8381093a0de43a74007838e000e44d800700062334a5f80031136015c5a2810b01065f4c2a58d4e80af020c085889b000e000c065827700ae5c842d4823d041a5f4c0af40cb9136001c2d484d30216020c0038277000e020c096800311365c8408585a9047a0834be9815d01ca1b1c15c8109051e4584065891c825b13344af41098b525c840ae859d025a47cc01983c481cb28dc0844057ae4216a40a597d309b2162c07282a90a1616c43eb87e10ef61d643b7805681cb1fe43fe876b0eb203920afd63302bb142c1c1916a8297052c12840e58f02015e5878bfb186a015c64740839136001c0018c150106001c44d80030216039451385a902ba323c61a8bfb0506162c1188b0f024606ac3b687570ff60f841548c5482bb094436390b923e612c2072c10b01ca020a0a5c6c70dad039600180071136292c44d800700062c3c5fd8a27024603945fd8231186a06ac0fa876d0b121f74645952f0d8e421449d83670e86488a085c0071136000c52740e5991e075461a4083800e226c0018c151136001c0018a2701ca16a411e8bfb0462020c6318127026a43841dc8c488107001c001889b144e03942d4810b0296521c14480830262134c0ad817682972fec2d4823d09a608c4624873f22e1042e44d800700062fec11885a9047a039444d8007000616a42698c490a0245c2072c0071136000c0728c63182a2fec11885a9047a289c09384d31892438c1b6815f22d5039644d8007021616a426994bf000e226c00185a9047a30545fd82310a1231a4649814b18e230d42d4823d182a2fec1188a27161e048c0ea81f521c6323c2a6858702be039462a414b8ab245ca085c89b000e000c6488c7d1892115c5138c150a4616a4269823d17f608c48b7847113ae40240c0914d0a765794a708c7081df150c6a640e39996152c59040dd96f2152c72b40db866e0574183405181560902003c0030b5201440038019004a226c43a890d127e229409881230122006404a8027012607fc473824301ba436485e81c5063e0d1486e4099843a11a41e382152bf102360468098816b0b8cbc1942280b71b1c196825d0a4602ec02d85c7006202d425340cd800a148c04591d880bb148c4f14007800e226c00183c500ba02c609d85d305ba0974b1e831704510176028800300ba0fb40578075011a0cd430880d5041e212a057c2092e2902360a5807501aa09641838fdf015d01d61f881da80bb004c926851f253a1af49238304808709741148fdf01c5001e0038191007a0144001805d157e0f04a5f808d00860b8c23482e5044208741e380d3080e00b40854043811a16a41e094bf03be00142a781cd053e010c1948335066e1b8c3088833106a20dc06d87f70fce1bf433f82cb2e3a091c2e68f9f19d61cec71b4043811a52fc2d48005039a0a7c2a781df0cce141c02180d1041208841d780b1239a452c4e29133129a477425e8ac4808702342d483c1297e199c2838005039a0a7c2a781df036a452c05881870036007c0b083ad00ea010a058c2cb2f1a19fc8ce880d063e1d143f38e371c2601cc713408d8782506c363825d0b520f04a5f808d066a0cdc308834101b602c4350871681631b1c196825d016202d402f80ab045e033420f8274816302c4077973c81b7083c2c0408d84ba1b1c0a582291fbe003cb98816101a25f3c2f6814326ea4a64255405d890616a402880992fae52fc0f3805d05c6176c1728221043a5d9412c8ab50056006c121892680bb16a4001805105b2120c04c97d705620ea4a5f866703be00140e691cd053e01741948335066e1b8c30888330ade00543978cec80bb0014a5f866709065f5c0a5898300ba08841d2971c80bb017424197d70ace5e34392919d039e0824186808d0556457c495940323ba413c20e843b0302036c85541e78b52120c363825d079e09ea0e6ccf11f4e2fc46cc81d51c7d064644d80032d16001c0019671146a07cc4d441538a461c7a003d4bf00a2000c2d4800702a6226c04f414781820fcc23183c682170584a6981cd01a9027e1f68129078a1f1c1fc81350a42096c3258761000a440a003c00300a2051c0c88007007b1454926400780a2000c0858007031a16a404f803c831b0b8c234868d05f658ca01ec005030e0d0401e87331fbd061e0be820f25221b3cb8e417d8692253c0cc403d85c20d1c050929103fa00f491b84aa807b00f40c3818102fa45740af90d4813f042c55f837d031a0b8c234845d0d1a027c17d894f016506360bc801b0b460eb4021869d0d421a94381976c8087)) (q (ReplayFast.packedGroup 6 0xfe4a0682810a6a1a7435281a50e06040418483251c7906ae00497290da220943f4817b010a08e411b81630a8a1c720b1c59728060ff401887030516053c27540ef82a6106418980ee814f016c009800f001213fcb9486d1103a1f048f4881f0ed2226c2a280a7019a3be403f81cf02c600546cb87411b1103360668ed682c70dec45c81cf250e08b411c84bb023e06ac5588e38819b3adc77197491d81029e2a28523014e060477c40a79a7a0c4c551400f801213fcb9486d1103a1f048f488250fd2000c7cd8f8f1e8210e4b2492532e920e4c2a281631f2a0ca47b08ed3048e003c0804013a97e226c00180cd1ef2016c7c480a703fe07ec10980450025084e0ff889b000602747bc41ff9136000c7bc953f2a6a014c63e815b84ba0a8430697c30bc9027636482e3121e508c347844502b657bc24585990622027405a415b84721b242f2860d082e056cbb2830a814f033444d805b1f1207ec0538c7c82134f6c0d940a79136000c7bc80a701c305ec08440cb8d8e54fc06580e083f7226cb45404589121b2428682dd2bde01142af862081c31b1ca9f953501c2014c44941e78d66079a0fac7eb029621720f9c6c700e654d20f3d6590d3259220a5c33704320984a368102822f48f451040cda97e226c527889b00b65a242a38a29019a226c00186c917b6052cb3b8ecf00265ecc10094e1022e508a066c89b03e6151c44d80cc833f59dcbd98950829759dc9f68597082e4e3c11c86210cca263a08bc0b52eca19c44a882592e61032e12e80e0814f59dc28e84df05c6243ca11868f04724c04222848f03c6079c0fa895f0a66032c9e194172866076c0a58117033e5d94053814483eb04a409a83ee83cf33542a58b2883c747d430f82672d81042624197af2f4e1834a1982e3284602d4347974f088a04243dc80f9060209f20e1c92523a906ee2cb97b483130dec07540e591720212039c4830311016e44d800300b601cc63e8c7518160c4c50e80e50be905aea5a881f0fee1df410b410180121f7ca06803306522202072c78b01ca51ac63340e5890619cc0968c0b18fa1abc27695e9104a1fa401a8c77064e039463c8c7f0b2e4e3c361855f03f61e8201ac4830d8e16540c494190069039627686af2bd2207c3b48635020200ec3bc407380e6039419c939481cb19cc02d81f500e6038c044889b01ca05aca60929c82d714940b582132c7505ae18d831303750396339805b03ea01cc071946b087e03940b08a9b062659b20b0c08928d60deca1682152f8e1ebc42e40e5ad060c4c0e140e3800635c4189816115a501cea5f805b03ea19cc07280890012226c0b584df038a57a440e91e9104a1bf43f480e306961f5493986352dc2579caef854b0cfe116422781e312fa25ec77382cd256a040403992c90b2609220b5c67301ca02240fa805b113605ac0a981e7010a08e411b80090ce63b4421f829b1d6618d4276926b0202228c1948587100e12bc0a78703060d05ae33980e5011207d402d889b03fe05ac0e28181039e1374af488250fd2223c47283271eb107fe291808b030211c469a831312290396a5f81f500b6000c79a8d7106262b4c07281ff038d085e319828683ff000c5c7825d0d8e1e0c0018375105503960018f7b0d5e13b4af4881d0f8247a441286fd0fd200243398f7301ca0e4c19397492d5218d419485d11eea3d5443782470cf107d602d889b00063de40fa81ff0025084e29793ba83ff19cc044968b1d9e1b240c081ff099652f20ffc6c905ba10ba0fac05b1136000c7bc968b03e73b3c0bd801283cf120c1bd84ab250e0ac415e41cf8b2e0dec45c92870472171c25d83650579071635786ad1e6d0226a5f81c480b7226c02d8a4f09fe02242fa86c90f1612040788189006a07361bd85be831359a4b5140f1800651ac03140898006226c02d854701121e2c2fa8779056203c458540899136016c52784ff0012150c22b8089053a3164a5a8553104a062437e893c8113073444d805b0a8a293c27f84570f16120c044808518ae59a411d96e104ae314a044c05b1136293c3c58483039a151c1bd91390b7e148c9ed8b1106ea05a404441cd8006016c535419583020dec2919287117208e425d8311057905ee1bd928705621bfa085c6c702f5016ea5f805a81e3120c1bd80f10dfd016e02d84570ce6226c0e2853b0a8e151408596cd2ce213fc5a38673296a5b840ca8825066634e437e84830cfa5034246410b8a8a150c33981c51136042c1898089039e073478d8aed0f223b6a0e6c4ff0012495441281cd0dfa21ca0e7c4ff0012151c22b826f0da2209437e867d0df607360048457104a1bf433e862f0112151c4188ed10aae2faa044c4ff001215142a3853b08ae52d4b7088250dfa19f434182a70c660b2c0c485530dbe02240e68489298214c454f83f915cd073629d84c70f0e1e44566408989fe022475a87df1e8d062627f94b5104e1f4c41791cb0aed022635584ff296a20748f48555104e1f4c0c4808919ba268c4178577059e4a2a085c54717e219cc0e2810b0d920c14b44410b8a8e115c14f81cd02162f8a0e6c553176d071636385952d6209747ae844b03220b6c392866d01b603849c7419184ba165436382791eba198c41e4187a96a209437e95e70c6a0ca4b638680830302ec1dd824b2271016ea5f84571136) (q (ReplayFast.packedGroup 6 0x16e00380130a1e000c5ed86f901dd004e003801305c6088402d94bf0196508c347846708de02cc06a976504b204ccb8e405b9136000c5ed80ef0026226c0018e8b1e8601dc7c883931c66001c5ed8ce91b060b8c11097d315c6048c02d80a31daa026c00080ab282e0eb483e81a72ae63d8a02dd7d3297e01dc1718221031a0b9415f8099066a0232009c09f0112001c44d856700b60fb41e294bf05620eb402f84d903be199c03c8169041a0c643ba87370026152c5c18be3176e02a41c99158802739847918eef1e32004c2dd832680f31484094825b026a037202fc5971335016e044889b297e016c1e0805f03be55cc0d2809d0a9a2fa45f18b6d168a01e4594409d9a7e385c76c8cc51dbe01e6176874c80bf226c02d83c109062694be994bf0112165c46d83fb0abe2aa4110805f0956129c1b384dd00f22e0c5f18bb717e22e5c2fb86352932477c3d2880c80f315347278d3f1db23ae455283930bee048c87d405f8262017c015800e80b75f4ca5f8089113606041bd821500ba4a1cbe387eb03be199c148849f00f2016c05a407997062fa45f18b6d176e01e4594405b8cce077c2a0805b1abe33647a68f491c4e3cc4141859105da1dfc07881bf22a5016e2a081df0cce0854be3809d01c614c41f280f10202016c7488ceb1c6e3e7c141918f0c2e0edc1d995e080b7016c1c98d2b1c263a5c176828324f212e430d4101a2b207240df90a3228a49b4a0b40f1a97259d202dc05b19da59043f240e39ed626e47b38e7900f238b204fc0070006027c8f397d31235027e0038003297e038c4788135013e491c48d40ef8a963c4204fd4bf1136027c290825b01b9038e001803d1b063e647a18bdb00fe1acc2a0854d1ec63b5424182b12fae38cc0bc83a905da3e5c312863301c6010c19483210dc5038e7458f91000a199c090401380263c62070d4bf0b2e051c3818261040d03760ef86672209033e2fb8904816b3a7c7a98fa32eb20e4c8ca409d9d3633bc7a78fa11c763e9403cc39302b901761bd9287297e165c0a4828b001e08e4067805f0c45016e66c8cbf19d626e4193817919d9011672c8ee91e160c9c7864033ad5215a4aef40078066001c02d8045157a284c61f854328d630e202dc003000e00cc0228c410196226c3c580b50be900ce02d8033000e226c001805d1cf9016e02d8033008a001c44d8d2106262a2403c946b01b901e60448e7f1d0252fc742807909ba137c0c0896a80f318d400491eb12d6175c0bd823480b700cc00380031cf900cea5f80790066027444d807900b600ce0198045000e038469683131526150ca358e6281c300cc03c8089008a0024003889b01c234a4692863501c65b842b491ea81c7140c279946b148d03860198045000e0c4c2a385d728d627d2019c079008a001c44d8032814f1b4441286fd0ab900ce01985431cc615140ca8e508067022429d85430a8a029c0198e651ca605ec721403384de002427485530da247ac40f858f0efa18d473b80331c99029e0e086f102f6396a03cc00700061cb2022c00711363a0c003889b0e51004e48e89da801f1c0c275828a800f004c003800f008a01e4a3585f480f3004c003800f014e226ca5f8078814f13b46334079800631d40658c770bea000c63a80cb038a0024368881d0f82319c63f9749016a31b2022cc0b06262872007c89b001e011402ed4bf013a016ea5f8078808b001c00980e3000e000c00782e3002635c41898ad30c8a3dec00480771e6a3dcc27694b5103a1f04ba48f5500ba071a007c0070026016c0018f771aee0c4c56b94bf01123dfc6718009001e51ac717838b2996207c3fb80a71f0610d4479400f9f1602247bf86ad00123ce427694cb103e209440e877d0fd21f04b2497491f063d6c01980851d9a08e411b854902c63c12003d4bf0026001c00780e10bea1de41bd953f008a1e2a070c00301e2150c62f40cd819a54d206cd67727da105cbb08665271d029e28281570b2e0a2c22f82c30a5e50a2003c007001e029c04ec90f013a033611c815a814f016c003800f014e0d3c0b087c4814f016c3e74007800e003c009946b0006151c400806986262cf2007c00f0bea226c03480cb001e004c05380b5816a02149ed9669019a052c06c40cd8a4604c42be40b5890644e4a0681f50a45029e007878a80d3003c0018a6a801f003c44d806900f3032cb3b82e328461a3c2228079060619c4aec976504b230ec0a2971c80f3243c11c82e30d1e4c0407097af284659dc0f18189016a165c254407784ba1b1c1718acb00f2270cb8e832d00ee090a034c069000d01fe0bb8d8480d3003c034805d91360b8c03f805d12be128203fc2e31136054c4af9573026e505c0c74069800620aa007c05b00d21194001805b002601a4641800f09fe00d43e7400f80b6004c03480090b86226c007807f019a04b405340cd8202165cba983f91329029e3d895730212021203fc4ff2e521b4440e87c100fe15148ec80cd0f621472034c01300b6029c363825d05760974363800909fe5ca4368881d23d2000c7cd8f411b021b942a180690a8a0c4c1948f0f08fe3b4c570973106ea3d82053c05b0026003c00484ff2e521b4440f877d1136029c07781ab0a3a0bf408088db006611c48e991c708a20e4c75b410185fa150c41f8eed11463c72019c5970066) (ReplayFast.packedGroup 6 0x834022808529d2017426e8e6d0f2e003c333977d06c63974141839f212e46548a981c90b561e3a007c2370b2e003c1458703029e0cd416d8145227a068a02ec20d297e0224be980090f261a54021860a808b001c01a820d25c6001c01a803901120384a5f80132fa600ea021d79f030d00ee13780090da2207c3fb803b102e1ecc021854b16de2fbc09e8b2a8087335c711813d1e4900ee13780090da2209437e87e9103e1fdc3be81b7059600ec2a5804317022f843188bb4808719fcb89863517bd00ee4c6867f29ae0e8470f8f1d050e334a01cc007006a52fc009800900065f4c2ec803905c604cc194809d087a18bc9358f130a962f7201cc003000e00d4be985730006001c01a97d3007206143c240398026000c00380352fa6210c00197d3297e00242ec826f0da220943f4881f0fee1e1415880390076152c5b48bdd17aa04f40c18bd6807717647898183008900e6666854b164500d6a5f8013000e00e40218069000e010c00180130076018c01a803900aa4f6cbb8800900be52d440f83970fee07cc24181e105fe14c497783e52c46050431482fb013e1a144464043802600ec1ed8039806a001c2348039061a01d430183308073000c009803b00c600d400386cd00ba00e4290962e807301dc9f780a902f900d6009803b000e00e4021803500d3173c1cb403580aa4f6c01a805f89ba089c1d540358006018c02a93db0b865dc400494b5072e207c41284832cd200d43fb87e90dfa14c430392ef0132086c41c83fb24164af455a40438076004c1ed80398076004c2e1800300c65dc40048007008600e436487c7027612240e9814127861374b8994bd059650cc11089748073010c00180130076018c003800900725dc41d594b5104a1bf436680af00ea170c290805f00d2050431995f280d3057c1fc865d0849017e2e1977105fe017c31a842c8087001c00180130076018c021805d807e23d2021c0070006004c01d806311ea00e601c82648077001c009803b05c60884021806d0d1e26dc237808c8087001ca0d803b8076004c021805d00e2001c009803b00da01a4021805d047208dc24780090d9a0224290825b1282136c40f88250fee1fa437e807f0132182a03fc0890b2e26540eb4069800e004c01d804300ba01b400485cf011209bc03f861909ba136c40f88250fee1fa437e80990e3a15345da80690fdd026604c831311621c544508015064e04f4686409992621e6c430813d081a29da03fc089046e165c1fd870305162aa405f971c80bb01b400185732cd204fa021c01300761c84189889e80770174021803b00e302242e9403b800e004c366805d008600ec05780750e4a064402f866700e20d2419a8611109501c6392820f0686035412c8ab5126a0b2201dc0070026017402180090ace06041bd817901121374a18826f09b603c4a01882507ca1fa401d807105aa01a603483131b1234a4b24801480d32ba4547964915dd00ee13784dd06f600ec03f831300d22b1a03fcd59014e0052034c31314f228cc0b58ac08077137426d88250fd2207c3fb849500765e3c1898a93132e0c9c576403b89b6209437e87e9103e1fdc3b4803b1d2619fc3f8926a807700ec00a85fb2c92344201dc483062600ec0348ad914fa05ac57340699476592451c404380ba02c400180130086032c3f9854b00d1010e00180130eca10dc366807f00ba001c00484830e3e05e4beb84dd296a139441287e90132010c19a833729a6035204cc6ab01320c4c3ad8d7c81332b7cb248adc80bb001c009805d157e100a02ec0070132004c044840306f6017410a96010fd64e6c969817c8133026400940cb8f12351a04cc00314220c4c59e85411ac900f61fc97528027001c009803d04ee032a041c37706fe0d042ee403d8196026401e8013000e033406c95352a7e49a4029838501060cc206cc007002600f404c80cb019a226c06c83ed09f613342ca80830b7e49a49ed92b728a206cc2148427027611ac2f38406810716541bf83770106196425b834104be3f7a06cc03d013216540658007019a226cba58221036604ec1e240cd8b2a521c144848101561962065c099019600f201cc6c700720dec10a8073019a133427d92b7075210a4b0080b729f10336363822102fa0c3c21481432c02184432e94f881330334003809901b6027400980d905be020444d83ec81031eec28b808101ce1d5204ec20d044204cc19a809c81b7033400382e70d2d036606680070bbe0262066c00701325f4c44d83ed000e00f444d80990026534c09680cd00ea035419a813302064c4c9ed8fdf036614ca066d7d3078902d69b981328133001c04c8abf1136004c01e80cd07da2afc09a85d3023602d41af898501b203ac2db804b0c9d0366364800b01b6066418440cd8026226c0038099157e00f41f68209157e04d436485d3036a0d0c05a835f061e261406f80ea816b0bc41ca40998026226c04c8a4a815311a41bd8429256e4a645b3409f84420d2419a93ef013b035423385808133004c44d803d04ca295a03bc20f08d20dec214807725321faa01ec013000632140038003007a317c2a58b0a80ef11a417d8222807f142401f405b93820eb41ae85308027001c009805b297e01dc17180cd01b2243c110868f0df20084172930d011b119c0f4407781121be428785d30789)))) (q (q (ReplayFast.packedGroup 6 0xc31e86528187499c04f40b18a963072057d7792dd614ca054d1b9215610448e7409f8d1e48442dc409d826a04c408884a4813313841314097a7da0fe40214093812637c204ac003006e3092049c6330e965ada048c00304e1023618885e506bd022e0168eeb28620ffa044c003056d020e223819a8103000c700407f8006375203cc0032d0101de35086a3023901d61e580751fb617147f7407587ae0f448914071803a041a036c0031105019e11e8b0f190a2fec60a8a9718a9018e330888c80c30184001874680c3000c03080030e210186490874880bb034408b40299122017c22080610b2e4e3c9f694f706aa00a4237895312e6120cab9867703ca018c163857f00ce145485c805c80d3087c0ec40678866015ea288688805301849c793ed00a60d5422094f70b2e025c4a9931108e6120cab980f900c600a410d86650c120434089805701da066c35c405780ae1884bb54029800601849c783550882165c9f694f712a6120cab98063245a555423980ff01f24c44014805f00d24fa436582690db6128c28c806680d301849c784410b2e53dc4a995732dda01a401581b280d301842cb938f27da1104a7b8953090655cc03186c506aa11cc07f80f9262200a404b866505e60434089826900cf258450740638d4e489408c866480c3584c808969e80bf49d4af7840108921bba02ec0030d9501660018036808b01146d0403996be152c01c8dd502f237aa028c59d0e71011670380451baa0a0c31980391bd6500c1f286170ffa1e04684873d0fe901162a58b5e80874dbc22f923c807b17f46d940398a822d7a01ac493244900a605f938c804f30dc29f8c3c80430ebc1d680c10509006602883ac801b0734042400796ce0212001c007001a00840148999000e003401480210032009c001889b047600e4a4280348073008401480070032009c11d85f51136001c4a38035810a2332001c007001a008400197d30186025c0ed88f48007001c006802925f20314063866b2b2e00840018042805300840038003117900860038087018e031401086c704ba00a4106803925f25ac4a8a838f006a52fc28889131572495cba2866d125e505408f82eb0652243c171953f0d1e019c273822d06ce11341ee87a30ed21df417b801511da5e1446a4035806a00e600380031132152c47789808053008412e92470d8e001c043802500525ac4317803902ae5d148f78329067251ac112819f09aa13744bc926b136614f44c54039805200d608580208053001c00189b50a76150c4d0885713010086003803500424be401480c7018a565c19c866b05c604ca014c00700424be401a820d1136031c0628025003219c4be99423027225a401490bf0072227449b4039a5c61d8ca398903089a5b82014c025003204e406380c50ce20244049890d13d2261c0f589391149008601a80070052009400c80270006271c12188df12aa53ec01c8393132651ac0104039810e024404a919321420a5c8b64035800e00d4a5f92f9018e03143389423007242fca3a8ea2806b226c0038003138e273401a8007000626d4a358543130100d60038003136a021c4c984e9299620748f48035297e273a01ac0250032025415a863b0c5e18a44e4400d800e003444d803d000e00d497c80c7018a02e412e96b12e3a0b8ca5f866c801b001c006889b0079010e05c80c708ee031433580951186230446488cf117622dc459863b08ae466201ec8af108a0c4c466400d800e024c44d94bf001a00f409d8abf08060f1201ec007004a006409894bf006a226c00380c725f20314338942325f2031c0628671007213d429280c3017202440498211109a0e4426091048073251c30a400d800e009400c8131000e00d497c80c7018a19c4a1180390d4a226c04980970a6e010c00380c700721a940064039800e009400c94bf026200e434e8007006a4be406380c50ce2508c44d8093012e14dc01e804380b201e201ec007018e00e434e800d8126025c01a889b001a14dc00c80b925224be406286712846251c23a84e70b020d0c01a8007018e4be40628671284600a41d8889b010e1c6c0e183bf03be1b7c26b400d803202e494880c5018e030ca6880970122024c291808b001a14e41a6895910b500e600380c50172031c06194d106160ca401a92f90ce2508c01483b1113600e401e80d700f100f600c80b92522031406380c329a24be44a3885708ea139c2bd8581068a00f407a86ea807b024404a806d10ea25944734039803202e494880c5018e030ca6885230116003443a887910e2579c43640358006001c47e80070006219c189892c8027012cb00400f8a2e178c2e384be8013145c0c04007806a001c00782770012004c0078007006a00e4218403b93c2027201cc7bb08de027416f80808027001c00485df00690026a5f8007006a003c00997d309c610c401c8007006a5f4c0048007006a003c09681b709f6020c47a85bf00460ac49ed92b7036610a421380b700c205542b040398026003c003803500125f4c01d803d11e900260078007006a004c004823d0bbe0152004c003001e004c6418035025a001c106823d00aa5f4c2ec80090572213a004c00318be0024a5f8c87008613da007c035000e003c282812b0041003e0038035001e0b8c347846f0139003e0038035297e004c01c80892fa6) (q (ReplayFast.packedGroup 6 0x36aa017c02f27d901360018c228097165cbb095ef07fe034c060805c80571b6c28c809080375aeca1840058072012ca5f857f0b020134b1494cd265a1ba442a86ef0d3a0cf4384833b0a6206cca0b94d308de03fc07c80f30056006c9218839000a022c290404d8b02012c02980bd29a601340fb801b0b3d01362c0805329a60c7405e80f9009a05442bf94bf0b42015c02a851702661b9c353849122ea020a02ac0530b42534c026857f00aa14842c1845280ab52fc2c080530b4202bca6980f907a6015202bc053017a02fc2c0846f0b42534c07980f9009a15fca5f8005015e128402ac13512c20da2002c51b000a09a411e805500cd014e026804b0e5501362c0804b217e1a1407f80b702de1c1c9f984748097034402585810882076a025c0d103b6112440740478892500a020d4bf110500f6a0c808480771b3403a4029890614cca1896692bf9009e35b86c10a41006e48093b2802b006c00a88e3004a14c200dd5ef00350096241941e8037238c01c80292c26160200ac0010082144428b88e3283e005434d85b90b6e467c0238385007a00e400d401591c6010428b941f0a2200f401c80150b7216dc023919f070a006e89e819b24d20b8c09980b50989005601e8039002a014c00d40158082145c47180152f5216542cd803d005204e411d802505c618f4a5f803a8037010428b88e3002a00f4bd485950b361664a0f801b00da00c200dc3b50c7a08ea00ac039007a1a8c2cd801b009a590c2df804f0b2a1f2c025805300ae0c24376859b005200542ca87cb0082144407488e30192146c01e80390b020d243428027037a01fc5878017161a108c06e8bea80ff2d7c60d80170151015e0208511007a00e40cd80030989014e0dc819a809b010428d859511c6014c042804d0b32145cbf1851101d2166c01e8039033606e40448021161d011ebbf85b8808300e42bf403d91c600e401e80410b7216fc351869b008e279c9d34041807a238c01c802924221a24347846708de27642bf84dd0a2e0104b3180030c5e005c1a48883065218fc93580458a96375a020c003007215fc26e868f08de119c344862f0052010400b834911060ca431f926b16c101064719662807b00e44db80e30b7d00e6106800080534be40148469007a00e41a3803dac6600a201cc2fb0d190086010832a80534fb447080390d124be4347846f0166165c2db802912a61cc4bba403980720d0401440398b2e4fb4a28862a805f015c41c4021810231a41c98c48802b0a34b5e95b0801b00040018015001a00bc0108df6805f000c4014021800600340008cff1b521b5435d8ddb0d521a749238df12a3237e41a9869f195a032ca068def1be618ec0e54019800600dcb40400d802a000404880190a8e15140018b4d001a010200cc5450a8e0004048801500060064a8c925f16a22d3432d869f16c2154c2418b4b248e2d642f9940d03ce2d6a00cc54700810056000800314d2151c4f8400da73e5ed2000c0030002003453989210f190036001800113e200342a68a60801b0034000800313e200dc03c86cd01b6506c00a8a750f7e29745158a710d9a025c537801702d613740e987c904b50056001800110a21b3406d803700f2023400d9677002a299c24797d71362534c38483a30e4a05fc37740158002000c2a089f0801b000c52180018002143c020800d0626000c4298001000606ba006c001000606bc000850f0082152c03f4001802a00340178041000634240918c2d003200046fe820114a100060018d0900023684a678cb31c1607dc703803d03a900060018cb30042382c171948d06623714051809b000202ac42f88e88043000c70680030a9a371401c80448033000c00a802f0082152c6ea4015805e0104001831310a60c4c0018037001a00bc0208d0104022522006c02f0082000c00c80370626280c6808d0319f6008467c800d19ea023c32895ed104a1fa42a68541064e33dc67e85630029023e4db80c4804300bc2a58040803300bc02080031a12048c00c813500060f8c6f080811b6614841c9802121ed00660178041011e000c68481231bc202046d98019072602c487d85f70be6382c6fe82e30c7a5e9c347846f252102c60178081000637846d9839309de023c00c89890162128c06f863d0566382c2bc85f703f9037eaa581930b0102c6893817302e240d40c99154811f00bc03ac0030ca630b2020c00316be0c4c596402f8006248492386d50d3604d40178b4b16b22d445a78b2d0726049c0108afd21f617dc2f98b5d16ae0b8c31e85b723f61a3a017c921000600bc2a58dc6805f000c9238921005e152c6e7402f8006491c490813500c2038405880410726008487d85f729b90086001971f004227cc1d783ad28a6034c068802f02ca09ac047807502e605b41e48fc88163248400180b0808304d4001863d0082008406f854b1955038e8fd858081c304940918cf881bf0b8c1988001013636dc6df839321f643ac2f98299052a36f486f90e5284608dc0f140dd87d21b7c2e440db8006194c539402380460e8206cc0031855008e39a802300b23602011c37b01b2008c16940d981b2062c1bd89a70a2e035a06cc18b01ae02863f5837b0a2e04bc05d8011ac020284b04801081af000c32840cd8006290a024c0492bf9032e36a86db0d361aecbda851e818b) (ReplayFast.packedGroup 6 0x1cc025401b983600742cb800500da1aac0308065019e18bc045940f00365cb2013c01f00aa009400e8021009a1e4404a401f892a0244002806d0d561b4400e8025002a083406c85491836007c04783bd0a2618bc1a482cb28910086ad58024803f165c4cd853d0021007601b8079003a5f4c01b865a803b00dc2b2401b81321a4a008c003002237ac414869f003633f43da831314ce0024610401b806e3792009d7d30019002e2cb97b50015004636d80110a2a372400886db0a3601642a589fc802300ac6f180590359002e2cb85b9046e508c181940a800f08e404d400580060014017801f0042002c4418013002220a43f58791000e01c4bce40138c824e541a184d080230044017801f000a006c0108013018200a491f80908027004400f800b000a008400d932d078e11240144011803e002c441801100265ab499640139106002c00d8021000a00bc00f81ed002e1b3407980fd01f2009c00980fb005a08e411b80310cf6023408a9751003900c601680f905c202fc334827c805b00bc00d801f0042030405f800b11060044a9a866b0dd1009e00d802f0b2a166c0d480f905c209f2008d40b08da05d2005c021005e007c0028003001600442cc80270b6a024421087ea804f001c0484011805e000c00585951106008400f80150e0e004419d835a8023006c376400b805e16e400f802f00420044005801b0026024407d88830d9a009c290845a804f220c106808d005a009c0cd92eb24225a9c09987070676213a013c0692eb5004e01e87eb00ce08dc087849f2e6d002e017801500160242008c003005e001400f8021002220a4003c03d1172001c1bd808880230084017801f00364f6c00987eb009e04c4054849f0021004e9348021005e007c00d8005006a08ec1bf80128043000c01780210b2e00f400288288043007c01785972f6a007c0178597058a0fcc97c801b0c86534c048401f800a000c3da401d899214940fc401b804e006c02086c30d3a00144418021003a007c0ac876280430084002869d0082006c013802f010a1a6c16289950a2e01f425240218d86220c0138021005e006c0428041002a1afc360869d000a1c1c3b187bb0a2e003c252806b046e499c0d0402780361b0c0028059067e27c2010c0390081006e01780410d861b0434d80051106006c104820f041a0d1c0da81650b6e0dec1bb837f026a4a4401397b70062008401d823704a609d2010c2090c2215ea00dc02f0d3616dc01780410d86220c024837700a6000400d83490bca0b8416d921100c6008406a405392de00ba024c33b067a213a020c6c3000a1a7a017c003006e0014410402986c2101a002d4bf006e00a4002865a80530014048802f0e3e00a4017c0050016017423880e50906010430c8049005e50c40cb85312c220acc030404989064f6c02988b52ae50106072938f11d601040728857046e00bc15e857c808359a424196a325de20e4373801a805f03941bc88570bca06c4251837b000a55cc4ba85850d860d4a014c00b000a1b34ab9802f286200a40249417010a1d74bcd402f800a0dec16b8522804b016403f4021829a07c4086819a801700bc051837b06f2002c34d8041004a0082020c5b9002a48443ff809e8043002c361801501421b0c35f863c8017028c1bd8381005e002c01080030526497cb5d824505ae220ca67817505ce1a3c07c863d014a5a8c042805a804300bc051837b06f20084012c05f28050086376833d0672027402094cf00ae0b9c34780f90c7a028c1c0800b002a0dec0128041299e02743768339067a015c03781ed054a0294b5185b9010a193c03b8929294a00845af406f85ce1a3c07c833d0672128c9c1863d03de01ba02bc0d50c6e015c3434025804a02e406387090dd9009638686890d1e195c2f8400b86f20dec35086a52d5e1204012848706ae12742dc80410bca002c48380c302ce01d202fd0d70682017a051c02f014650c424185312bde217c4d3953f0b42005402e97b5273e148a054c04f2d45028e0548339014602ac2df86550e1216dc350953f01f2166c255863d2f3902ae05480a30caa010419e87bc81531bb434d85b68147565c00a94230143013429d8c20813b0cec32b86ee813716f404240958a8a306a017c649005d014e93480528037006c047c0031842150457e408b8006309a02dcb0f17f631541f38c8f0e4630d2023c003183d006e045805b011e222c102820b0906215c37780470cbe14cc29893b90036000c04a8c2c80b7016c047d51900e9016e002805b0121022e002809080b7000c1a4939509060014bf486ef0a6614c402d81dd27d2022c04780f7055a1f0a047c19b0946505c9cd8429099a017c101408b8a664fa40d092e103390206002899a80b305a40064053880214c2008c0bb0fd60dec09789a70021006602c801901161374029808f01362eb45d8853f0102242a04dc08f0a9a150475880811e55023e4d7882c80a7006404584dd09da02b42b680530103028404040198116023c26e89a72fa621f42a686f306f60062047c08b09ba1b34a3b825a8117000c6d34089842a1082040c37b0fd60eec0278080810700540484081813a12b2037c06f00ff000c5074009928e0022036c003185d015e068805680cf251c0c0405d928e1ec2011c0231b29015e06981d080ab000c60e40538006))) (q (ReplayFast.packedGroup 4 0x6403381d31051003e008801b003a021411b82391106003c1a940118122001c00e801b010a08e400f80110d421664441864f0042005c48f87628043007400d8085000a007c106807b04e604cc96089de802f08340cd975127d214a43b14011803a16dc4a9941f1445001e00e801b25f2165c0088017010a001c0028597271e254c021401f80b20da2003c237000e003e0078000802f004400d801d0b2e001c97c86cd002e00f4004820106f600fc11b84bb000a1b2c0824017800a231400e80110016006c02c8061002e13b427c8a632b56371a00bc01f00421134414859725f2503443d8491002d008635586d1104a1bf433e862f02be20a200bc5e90101004600e809103760d4a005c01b003a01840438601002e2a0c0068239046e002c01080111be90086007801fa9ba2d72008c0050cea14ec04b80108017007400b800d1506006c00a801f0c7a002c4bb401f8b2e4214323826d2e59006e441801f000a01b4355802500c2006c00b86d1104a207437e91e91852008406c96dd071a5c4c22b8329059604cc0264021803a005424c401b803e018400d86010bf20364028808a803f018427689d30042011a00dc00500da1aac01286d1104a1bf400f8055004e006c0bc80110a765f4c026401b8d9a007401280e5000a006c06c80510d96) (q (ReplayFast.packedGroup 3 0xc00240078006001a004c0030012151c0034005800a3752004c0051bed001e5af800580060074002800d002a001c02e8352800f00740418005801202440048011003a002c003800f000a0804b9f8825103a1bf48f480171be6382470280331bfd005e002800f003a08041bd80090022002c00b87cd1be9005eb9f881d23d2209437e96d9014e024c7014009802200740078007000a002c00d8059002e08041bd80092db2035c53780a714d9005e003801100160014409881100b21b3400b80cd004623dcadf89d52e25005e00b8b5d16922d840b58828802f01142a588291ba605ac6cd4011803a003c003801b09ba) (ReplayFast.packedGroup 0 0xc00289d9000100160488003292e0032001c00300260022001c0070a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36118 : (runProg 6 (evenMask 217) (s36118,get4 s36118 0) p36118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h64 h94 h96 h100 h111 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s36118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,(R Z6790 u111 111),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R Z4745 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1920,(R (R (R Z5074 u20 20) u90 90) u93 93),Z1920,Z1920⟩,⟨Z2683,(R Z5501 u27 27),Z2683,Z2683⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4062 u27 27) u78 78),Z6932,(R Z190 u100 100)⟩,⟨Z1023,(R Z4838 u100 100),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z5178 u20 20),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2903 u64 64),(R Z5690 u100 100),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z386,(R Z4295 u90 90),(R Z7167 u111 111),Z386⟩,⟨Z1385,(R (R (R Z4909 u20 20) u78 78) u100 100),Z1385,Z1385⟩,⟨Z2260,(R (R Z5321 u27 27) u90 90),Z2260,Z2260⟩,⟨Z3352,Z5769,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z563 28),Z4568,(R Z7627 u111 111),(R u28 Z563 28)⟩,⟨Z1758,(R (R Z4999 u78 78) u100 100),Z1758,Z1758⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z5405 u90 90),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3596,Z5846,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z6827 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4763 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5094 u20 20) u27 27),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2761,(R Z5549 u93 93),Z2761,Z2761⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4112 u78 78),(R Z7020 u116 116),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),Z4855,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R (R Z5203 u86 86) u90 90),Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z5709,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z451,(R Z4348 u27 27),Z7241,Z451⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4930 u78 78) u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2292 u100 100),(R (R Z5356 u90 90) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3425,Z5785,Z3425,Z3425⟩⟩,⟨⟨(R Z597 u92 92),Z4628,(R Z7727 u111 111),(R Z597 u92 92)⟩,⟨Z1802,(R Z5015 u78 78),Z1802,Z1802⟩,⟨(R u121 Z2548 121),(R (R Z5429 u27 27) u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z5866,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u78 78),(R Z6872 u116 116),(R u65 Z62 65)⟩,⟨(R Z914 u90 90),(R Z4783 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z5132 u20 20) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2849,(R Z5653 u100 100),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),(R Z4172 u20 20),Z7060,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z4872,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z5258 u86 86),Z2212,Z2212⟩,⟨(R u121 Z3056 121),Z5729,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z500,(R Z4418 u93 93),Z7342,Z500⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4948 u78 78) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5372 u90 90),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,Z5804,Z3498,Z3498⟩⟩,⟨⟨Z657,Z4670,(R Z7825 u116 116),Z657⟩,⟨Z1826,(R Z5032 u78 78),Z1826,Z1826⟩,⟨Z2613,(R Z5460 u27 27),Z2613,Z2613⟩,⟨Z3716,Z6732,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,Z6893,(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z4802 u27 27),Z961,Z961⟩,⟨Z2055,(R Z5154 u20 20),Z2055,Z2055⟩,⟨Z2866,(R Z5670 u100 100),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z339 7),(R Z4235 u86 86),Z7091,(R u7 Z339 7)⟩,⟨(R u96 Z1225 96),Z4891,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2244,(R Z5294 u86 86),Z2244,Z2244⟩,⟨(R (R Z3232 u61 61) u64 64),Z5750,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z541,(R Z4504 u100 100),(R Z7510 u116 116),Z541⟩,⟨(R u65 Z1703 65),(R (R Z4965 u27 27) u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2425,(R Z5389 u90 90),Z2425,Z2425⟩,⟨Z3548,Z5825,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),Z4712,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1843,(R Z5048 u78 78),Z1843,Z1843⟩,⟨Z2659,(R Z5479 u27 27),Z2659,Z2659⟩,⟨Z3783,Z6756,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z6804 u116 116),(R u1 Z12 1)⟩,⟨(R u96 Z794 96),(R Z4750 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1924,(R (R Z5080 u20 20) u90 90),Z1924,Z1924⟩,⟨(R Z2691 u20 20),(R Z5505 u27 27),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4080 u78 78),Z6942,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4842 u100 100),Z1049,Z1049⟩,⟨(R u121 Z2121 121),(R Z5184 u20 20),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5695 u100 100),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4300 u90 90),(R Z7172 u116 116),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),(R (R Z4914 u20 20) u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,(R (R Z5325 u27 27) u90 90),Z2269,Z2269⟩,⟨Z3359,Z5773,Z3359,Z3359⟩⟩,⟨⟨Z573,Z4586,Z7642,Z573⟩,⟨(R Z1762 u100 100),(R Z5003 u78 78),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2509 57),(R Z5409 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z5850,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z6856,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4767 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5098 u20 20) u27 27),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5559 u93 93),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4120 u78 78),(R (R Z7034 u111 111) u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z4859,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),(R (R Z5207 u86 86) u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,Z5713,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4356 u27 27),(R Z7275 u111 111),Z459⟩,⟨Z1553,(R (R Z4935 u78 78) u86 86),Z1553,Z1553⟩,⟨(R u46 Z2296 46),(R (R Z5360 u90 90) u100 100),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3441,Z5789,Z3441,Z3441⟩⟩,⟨⟨Z615,Z4640,(R Z7788 u111 111),Z615⟩,⟨(R Z1813 u100 100),(R Z5019 u78 78),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2560,(R (R Z5447 u27 27) u100 100),Z2560,Z2560⟩,⟨Z3658,Z5872,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u86 86),(R Z6878 u111 111),(R u65 Z66 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4788 u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2019 71),(R (R Z5136 u20 20) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,(R Z5658 u100 100),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),(R Z4180 u20 20),Z7067,(R u71 Z327 71)⟩,⟨Z1177,Z4876,Z1177,Z1177⟩,⟨Z2223,(R Z5269 u86 86),Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z5733,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4478 u100 100),(R Z7393 u116 116),(R Z518 u27 27)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R (R Z4952 u27 27) u78 78) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5377 u90 90),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3505,Z5809,Z3505,Z3505⟩⟩,⟨⟨(R u46 Z667 46),Z4680,(R (R Z7830 u111 111) u116 116),(R u46 Z667 46)⟩,⟨Z1830,(R Z5036 u78 78),Z1830,Z1830⟩,⟨Z2632,(R Z5465 u27 27),Z2632,Z2632⟩,⟨Z3750,Z6740,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z156,Z4030,Z6897,Z156⟩,⟨Z968,(R Z4806 u27 27),Z968,Z968⟩,⟨Z2070,(R Z5163 u20 20),Z2070,Z2070⟩,⟨Z2873,(R Z5674 u100 100),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4254 u27 27) u90 90),Z7117,(R u7 Z343 7)⟩,⟨(R Z1231 u86 86),Z4895,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2248,(R Z5301 u86 86),Z2248,Z2248⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z5755,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z546,Z4516,Z7542,Z546⟩,⟨Z1723,(R (R Z4973 u78 78) u93 93),Z1723,Z1723⟩,⟨(R u46 Z2456 46),(R Z5393 u90 90),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3564,Z5831,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),Z4732,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z5052 u78 78),Z1893,Z1893⟩,⟨(R Z2663 u116 116),(R Z5484 u27 27),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3789,Z6760,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z6812,(R u1 Z16 1)⟩,⟨(R Z806 u78 78),(R (R Z4754 u20 20) u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1931,(R (R Z5084 u20 20) u90 90),Z1931,Z1931⟩,⟨Z2738,(R (R Z5523 u93 93) u100 100),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4092 u78 78),(R Z6957 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4847 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5190 u20 20),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z5700 u100 100),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4312 u90 90),(R Z7200 u116 116),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z4920 u20 20) u78 78),Z1393,Z1393⟩,⟨Z2275,(R (R Z5335 u90 90) u93 93),Z2275,Z2275⟩,⟨Z3385,Z5777,Z3385,Z3385⟩⟩,⟨⟨Z581,Z4596,Z7667,Z581⟩,⟨Z1770,(R Z5007 u78 78),Z1770,Z1770⟩,⟨(R u57 Z2518 57),(R Z5413 u90 90),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z5855,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z6863,(R u65 Z34 65)⟩,⟨Z882,(R Z4774 u86 86),Z882,Z882⟩,⟨(R u7 Z1986 7),(R (R Z5108 u20 20) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,(R Z5570 u93 93),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4130 u20 20) u27 27),Z7046,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z4863,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2191,(R (R Z5219 u27 27) u86 86),Z2191,Z2191⟩,⟨(R u57 Z3029 57),Z5717,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4376 u93 93) u100 100),(R Z7288 u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R (R Z4940 u78 78) u90 90) u100 100),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5364 u90 90),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3452,Z5794,Z3452,Z3452⟩⟩,⟨⟨Z638,Z4646,Z7798,Z638⟩,⟨Z1817,(R Z5023 u78 78),Z1817,Z1817⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5451 u27 27) u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,Z6716,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u27 27),Z6884,(R u65 Z70 65)⟩,⟨(R Z943 u27 27),(R Z4792 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2041,(R Z5142 u20 20),Z2041,Z2041⟩,⟨Z2857,(R Z5662 u100 100),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4189 u86 86) u90 90),Z7075,(R u71 Z331 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4882,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2236 u111 111),(R Z5273 u86 86),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3092 u58 58) u64 64),Z5737,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z523,(R Z4487 u100 100),(R Z7432 u116 116),Z523⟩,⟨(R u1 Z1672 1),(R (R Z4957 u27 27) u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R Z5381 u90 90),Z2404,Z2404⟩,⟨Z3524,Z5815,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R Z7843 u111 111),(R u7 Z707 7)⟩,⟨Z1834,(R Z5040 u78 78),Z1834,Z1834⟩,⟨Z2638,(R Z5469 u27 27),Z2638,Z2638⟩,⟨Z3757,Z6744,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4040,Z6903,(R Z164 u20 20)⟩,⟨Z1002,(R Z4810 u27 27),Z1002,Z1002⟩,⟨(R Z2077 u100 100),(R Z5170 u20 20),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2877,(R Z5679 u100 100),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z363 71),(R Z4274 u90 90),(R Z7143 u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z4900,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z5312 u86 86),Z2252,Z2252⟩,⟨(R (R Z3263 u111 111) u125 125),Z5760,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u28 Z552 28),Z4541,(R Z7562 u116 116),(R u28 Z552 28)⟩,⟨Z1735,(R (R Z4991 u78 78) u100 100),Z1735,Z1735⟩,⟨Z2463,(R Z5397 u90 90),Z2463,Z2463⟩,⟨Z3581,Z5837,Z3581,Z3581⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4736 u27 27) u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1899,(R Z5056 u78 78),Z1899,Z1899⟩,⟨Z2668,(R Z5489 u27 27),Z2668,Z2668⟩,⟨Z3799,Z6764,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,Z6820,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4759 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1947 u54 54),(R (R (R Z5090 u20 20) u27 27) u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5542 u93 93),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4100 u78 78),Z6983,Z247⟩,⟨Z1088,Z4851,Z1088,Z1088⟩,⟨(R u46 Z2149 46),(R (R Z5198 u86 86) u90 90),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5704 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4334 u27 27),Z7220,(R u65 Z430 65)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R (R Z4925 u78 78) u86 86) u100 100),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2284,(R (R Z5352 u90 90) u100 100),Z2284,Z2284⟩,⟨Z3413,Z5781,Z3413,Z3413⟩⟩,⟨⟨Z590,Z4616,Z7681,Z590⟩,⟨Z1788,(R Z5011 u78 78),Z1788,Z1788⟩,⟨(R u121 Z2541 121),(R Z5417 u90 90),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z5860,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R Z6867 u116 116),(R u1 Z38 1)⟩,⟨Z906,(R Z4779 u86 86),Z906,Z906⟩,⟨(R u7 Z1993 7),(R (R Z5128 u20 20) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,(R Z5581 u93 93),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u20 20),(R Z7050 u111 111),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z4867,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R (R Z5248 u86 86) u100 100),Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z5723,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4408 u93 93),Z7299,(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1586 96),(R (R Z4944 u78 78) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5368 u90 90),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3472,Z5799,Z3472,Z3472⟩⟩,⟨⟨(R Z651 u93 93),Z4655,(R Z7817 u116 116),(R Z651 u93 93)⟩,⟨Z1822,(R Z5028 u78 78),Z1822,Z1822⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5456 u27 27),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3690,Z6725,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,Z6888,(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,(R Z4797 u90 90),Z948,Z948⟩,⟨Z2049,(R Z5148 u20 20),Z2049,Z2049⟩,⟨Z2862,(R Z5666 u100 100),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4195 u27 27) u86 86),Z7083,(R u7 Z335 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4887,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2240 u111 111),(R Z5283 u86 86),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z5745,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z531,(R Z4495 u100 100),Z7473,Z531⟩,⟨(R u65 Z1695 65),(R (R Z4961 u27 27) u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2413,(R Z5385 u90 90),Z2413,Z2413⟩,⟨Z3534,Z5819,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R (R Z7849 u111 111) u116 116),(R u7 Z716 7)⟩,⟨Z1838,(R Z5044 u78 78),Z1838,Z1838⟩,⟨Z2655,(R Z5473 u27 27),Z2655,Z2655⟩,⟨Z3776,Z6749,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z181,Z4048,Z6920,Z181⟩,⟨(R Z1019 u116 116),(R Z4817 u93 93),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z2082 u100 100),(R Z5174 u20 20),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2888,(R Z5685 u100 100),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),(R Z4284 u90 90),(R Z7155 u111 111),(R u71 Z367 71)⟩,⟨Z1378,(R (R (R Z4904 u20 20) u78 78) u86 86),Z1378,Z1378⟩,⟨Z2256,(R (R Z5317 u27 27) u90 90),Z2256,Z2256⟩,⟨Z3326,Z5765,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4560,Z7577,Z557⟩,⟨Z1746,(R (R Z4995 u78 78) u100 100),Z1746,Z1746⟩,⟨Z2498,(R Z5401 u90 90),Z2498,Z2498⟩,⟨Z3586,Z5841,Z3586,Z3586⟩⟩,⟨⟨(R Z779 u32 32),(R Z4741 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1905,(R (R Z5067 u20 20) u86 86),Z1905,Z1905⟩,⟨Z2674,(R Z5493 u27 27),Z2674,Z2674⟩,⟨Z3805,Z6772,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z6791 u116 116),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),(R Z4746 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1921,(R (R (R Z5076 u20 20) u90 90) u100 100),Z1921,Z1921⟩,⟨(R Z2688 u20 20),(R Z5502 u27 27),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4064 u27 27) u78 78),Z6934,(R Z191 u100 100)⟩,⟨Z1032,(R Z4839 u100 100),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z5180 u20 20),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5691 u100 100),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4297 u90 90),(R Z7168 u116 116),Z387⟩,⟨Z1386,(R (R Z4910 u20 20) u78 78),Z1386,Z1386⟩,⟨Z2261,(R (R Z5322 u27 27) u90 90),Z2261,Z2261⟩,⟨Z3353,Z5770,Z3353,Z3353⟩⟩,⟨⟨Z564,Z4571,(R (R Z7630 u111 111) u116 116),Z564⟩,⟨(R Z1759 u100 100),(R (R Z5000 u78 78) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5406 u90 90),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3606,Z5847,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z6828,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4764 u20 20),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u118 118),(R (R Z5095 u20 20) u27 27),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2764,(R Z5550 u93 93),Z2764,Z2764⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4114 u78 78),Z7021,(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1135 7),Z4856,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R (R Z5204 u86 86) u90 90),Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z5710,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R Z4351 u27 27),Z7267,Z452⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4931 u78 78) u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2293 u100 100),(R (R Z5357 u90 90) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3427,Z5786,Z3427,Z3427⟩⟩,⟨⟨(R Z598 u92 92),Z4629,(R (R Z7730 u111 111) u116 116),(R Z598 u92 92)⟩,⟨Z1803,(R Z5016 u78 78),Z1803,Z1803⟩,⟨(R u121 Z2550 121),(R (R Z5443 u27 27) u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,Z5868,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u20 20),Z6874,(R u65 Z63 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4784 u27 27) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z5133 u20 20) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,(R Z5654 u100 100),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),(R Z4176 u20 20),Z7061,(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z4873,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,(R Z5261 u86 86),Z2213,Z2213⟩,⟨(R u121 Z3057 121),Z5730,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4472 u100 100),(R Z7381 u116 116),(R Z514 u27 27)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z4949 u78 78) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5374 u90 90),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z5805,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z659 46),Z4672,Z7826,(R u46 Z659 46)⟩,⟨Z1827,(R Z5033 u78 78),Z1827,Z1827⟩,⟨Z2619,(R Z5461 u27 27),Z2619,Z2619⟩,⟨Z3729,Z6733,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,Z6894,(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,(R Z4803 u27 27),Z964,Z964⟩,⟨Z2058,(R Z5155 u20 20),Z2058,Z2058⟩,⟨Z2868,(R Z5671 u100 100),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),(R Z4236 u86 86),(R Z7093 u116 116),(R u7 Z340 7)⟩,⟨(R u96 Z1226 96),Z4892,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,(R Z5295 u86 86),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),Z5751,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R Z4506 u100 100),Z7511,Z543⟩,⟨(R u65 Z1704 65),(R (R Z4969 u78 78) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2426,(R Z5390 u90 90),Z2426,Z2426⟩,⟨Z3550,Z5826,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1844,(R Z5049 u78 78),Z1844,Z1844⟩,⟨(R Z2660 u116 116),(R Z5481 u27 27),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3784,Z6757,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z6806,(R u1 Z13 1)⟩,⟨(R u96 Z801 96),(R (R Z4751 u20 20) u86 86),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1925,(R (R Z5081 u20 20) u90 90),Z1925,Z1925⟩,⟨(R Z2692 u20 20),(R Z5506 u27 27),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4082 u78 78),Z6950,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4843 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R Z5185 u20 20),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z5696 u100 100),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),Z7195,(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),(R (R Z4915 u20 20) u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,(R (R Z5326 u27 27) u90 90),Z2271,Z2271⟩,⟨Z3373,Z5774,Z3373,Z3373⟩⟩,⟨⟨Z574,Z4588,(R Z7657 u111 111),Z574⟩,⟨Z1763,(R Z5004 u78 78),Z1763,Z1763⟩,⟨(R u57 Z2512 57),(R Z5410 u90 90),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z5851,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z6858,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4769 u27 27) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R (R Z5099 u20 20) u27 27),Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5563 u93 93),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4124 u20 20) u86 86),(R Z7036 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z4860,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5212 u27 27) u86 86),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z5714,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z462,(R Z4362 u27 27),(R Z7276 u116 116),Z462⟩,⟨Z1568,(R (R Z4936 u78 78) u86 86),Z1568,Z1568⟩,⟨(R u46 Z2304 46),(R (R Z5361 u90 90) u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,Z5790,Z3443,Z3443⟩⟩,⟨⟨Z621,Z4642,(R Z7789 u116 116),Z621⟩,⟨(R Z1814 u100 100),(R Z5020 u78 78),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2576,(R (R Z5448 u27 27) u100 100),Z2576,Z2576⟩,⟨Z3661,Z6713,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u90 90),(R Z6879 u116 116),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z4789 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z5137 u20 20) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,(R Z5659 u100 100),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u20 20),Z7068,(R u71 Z328 71)⟩,⟨Z1182,Z4877,Z1182,Z1182⟩,⟨Z2224,(R Z5270 u86 86),Z2224,Z2224⟩,⟨Z3069,Z5734,Z3069,Z3069⟩⟩,⟨⟨(R Z519 u27 27),(R Z4484 u100 100),(R Z7397 u116 116),(R Z519 u27 27)⟩,⟨Z1659,(R (R (R Z4954 u27 27) u78 78) u100 100),Z1659,Z1659⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5378 u90 90),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3506,Z5810,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z670 46),Z4684,(R Z7831 u111 111),(R u46 Z670 46)⟩,⟨Z1831,(R Z5037 u78 78),Z1831,Z1831⟩,⟨Z2634,(R Z5466 u27 27),Z2634,Z2634⟩,⟨Z3754,Z6741,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z159,Z4031,(R Z6898 u111 111),Z159⟩,⟨Z969,(R Z4807 u27 27),Z969,Z969⟩,⟨Z2071,(R Z5164 u20 20),Z2071,Z2071⟩,⟨Z2874,(R Z5675 u100 100),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4258 u90 90) u93 93),Z7121,(R u7 Z344 7)⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨Z2249,(R Z5305 u86 86),Z2249,Z2249⟩,⟨(R (R Z3259 u125 125) u128 128),Z5757,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4524,(R Z7544 u116 116),Z547⟩,⟨Z1724,(R (R Z4975 u78 78) u93 93),Z1724,Z1724⟩,⟨(R u46 Z2458 46),(R Z5394 u90 90),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3566,Z5833,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4733 u20 20) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,(R Z5053 u78 78),Z1894,Z1894⟩,⟨(R Z2664 u116 116),(R Z5486 u27 27),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3791,(R Z6761 u111 111),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z6814,(R u1 Z17 1)⟩,⟨Z811,(R (R Z4756 u20 20) u100 100),Z811,Z811⟩,⟨(R u46 Z1933 46),(R (R Z5085 u20 20) u90 90),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5530 u93 93) u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4093 u78 78),Z6976,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z4848 u100 100),Z1077,Z1077⟩,⟨Z2131,(R Z5192 u20 20),Z2131,Z2131⟩,⟨(R u57 Z2941 57),(R Z5701 u100 100),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4322 u27 27) u100 100),Z7203,(R u65 Z424 65)⟩,⟨(R u28 Z1410 28),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2278,(R (R Z5336 u90 90) u93 93),Z2278,Z2278⟩,⟨Z3386,Z5778,Z3386,Z3386⟩⟩,⟨⟨Z583,Z4600,(R Z7671 u116 116),Z583⟩,⟨Z1773,(R Z5008 u78 78),Z1773,Z1773⟩,⟨(R u57 Z2522 57),(R Z5414 u90 90),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z5856,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z6864,Z35⟩,⟨Z884,(R Z4775 u86 86),Z884,Z884⟩,⟨(R u7 Z1987 7),(R (R Z5111 u20 20) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2827,(R Z5575 u93 93),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4136 u20 20) u93 93),Z7047,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z4864,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R Z5220 u27 27) u86 86),Z2194,Z2194⟩,⟨(R u57 Z3030 57),Z5718,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4394 u93 93),(R Z7292 u116 116),(R Z488 u78 78)⟩,⟨(R Z1579 u27 27),(R (R Z4941 u78 78) u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5365 u90 90),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3469,Z5795,Z3469,Z3469⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4648,(R Z7801 u116 116),(R (R Z646 u78 78) u93 93)⟩,⟨Z1819,(R Z5025 u78 78),Z1819,Z1819⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5452 u27 27) u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3670,Z6717,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u100 100),Z6885,(R u65 Z71 65)⟩,⟨Z944,(R Z4793 u90 90),Z944,Z944⟩,⟨Z2042,(R Z5143 u20 20),Z2042,Z2042⟩,⟨Z2858,(R Z5663 u100 100),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4191 u86 86) u90 90),Z7078,(R u71 Z332 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4883,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2237 u111 111),(R Z5274 u86 86),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z5740,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z525,(R Z4488 u100 100),Z7433,Z525⟩,⟨(R u65 Z1689 65),(R (R Z4958 u27 27) u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,(R Z5382 u90 90),Z2407,Z2407⟩,⟨Z3528,Z5816,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),Z4696,(R Z7844 u116 116),(R u7 Z710 7)⟩,⟨Z1835,(R Z5041 u78 78),Z1835,Z1835⟩,⟨Z2639,(R Z5470 u27 27),Z2639,Z2639⟩,⟨Z3762,(R Z6745 u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4042,Z6905,(R Z165 u20 20)⟩,⟨Z1008,(R Z4811 u27 27),Z1008,Z1008⟩,⟨(R Z2078 u100 100),(R Z5171 u20 20),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2878,(R Z5680 u100 100),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),(R Z4276 u90 90),Z7148,(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z4901,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,(R (R (R Z5313 u27 27) u90 90) u93 93),Z2253,Z2253⟩,⟨Z3318,Z5761,Z3318,Z3318⟩⟩,⟨⟨(R u28 Z554 28),Z4544,(R (R Z7564 u111 111) u116 116),(R u28 Z554 28)⟩,⟨Z1736,(R (R Z4992 u78 78) u100 100),Z1736,Z1736⟩,⟨(R u46 Z2469 46),(R Z5398 u90 90),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3582,Z5838,Z3582,Z3582⟩⟩,⟨⟨Z758,(R (R Z4737 u78 78) u93 93),Z758,Z758⟩,⟨Z1900,(R (R (R Z5057 u20 20) u86 86) u90 90),Z1900,Z1900⟩,⟨Z2669,(R Z5490 u27 27),Z2669,Z2669⟩,⟨Z3800,Z6766,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z6822,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4760 u20 20),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R (R Z5091 u20 20) u27 27),Z1951,Z1951⟩,⟨(R Z2745 u61 61),(R Z5544 u93 93),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z267,(R Z4103 u78 78),Z6987,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z4852,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),(R (R Z5199 u86 86) u90 90),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2955 121),(R Z5705 u100 100),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u27 27),(R Z7225 u116 116),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z4926 u78 78) u86 86),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2287,(R (R Z5353 u90 90) u100 100),Z2287,Z2287⟩,⟨Z3415,Z5782,Z3415,Z3415⟩⟩,⟨⟨(R Z593 u92 92),Z4618,(R Z7682 u111 111),(R Z593 u92 92)⟩,⟨Z1789,(R Z5012 u78 78),Z1789,Z1789⟩,⟨(R u121 Z2542 121),(R (R Z5421 u27 27) u93 93),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z5861,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,Z6868,(R u1 Z39 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4780 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5129 u20 20) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,(R Z5584 u93 93),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R Z4164 u20 20),(R Z7051 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z4868,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R (R Z5249 u86 86) u100 100),Z2206,Z2206⟩,⟨(R u121 Z3047 121),Z5725,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4412 u93 93),Z7300,(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1588 96),(R (R Z4945 u78 78) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5369 u90 90),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3473,Z5800,Z3473,Z3473⟩⟩,⟨⟨Z653,Z4662,(R Z7821 u116 116),Z653⟩,⟨Z1823,(R Z5029 u78 78),Z1823,Z1823⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5457 u27 27),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3691,(R Z6728 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,Z6889,(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,(R Z4798 u90 90),Z950,Z950⟩,⟨Z2052,(R Z5149 u20 20),Z2052,Z2052⟩,⟨Z2863,(R Z5667 u100 100),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4208 u86 86) u100 100),Z7084,(R u7 Z336 7)⟩,⟨(R u96 Z1213 96),Z4888,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2241 u111 111),(R Z5285 u86 86),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z5746,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4496 u100 100),(R Z7477 u116 116),Z535⟩,⟨(R u65 Z1698 65),(R (R Z4962 u27 27) u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2418,(R Z5386 u90 90),Z2418,Z2418⟩,⟨Z3545,Z5820,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R Z7851 u116 116),(R u7 Z719 7)⟩,⟨Z1839,(R Z5045 u78 78),Z1839,Z1839⟩,⟨Z2656,(R Z5474 u27 27),Z2656,Z2656⟩,⟨Z3778,Z6751,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4050 u20 20) u78 78),Z6924,Z184⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4819 u93 93),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2083,(R Z5175 u20 20),Z2083,Z2083⟩,⟨Z2897,(R Z5686 u100 100),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R Z4286 u90 90),(R Z7156 u116 116),(R u71 Z368 71)⟩,⟨Z1379,(R (R (R Z4905 u20 20) u78 78) u90 90),Z1379,Z1379⟩,⟨Z2257,(R (R Z5318 u27 27) u90 90),Z2257,Z2257⟩,⟨Z3328,Z5766,Z3328,Z3328⟩⟩,⟨⟨(R u28 Z558 28),Z4561,(R Z7603 u116 116),(R u28 Z558 28)⟩,⟨Z1755,(R (R Z4996 u78 78) u100 100),Z1755,Z1755⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5402 u90 90),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3589,Z5842,Z3589,Z3589⟩⟩,⟨⟨Z780,(R Z4742 u78 78),Z780,Z780⟩,⟨Z1911,(R (R Z5071 u20 20) u86 86),Z1911,Z1911⟩,⟨Z2677,(R Z5494 u27 27),Z2677,Z2677⟩,⟨Z3806,Z6773,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z6794,(R u1 Z6 1)⟩,⟨(R u96 Z790 96),(R Z4747 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1922,(R (R Z5077 u20 20) u90 90),Z1922,Z1922⟩,⟨(R Z2689 u20 20),(R Z5503 u27 27),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4074 u78 78) u100 100),Z6938,(R Z192 u100 100)⟩,⟨Z1044,(R Z4840 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z5181 u20 20),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,(R Z5692 u100 100),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u90 90),Z7169,(R u1 Z389 1)⟩,⟨Z1387,(R (R Z4911 u20 20) u78 78),Z1387,Z1387⟩,⟨Z2262,(R (R Z5323 u27 27) u90 90),Z2262,Z2262⟩,⟨Z3355,Z5771,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z565 28),Z4580,(R Z7632 u116 116),(R u28 Z565 28)⟩,⟨(R Z1760 u100 100),(R (R Z5001 u78 78) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5407 u90 90),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3608,Z5848,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z6833,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4765 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5096 u20 20) u27 27),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5552 u93 93),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4116 u78 78),(R Z7031 u111 111),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1137 7),Z4857,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5205 u86 86) u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z5711,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R Z4352 u27 27),(R Z7270 u116 116),Z453⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4933 u78 78) u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2294 u100 100),(R (R Z5358 u90 90) u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3428,Z5787,Z3428,Z3428⟩⟩,⟨⟨Z599,Z4630,(R Z7732 u116 116),Z599⟩,⟨Z1805,(R Z5017 u78 78),Z1805,Z1805⟩,⟨(R u121 Z2551 121),(R (R Z5444 u27 27) u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3654,Z5869,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u20 20),(R Z6875 u111 111),(R u65 Z64 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4785 u90 90) u93 93),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5134 u20 20) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,(R Z5655 u100 100),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R Z4177 u20 20),Z7064,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z4874,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,(R Z5266 u86 86),Z2217,Z2217⟩,⟨(R u121 Z3058 121),Z5731,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R Z4474 u100 100),Z7382,Z515⟩,⟨(R u96 Z1640 96),(R (R Z4950 u78 78) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5375 u90 90),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,Z5806,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z661 46),Z4675,(R Z7827 u111 111),(R u46 Z661 46)⟩,⟨Z1828,(R Z5034 u78 78),Z1828,Z1828⟩,⟨Z2620,(R Z5462 u27 27),Z2620,Z2620⟩,⟨Z3732,Z6736,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,Z6895,(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,(R Z4804 u27 27),Z966,Z966⟩,⟨Z2059,(R Z5156 u20 20),Z2059,Z2059⟩,⟨Z2869,(R Z5672 u100 100),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z341 7),(R Z4244 u86 86),Z7111,(R u7 Z341 7)⟩,⟨Z1227,Z4893,Z1227,Z1227⟩,⟨Z2246,(R Z5296 u86 86),Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),Z5753,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R Z4508 u100 100),Z7513,Z544⟩,⟨Z1706,(R (R Z4971 u78 78) u93 93),Z1706,Z1706⟩,⟨Z2427,(R Z5391 u90 90),Z2427,Z2427⟩,⟨Z3551,Z5827,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z733 71),Z4724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z5050 u78 78),Z1871,Z1871⟩,⟨(R Z2661 u116 116),(R Z5482 u27 27),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3786,Z6758,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z6810,(R u1 Z14 1)⟩,⟨(R u96 Z803 96),(R (R Z4752 u20 20) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u46 Z1926 46),(R (R Z5082 u20 20) u90 90),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2719,(R Z5508 u27 27),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4084 u78 78),Z6951,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u86 86),(R Z4844 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2125 121),(R Z5186 u20 20),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5698 u100 100),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u90 90),Z7198,(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R (R Z4916 u20 20) u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,(R (R (R Z5328 u90 90) u93 93) u100 100),Z2272,Z2272⟩,⟨Z3382,Z5775,Z3382,Z3382⟩⟩,⟨⟨Z577,Z4590,(R Z7665 u116 116),Z577⟩,⟨(R Z1764 u100 100),(R Z5005 u78 78),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2515 57),(R Z5411 u90 90),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3612,Z5852,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z6860 u111 111),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4772 u86 86) u100 100),Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z5100 u20 20) u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),(R Z5564 u93 93),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4126 u20 20) u90 90),Z7038,(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z4861,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5215 u27 27) u86 86),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z5715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,(R Z4364 u27 27),(R Z7285 u116 116),Z470⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R (R Z4937 u27 27) u78 78) u90 90),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2310,(R (R Z5362 u90 90) u100 100),Z2310,Z2310⟩,⟨Z3446,Z5791,Z3446,Z3446⟩⟩,⟨⟨Z623,Z4644,(R Z7791 u111 111),Z623⟩,⟨(R Z1815 u100 100),(R Z5021 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5449 u27 27) u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,Z6714,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u90 90),(R (R Z6881 u111 111) u116 116),(R u65 Z68 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4790 u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2030,(R Z5138 u20 20),Z2030,Z2030⟩,⟨Z2855,(R Z5660 u100 100),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u20 20),Z7070,(R u71 Z329 71)⟩,⟨Z1186,Z4878,Z1186,Z1186⟩,⟨Z2230,(R Z5271 u86 86),Z2230,Z2230⟩,⟨Z3071,Z5735,Z3071,Z3071⟩⟩,⟨⟨Z520,(R Z4485 u100 100),(R Z7409 u116 116),Z520⟩,⟨(R u1 Z1663 1),(R (R Z4955 u27 27) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5379 u90 90),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3517,Z5812,Z3517,Z3517⟩⟩,⟨⟨(R Z673 u30 30),Z4688,(R Z7832 u116 116),(R Z673 u30 30)⟩,⟨Z1832,(R Z5038 u78 78),Z1832,Z1832⟩,⟨Z2635,(R Z5467 u27 27),Z2635,Z2635⟩,⟨Z3755,Z6742,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4032,(R Z6899 u116 116),(R Z162 u20 20)⟩,⟨Z997,(R Z4808 u27 27),Z997,Z997⟩,⟨Z2072,(R Z5165 u20 20),Z2072,Z2072⟩,⟨Z2875,(R Z5676 u100 100),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4260 u90 90) u93 93),Z7124,(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z4897,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R Z5308 u86 86),Z2250,Z2250⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z5758,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),Z4528,(R Z7550 u116 116),(R u28 Z549 28)⟩,⟨Z1726,(R (R Z4977 u78 78) u93 93),Z1726,Z1726⟩,⟨Z2459,(R Z5395 u90 90),Z2459,Z2459⟩,⟨Z3568,Z5835,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4734 u78 78) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,(R Z5054 u78 78),Z1895,Z1895⟩,⟨Z2665,(R Z5487 u27 27),Z2665,Z2665⟩,⟨Z3793,(R Z6762 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z6815 u111 111),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4757 u20 20),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z5086 u20 20) u90 90),Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5532 u93 93),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4095 u78 78),(R Z6980 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z4849,Z1079,Z1079⟩,⟨Z2136,(R (R (R Z5196 u86 86) u90 90) u100 100),Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R Z5702 u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4330 u27 27),Z7204,(R u65 Z427 65)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R (R Z4922 u27 27) u78 78) u86 86),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2280,(R (R Z5337 u90 90) u93 93),Z2280,Z2280⟩,⟨Z3388,Z5779,Z3388,Z3388⟩⟩,⟨⟨Z585,Z4603,Z7672,Z585⟩,⟨Z1779,(R Z5009 u78 78),Z1779,Z1779⟩,⟨(R u121 Z2535 121),(R Z5415 u90 90),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z5857,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z6865,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4776 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z5113 u20 20) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,(R Z5578 u93 93),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4142 u20 20) u100 100),Z7048,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z4865,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R (R Z5225 u86 86) u93 93),Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z5720,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4403 u93 93),Z7293,(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R (R Z4942 u78 78) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5366 u90 90),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3470,Z5796,Z3470,Z3470⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4652,(R Z7806 u116 116),(R (R Z649 u78 78) u93 93)⟩,⟨Z1820,(R Z5026 u78 78),Z1820,Z1820⟩,⟨Z2596,(R Z5454 u27 27),Z2596,Z2596⟩,⟨Z3672,Z6719,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4010,Z6886,Z88⟩,⟨Z945,(R Z4794 u90 90),Z945,Z945⟩,⟨Z2044,(R Z5146 u20 20),Z2044,Z2044⟩,⟨Z2859,(R Z5664 u100 100),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4192 u86 86) u90 90),(R Z7080 u116 116),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),Z4885,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2238 u111 111),(R Z5275 u86 86),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z5741,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z526,(R Z4492 u100 100),Z7470,Z526⟩,⟨(R u65 Z1692 65),(R (R Z4959 u27 27) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,(R Z5383 u90 90),Z2409,Z2409⟩,⟨Z3530,Z5817,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z713 7),Z4698,(R (R Z7846 u111 111) u116 116),(R u7 Z713 7)⟩,⟨Z1836,(R Z5042 u78 78),Z1836,Z1836⟩,⟨Z2651,(R Z5471 u27 27),Z2651,Z2651⟩,⟨Z3763,(R Z6746 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4044,Z6906,(R Z166 u20 20)⟩,⟨(R Z1017 u92 92),(R Z4812 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2079 u100 100),(R Z5172 u20 20),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2884,(R Z5682 u100 100),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z365 71),(R Z4278 u90 90),Z7152,(R u71 Z365 71)⟩,⟨(R u28 Z1302 28),Z4902,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,(R (R (R Z5315 u27 27) u90 90) u100 100),Z2254,Z2254⟩,⟨Z3319,Z5762,Z3319,Z3319⟩⟩,⟨⟨Z555,Z4548,(R Z7566 u116 116),Z555⟩,⟨Z1743,(R (R Z4993 u78 78) u100 100),Z1743,Z1743⟩,⟨Z2472,(R Z5399 u90 90),Z2472,Z2472⟩,⟨Z3583,Z5839,Z3583,Z3583⟩⟩,⟨⟨Z769,(R (R Z4739 u78 78) u100 100),Z769,Z769⟩,⟨Z1902,(R (R Z5063 u20 20) u86 86),Z1902,Z1902⟩,⟨Z2671,(R Z5491 u27 27),Z2671,Z2671⟩,⟨Z3801,Z6767,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z6823,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4761 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R (R Z5092 u20 20) u27 27),Z1954,Z1954⟩,⟨Z2757,(R Z5547 u93 93),Z2757,Z2757⟩⟩,⟨⟨Z269,(R Z4104 u78 78),(R Z6990 u116 116),Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z4853,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2164,(R (R Z5200 u86 86) u90 90),Z2164,Z2164⟩,⟨(R u121 Z2956 121),(R Z5706 u100 100),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4340 u27 27),Z7227,Z436⟩,⟨Z1458,(R (R Z4927 u78 78) u86 86),Z1458,Z1458⟩,⟨(R Z2289 u100 100),(R (R Z5354 u90 90) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3422,Z5783,Z3422,Z3422⟩⟩,⟨⟨(R Z595 u92 92),Z4619,(R Z7687 u116 116),(R Z595 u92 92)⟩,⟨Z1790,(R Z5013 u78 78),Z1790,Z1790⟩,⟨(R u121 Z2544 121),(R (R Z5424 u27 27) u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,Z5862,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3973 u78 78),Z6869,(R u1 Z40 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4781 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5130 u20 20) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2839,(R Z5585 u93 93),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R Z4168 u20 20),Z7054,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z4869,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z5254 u86 86) u100 100),Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z5727,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4414 u93 93),Z7303,Z493⟩,⟨(R u96 Z1589 96),(R (R Z4946 u78 78) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5370 u90 90),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,Z5801,Z3489,Z3489⟩⟩,⟨⟨Z654,Z4666,Z7823,Z654⟩,⟨Z1824,(R Z5030 u78 78),Z1824,Z1824⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5458 u27 27),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3694,(R Z6729 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,Z6890,(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,(R (R Z4799 u27 27) u93 93),Z952,Z952⟩,⟨Z2053,(R Z5150 u20 20),Z2053,Z2053⟩,⟨Z2864,(R Z5668 u100 100),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R Z4213 u86 86),Z7086,(R u7 Z337 7)⟩,⟨Z1215,Z4889,Z1215,Z1215⟩,⟨Z2242,(R Z5287 u86 86),Z2242,Z2242⟩,⟨Z3211,Z5747,Z3211,Z3211⟩⟩,⟨⟨Z538,(R Z4500 u100 100),(R Z7484 u116 116),Z538⟩,⟨(R u65 Z1700 65),(R (R Z4963 u27 27) u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,(R Z5387 u90 90),Z2420,Z2420⟩,⟨Z3546,Z5821,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),Z4706,(R (R Z7852 u111 111) u116 116),(R u7 Z720 7)⟩,⟨Z1841,(R Z5046 u78 78),Z1841,Z1841⟩,⟨Z2657,(R Z5476 u27 27),Z2657,Z2657⟩,⟨Z3780,Z6752,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4058 u78 78) u90 90),Z6925,Z188⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4821 u93 93),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2086 57),(R Z5176 u20 20),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5687 u100 100),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4292 u90 90),Z7158,(R u71 Z369 71)⟩,⟨Z1381,(R (R (R Z4906 u20 20) u27 27) u78 78),Z1381,Z1381⟩,⟨Z2258,(R (R Z5319 u27 27) u90 90),Z2258,Z2258⟩,⟨Z3335,Z5767,Z3335,Z3335⟩⟩,⟨⟨(R u28 Z560 28),Z4563,(R Z7615 u111 111),(R u28 Z560 28)⟩,⟨Z1756,(R (R Z4997 u78 78) u100 100),Z1756,Z1756⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5403 u90 90),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3591,Z5843,Z3591,Z3591⟩⟩,⟨⟨(R Z781 u32 32),(R Z4743 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1914,(R (R Z5072 u20 20) u86 86),Z1914,Z1914⟩,⟨Z2678,(R Z5497 u27 27),Z2678,Z2678⟩,⟨Z3809,(R Z6776 u111 111),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z6795,(R u1 Z7 1)⟩,⟨Z791,(R Z4749 u78 78),Z791,Z791⟩,⟨Z1923,(R (R Z5078 u20 20) u90 90),Z1923,Z1923⟩,⟨(R Z2690 u20 20),(R Z5504 u27 27),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z194,(R (R Z4076 u78 78) u100 100),Z6939,Z194⟩,⟨Z1046,(R Z4841 u100 100),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z5182 u20 20),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5693 u100 100),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4299 u90 90),(R (R Z7170 u111 111) u116 116),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),(R (R Z4913 u20 20) u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2267,(R (R Z5324 u27 27) u90 90),Z2267,Z2267⟩,⟨Z3357,Z5772,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z566 28),Z4584,(R Z7641 u116 116),(R u28 Z566 28)⟩,⟨(R Z1761 u100 100),(R Z5002 u78 78),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2507,(R Z5408 u90 90),Z2507,Z2507⟩,⟨Z3609,Z5849,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R Z6854 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4766 u20 20),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5097 u20 20) u27 27),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5557 u93 93),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4118 u78 78),(R Z7032 u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z4858,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5206 u86 86) u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5712,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,(R Z4354 u27 27),Z7274,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4934 u78 78) u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R (R Z5359 u90 90) u100 100),Z2295,Z2295⟩,⟨Z3430,Z5788,Z3430,Z3430⟩⟩,⟨⟨Z609,Z4631,(R Z7780 u116 116),Z609⟩,⟨Z1808,(R Z5018 u78 78),Z1808,Z1808⟩,⟨Z2556,(R (R Z5445 u27 27) u100 100),Z2556,Z2556⟩,⟨Z3656,Z5871,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3981 u86 86),(R Z6876 u116 116),(R u65 Z65 65)⟩,⟨Z917,(R (R Z4787 u90 90) u100 100),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z5135 u20 20) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,(R Z5656 u100 100),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4179 u20 20),(R Z7066 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z4875,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2219,(R Z5268 u86 86),Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z5732,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4476 u100 100),(R Z7392 u111 111),(R Z517 u27 27)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z4951 u78 78) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5376 u90 90),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3503,Z5807,Z3503,Z3503⟩⟩,⟨⟨Z663,Z4676,(R Z7828 u116 116),Z663⟩,⟨Z1829,(R Z5035 u78 78),Z1829,Z1829⟩,⟨Z2623,(R Z5464 u27 27),Z2623,Z2623⟩,⟨Z3735,Z6739,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4028,Z6896,Z141⟩,⟨Z967,(R Z4805 u27 27),Z967,Z967⟩,⟨Z2064,(R Z5158 u20 20),Z2064,Z2064⟩,⟨Z2872,(R Z5673 u100 100),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z342 7),(R Z4248 u86 86),Z7114,(R u7 Z342 7)⟩,⟨(R u96 Z1228 96),Z4894,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,(R Z5297 u86 86),Z2247,Z2247⟩,⟨Z3255,Z5754,Z3255,Z3255⟩⟩,⟨⟨Z545,(R Z4510 u100 100),(R Z7520 u116 116),Z545⟩,⟨Z1712,(R (R Z4972 u78 78) u93 93),Z1712,Z1712⟩,⟨Z2454,(R Z5392 u90 90),Z2454,Z2454⟩,⟨Z3563,Z5830,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),Z4730,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z5051 u78 78),Z1879,Z1879⟩,⟨(R Z2662 u116 116),(R Z5483 u27 27),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3787,Z6759,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z6811,(R u1 Z15 1)⟩,⟨(R u96 Z804 96),(R (R Z4753 u20 20) u27 27),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1928,(R (R Z5083 u20 20) u90 90),Z1928,Z1928⟩,⟨Z2735,(R (R Z5522 u93 93) u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4086 u78 78),Z6952,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4846 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),(R Z5188 u20 20),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5699 u100 100),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u90 90),(R Z7199 u111 111),(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),(R (R Z4919 u20 20) u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,(R (R Z5330 u90 90) u93 93),Z2274,Z2274⟩,⟨Z3384,Z5776,Z3384,Z3384⟩⟩,⟨⟨Z579,Z4594,Z7666,Z579⟩,⟨Z1765,(R Z5006 u78 78),Z1765,Z1765⟩,⟨(R u57 Z2516 57),(R Z5412 u90 90),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z5854,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z6861 u116 116),(R u65 Z33 65)⟩,⟨Z871,(R Z4773 u86 86),Z871,Z871⟩,⟨(R u7 Z1984 7),(R (R Z5101 u20 20) u27 27),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z5569 u93 93),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4128 u20 20) u90 90),Z7041,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z4862,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R (R Z5218 u27 27) u86 86),Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z5716,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,(R Z4366 u27 27),(R Z7287 u111 111),Z481⟩,⟨(R Z1577 u32 32),(R (R (R Z4938 u78 78) u90 90) u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2321 u61 61),(R Z5363 u90 90),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z5793,Z3447,Z3447⟩⟩,⟨⟨Z625,Z4645,(R Z7796 u116 116),Z625⟩,⟨(R Z1816 u100 100),(R Z5022 u78 78),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5450 u27 27) u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,Z6715,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u27 27),(R Z6883 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4791 u90 90),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2036,(R Z5141 u20 20),Z2036,Z2036⟩,⟨Z2856,(R Z5661 u100 100),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),(R Z4188 u20 20),Z7074,(R u71 Z330 71)⟩,⟨Z1198,Z4881,Z1198,Z1198⟩,⟨Z2235,(R Z5272 u86 86),Z2235,Z2235⟩,⟨(R u28 Z3091 28),Z5736,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z522,(R Z4486 u100 100),(R Z7421 u116 116),Z522⟩,⟨(R u1 Z1666 1),(R (R Z4956 u27 27) u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,(R Z5380 u90 90),Z2402,Z2402⟩,⟨Z3519,Z5814,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4692,(R Z7842 u116 116),Z705⟩,⟨Z1833,(R Z5039 u78 78),Z1833,Z1833⟩,⟨Z2637,(R Z5468 u27 27),Z2637,Z2637⟩,⟨Z3756,Z6743,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,Z4038,Z6900,Z163⟩,⟨Z999,(R Z4809 u27 27),Z999,Z999⟩,⟨Z2076,(R Z5167 u20 20),Z2076,Z2076⟩,⟨Z2876,(R Z5678 u100 100),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4266 u90 90) u100 100),Z7138,(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z4898,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,(R Z5310 u86 86),Z2251,Z2251⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z5759,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z551,Z4535,(R Z7559 u116 116),Z551⟩,⟨Z1729,(R (R Z4978 u78 78) u93 93),Z1729,Z1729⟩,⟨Z2461,(R Z5396 u90 90),Z2461,Z2461⟩,⟨Z3570,Z5836,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4735 u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R Z5055 u78 78),Z1897,Z1897⟩,⟨Z2667,(R Z5488 u27 27),Z2667,Z2667⟩,⟨Z3795,Z6763,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,Z6818,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4758 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1942 46),(R (R Z5087 u20 20) u90 90),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5540 u93 93),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4096 u78 78),Z6981,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z4850,Z1082,Z1082⟩,⟨(R u46 Z2147 46),(R (R Z5197 u86 86) u90 90),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2946 57),(R Z5703 u100 100),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4332 u27 27),Z7208,(R u65 Z428 65)⟩,⟨(R u28 (R (R Z1418 u20 20) u27 27) 28),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u28 (R (R Z1418 u20 20) u27 27) 28),(R u28 (R (R Z1418 u20 20) u27 27) 28)⟩,⟨Z2281,(R (R Z5339 u90 90) u93 93),Z2281,Z2281⟩,⟨Z3390,Z5780,Z3390,Z3390⟩⟩,⟨⟨Z587,Z4614,(R Z7679 u111 111),Z587⟩,⟨Z1787,(R Z5010 u78 78),Z1787,Z1787⟩,⟨(R u121 Z2538 121),(R Z5416 u90 90),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,Z5858,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z6866 u111 111),(R u1 Z37 1)⟩,⟨Z894,(R Z4777 u86 86),Z894,Z894⟩,⟨(R u7 Z1992 7),(R (R Z5127 u20 20) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,(R Z5579 u93 93),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4144 u20 20) u100 100),Z7049,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z4866,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R (R Z5247 u86 86) u100 100),Z2198,Z2198⟩,⟨(R u121 Z3045 121),Z5722,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4404 u93 93),Z7295,(R Z490 u90 90)⟩,⟨(R u96 Z1585 96),(R (R Z4943 u78 78) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5367 u90 90),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z5797,Z3471,Z3471⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4654,(R Z7810 u116 116),(R (R Z650 u78 78) u93 93)⟩,⟨Z1821,(R Z5027 u78 78),Z1821,Z1821⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5455 u27 27),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3689,Z6720,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,Z6887,(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,(R Z4795 u90 90),Z947,Z947⟩,⟨Z2047,(R Z5147 u20 20),Z2047,Z2047⟩,⟨Z2860,(R Z5665 u100 100),Z2860,Z2860⟩⟩,⟨⟨Z334,(R (R Z4193 u27 27) u86 86),Z7081,Z334⟩,⟨(R (R Z1207 u20 20) u32 32),Z4886,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2239,(R Z5276 u86 86),Z2239,Z2239⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z5744,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z529,(R Z4494 u100 100),(R Z7472 u116 116),Z529⟩,⟨(R u65 Z1694 65),(R (R Z4960 u27 27) u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,(R Z5384 u90 90),Z2411,Z2411⟩,⟨Z3531,Z5818,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R Z7848 u116 116),(R u7 Z714 7)⟩,⟨Z1837,(R Z5043 u78 78),Z1837,Z1837⟩,⟨Z2652,(R Z5472 u27 27),Z2652,Z2652⟩,⟨Z3775,Z6748,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z179,Z4046,Z6918,Z179⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4815 u93 93),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z2081 u100 100),(R Z5173 u20 20),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2885,(R Z5684 u100 100),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),(R Z4282 u90 90),Z7154,(R u71 Z366 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4903,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2255,(R (R Z5316 u27 27) u90 90),Z2255,Z2255⟩,⟨Z3322,Z5763,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z556 28),Z4554,Z7572,(R u28 Z556 28)⟩,⟨Z1744,(R (R Z4994 u78 78) u100 100),Z1744,Z1744⟩,⟨(R Z2479 u64 64),(R Z5400 u90 90),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3585,Z5840,Z3585,Z3585⟩⟩,⟨⟨Z773,(R Z4740 u78 78),Z773,Z773⟩,⟨Z1903,(R (R Z5066 u20 20) u86 86),Z1903,Z1903⟩,⟨Z2672,(R Z5492 u27 27),Z2672,Z2672⟩,⟨Z3803,Z6771,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z6826 u111 111),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4762 u20 20),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R (R Z5093 u20 20) u27 27),Z1957,Z1957⟩,⟨Z2758,(R Z5548 u93 93),Z2758,Z2758⟩⟩,⟨⟨Z286,(R Z4108 u78 78),Z7012,Z286⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨Z2166,(R (R Z5201 u86 86) u90 90),Z2166,Z2166⟩,⟨(R u121 Z2957 121),(R Z5707 u100 100),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4342 u27 27),Z7231,Z440⟩,⟨Z1461,(R (R Z4929 u78 78) u86 86),Z1461,Z1461⟩,⟨(R Z2290 u100 100),(R (R Z5355 u90 90) u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3424,Z5784,Z3424,Z3424⟩⟩,⟨⟨(R Z596 u92 92),Z4624,Z7708,(R Z596 u92 92)⟩,⟨Z1791,(R Z5014 u78 78),Z1791,Z1791⟩,⟨(R u121 Z2547 121),(R (R Z5427 u27 27) u93 93),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z5864,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u78 78),(R Z6871 u111 111),(R u1 Z45 1)⟩,⟨(R Z913 u86 86),(R Z4782 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1997 7),(R (R Z5131 u20 20) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,(R Z5586 u93 93),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),(R Z4170 u20 20),Z7056,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z4870,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R (R Z5256 u86 86) u100 100),Z2210,Z2210⟩,⟨(R u121 Z3055 121),Z5728,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z497,(R Z4416 u93 93),Z7334,Z497⟩,⟨(R Z1605 u93 93),(R (R Z4947 u78 78) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5371 u90 90),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3491,Z5802,Z3491,Z3491⟩⟩,⟨⟨(R u46 Z656 46),Z4668,(R Z7824 u111 111),(R u46 Z656 46)⟩,⟨Z1825,(R Z5031 u78 78),Z1825,Z1825⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5459 u27 27),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3696,Z6731,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4021,Z6892,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z4801 u27 27) u100 100),Z958,Z958⟩,⟨Z2054,(R Z5151 u20 20),Z2054,Z2054⟩,⟨Z2865,(R Z5669 u100 100),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),(R Z4232 u86 86),Z7088,(R u7 Z338 7)⟩,⟨(R u96 Z1217 96),Z4890,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2243,(R Z5290 u86 86),Z2243,Z2243⟩,⟨Z3231,Z5748,Z3231,Z3231⟩⟩,⟨⟨Z540,(R Z4502 u100 100),(R Z7488 u116 116),Z540⟩,⟨(R u65 Z1701 65),(R (R Z4964 u27 27) u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z5388 u90 90),Z2423,Z2423⟩,⟨Z3547,Z5822,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),Z4707,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1842,(R Z5047 u78 78),Z1842,Z1842⟩,⟨Z2658,(R Z5477 u27 27),Z2658,Z2658⟩,⟨Z3782,Z6755,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4060 u78 78) u90 90),Z6928,(R Z189 u100 100)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z4824 u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5177 u20 20),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5688 u100 100),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4294 u90 90),(R Z7161 u116 116),(R u71 Z370 71)⟩,⟨Z1384,(R (R (R Z4907 u20 20) u78 78) u93 93),Z1384,Z1384⟩,⟨Z2259,(R (R Z5320 u27 27) u90 90),Z2259,Z2259⟩,⟨Z3351,Z5768,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z562 28),Z4564,(R Z7624 u111 111),(R u28 Z562 28)⟩,⟨Z1757,(R (R Z4998 u78 78) u100 100),Z1757,Z1757⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z5404 u90 90),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3594,Z5844,Z3594,Z3594⟩⟩,⟨⟨(R Z782 u32 32),(R Z4744 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1919,(R (R (R Z5073 u20 20) u27 27) u90 90),Z1919,Z1919⟩,⟨Z2680,(R Z5499 u27 27),Z2680,Z2680⟩,⟨Z3818,Z6789,Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36118 ok36118)
