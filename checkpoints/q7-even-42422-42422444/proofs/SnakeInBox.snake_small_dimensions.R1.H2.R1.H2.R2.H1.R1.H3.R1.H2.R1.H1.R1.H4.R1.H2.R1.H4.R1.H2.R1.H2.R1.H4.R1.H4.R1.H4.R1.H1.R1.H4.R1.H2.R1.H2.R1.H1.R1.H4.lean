import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 8633850929201975492632) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1597507) (lf 8634085149367948017748) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 6789140490831622602772) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637880969) (lf 8412526031313100505116) (lf 15637880969) (lf 15637880969)) (node (lf 7047159817) (lf 134700912476192) (lf 7047159817) (lf 7047159817)) (node (lf 135805726941383) (lf 1044917583902081046) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108525670547) (lf 954846692946640920) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 6510223439) (lf 7453223270889304653832) (lf 6510223439) (lf 6510223439)) (node (lf 16040943791) (lf 891802892078989348) (lf 16040943791) (lf 16040943791))) (node (node (lf 720660063086346376) (lf 1026932871938015243) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297269) (lf 8634031089679745056822) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769431) (lf 6272586616372495335436) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577847519) (lf 7305793463174249873470) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8412535036313332006936) (lf 11208532131) (lf 11208532131)) (node (lf 5704884293) (lf 8634112172065223917654) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 828743701202665492) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 7822338307344378200092) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 134703462678598) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016103) (lf 891797393312710682) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309060) (lf 1116978477548142599) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387139475112869924) (lf 9150422829054728552500) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916691) (lf 7305739390291907379208) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 891803991053746214) (lf 2007267) (lf 2007267))) (node (node (lf 119857237680274) (lf 1008923973335646294) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371814563866) (lf 9150611981338590085174) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1044946171204403274) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 8634031073187070640152) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 9150639026026098540640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264581) (lf 720658409657204758) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 8634085118581622439964) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920055308) (lf 5903624711100845686792) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411765419) (lf 6789149504627947126816) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963870385950048390) (lf 954862082686615563) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 8486466143189543338036) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 909801897425715208) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 909820588586516522) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682651) (lf 1035951068658057312) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107381) (lf 9150593969139103825978) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253801626) (lf 7453313345080875483148) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 9150611964845915668504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294601) (lf 1103466580496564236) (lf 4765294601) (lf 4765294601)) (node (lf 61029942616103) (lf 82469278056470) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 675614716802023432) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 87966836457504) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945329673) (lf 1026920779659116598) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 7527109351664846848054) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 7231790286609372577804) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121032793) (lf 7305766438277950718008) (lf 8121032793) (lf 8121032793))) (node (node (lf 8117414155484147122316) (lf 1117021358502264843) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 8486511192379956658252) (lf 1564859) (lf 1564859)) (node (lf 53332690034719) (lf 76971720179724) (lf 53332690034719) (lf 53332690034719)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 7822230218754297856024) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 8634112170965712289876) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 765693303735009300) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 3473755) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936279761125512) (lf 6863008536317934354460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 58829979623499) (lf 134701583630378) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 6789140494130157486106) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190661) (lf 1008889885857349643) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 6863008549512073887796) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 15973843176) (lf 828753594659766310) (lf 15973843176) (lf 15973843176))) (node (node (lf 828750302635262088) (lf 1117004866834595916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639129) (lf 8486466144289054965814) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 7453178237092054122508) (lf 66526426882073) (lf 66526426882073)) (node (lf 16510730462) (lf 891820483728162884) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 8412553050711841521688) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 8486511200076538052698) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181459523) (lf 882786896731209748) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695879) (lf 3408231) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 8265096193911231774748) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228418) (lf 5460866824533992112136) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1908965) (lf 882790195266093082) (lf 1908965) (lf 1908965))) (node (node (lf 47832446984211) (lf 819749699241558060) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112755220) (lf 8265060178308352278580) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569923) (lf 7305766411889671651336) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1044926379995103270) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 1117010364392734806) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 7822338323837052616762) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558297154224209946) (lf 7453250294686092181516) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 1044957166320730200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 8486466127796380549144) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 9150639029324633423974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 7305649325995941199894) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805715081) (lf 3473779) (lf 10805715081) (lf 10805715081)) (node (lf 103915460010125) (lf 9150620974244193681436) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 7305577260705321746440) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458493610) (lf 7453250305681208459296) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 31337759301653) (lf 1008905279020367883) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 8412697181293080428596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 999873890375893000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 8781559999676346351658) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 1117015860944044039) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548461) (lf 9150639005135377612858) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 855760900920426508) (lf 14832853205) (lf 14832853205)) (lf 3195157))) (node (node (node (lf 106507) (lf 3457357) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 7047159879) (lf 1103472078591655956) (lf 7047159879) (lf 7047159879)) (node (lf 108203214782563847118798918) (lf 855766398478565398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1220629) (lf 3342721) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 7305604282303086018568) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 7305676355290286866468) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48932092911641) (lf 1116992772206690358) (lf 48932092911641) (lf 48932092911641)) (node (lf 9076653869361651925142) (lf 8486340043499488362550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 666609716570521612) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 882806687940509752) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228128799) (lf 7822122132363240767512) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 9150611993433217990732) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 6789077440436839301140) (lf 123710025195735) (lf 123710025195735)) (lf 3440925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 8486313005409049673752) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 8412697199984778100822) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 8560054943508725055508) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 1103490772705525816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 7305658335394219212826) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670533) (lf 1116976279532273688) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 8264961099116549947444) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 7305676339897124077576) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7453313359374526644262) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1008922873824018516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515673) (lf 8634058111277509328950) (lf 1515673) (lf 1515673)) (node (lf 8120901717) (lf 7305631306099873546252) (lf 8120901717) (lf 8120901717)) (node (lf 135255903944894) (lf 107758045757508) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8265060162915189489688) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 8634112174264247173210) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 909808493958610964) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 3441003) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 9150539909450900865052) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 630578717843881992) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 909811792493494298) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 1008900883591462956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 7896161325630509187124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 882780299661443080) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 93464394334250) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 1026940568519524363) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 9150539925943575281722) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 8560054939110678544396) (lf 122610379350171) (lf 122610379350171)) (lf 3178765))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 8412697165899917639704) (lf 15369412773) (lf 15369412773)) (node (lf 963883583311200390) (lf 134699301601288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307766132933) (lf 747680007421476886) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 8412526040109193527340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 8781316786604770230280) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726117) (lf 828750298272432160) (lf 15906726117) (lf 15906726117))) (node (node (lf 48930482233367) (lf 1053941275965161483) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 8486511179185817124916) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 5682263784414951669772) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 101160975794224) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 1053967664244621323) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 8634031101774372962380) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 8560172032700990390284) (lf 15101305037) (lf 15101305037)) (lf 3211543))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 8633850931400998748188) (lf 11208532105) (lf 11208532105)) (node (lf 7047094341) (lf 1103489670777962516) (lf 7047094341) (lf 7047094341)) (node (lf 128108608643271) (lf 882787996242837526) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801187861) (lf 123154362793995) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 6789122469836043321352) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 8191120070829955956772) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520954929301) (lf 963872583899070522) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 8265060179407863906358) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 6051207673089068548108) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905574121656) (lf 8560181064089500958776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6375596059) (lf 8633778871607937433624) (lf 6375596059) (lf 6375596059)) (node (lf 12819341473) (lf 8265105231896812109908) (lf 12819341473) (lf 12819341473)) (node (lf 15101321431) (lf 675621313871790100) (lf 15101321431) (lf 15101321431)) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 7527091320773662916632) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8634085150467459645526) (lf 15235375299) (lf 15235375299)) (node (lf 15101313184) (lf 1044916484390125588) (lf 15101313184) (lf 15101313184))) (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1103490773510832196) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032807) (lf 7305676349792728727578) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822122132367603810436) (lf 963856091224653852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 9150404814656219037748) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 891787497708060680) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 1053958868151468043) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 8634085132875273601078) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 738667310608580620) (lf 6510288921) (lf 6510288921)) (node (lf 3195139) (lf 1044943972181082182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 8634103170363527299168) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 7305604289999667413014) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731785) (lf 3162479) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458404) (lf 8412697168098940895260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 630578719991365640) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630361895557480490) (lf 6272631663363885400096) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 819738705199775878) (lf 1116987274648551468) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 8634031088580233429044) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 891787498916200456) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007253) (lf 7453367404769078444074) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305586188) (lf 1117012562409111563) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855787295844155546) (lf 9150566947541339553850) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 76971719917580) (lf 122610245001371) (lf 122610245001371)) (lf 3326221))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 8634085116382599184408) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1103492968507588616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 7453250300183650320406) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 8633895976193365557292) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 6789077433839769534472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 882793493800976416) (lf 1941709) (lf 1941709))) (node (node (lf 18143619751945) (lf 918834388602028086) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 9150611980239078457396) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 6272559594774731063308) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 108857557303344) (lf 16577781975) (lf 16577781975))) (node (node (lf 6936696433977169445004) (lf 1117019160485757030) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732412989545260630046) (lf 9150548943038434689100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 909804095912099852) (lf 14832738461) (lf 14832738461)) (lf 3408153))) (node (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637733513) (lf 7822230220953321111580) (lf 15637733513) (lf 15637733513)) (node (lf 7046995977) (lf 134700241453078) (lf 7046995977) (lf 7046995977)) (node (lf 128108608413863) (lf 8191246163922941165590) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 86321931657363) (lf 810731504870522904) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369121227842879504) (lf 8486511174787770613804) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972615) (lf 8560009900915381501960) (lf 14966972615) (lf 14966972615)) (node (lf 1958095) (lf 828752497295687716) (lf 1958095) (lf 1958095))) (node (node (lf 101715094462601) (lf 1035930175722176523) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279119897) (lf 7896161326730020814902) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973401685) (lf 7231799293808627335180) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 1044936275599687736) (lf 1941725) (lf 1941725))) (node (node (lf 53328528777241) (lf 7822194189957278826520) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222612640) (lf 8265123246295321624660) (lf 104466222612640) (lf 104466222612640)) (node (lf 14967038159) (lf 720657309608706068) (lf 14967038159) (lf 14967038159)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 10625756950164750401552) (lf 9150359763266782461976) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7453223277486374420500) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 8486313007608072929308) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532535098593296452) (lf 134701180977188) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 135805726941351) (lf 6789122479731647971354) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136283283) (lf 963853892201398296) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 8634112148975479734316) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 738665111585325064) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 90165859713060) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302635278484) (lf 1035940071326973963) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515703) (lf 9150539923744552026166) (lf 1515703) (lf 1515703)) (node (lf 53332287348761) (lf 6789095450437302304780) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577847487) (lf 891817185193279550) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8633895965198249279512) (lf 11476967587) (lf 11476967587)) (node (lf 6778626117) (lf 9150621006130030886998) (lf 6778626117) (lf 6778626117)) (node (lf 6778806339) (lf 855765298966937620) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 8265060165114212745244) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416439491) (lf 16442392656) (lf 120410416439491) (lf 120410416439491)) (node (lf 1908967) (lf 7305739400187512029210) (lf 1908967) (lf 1908967))) (node (node (lf 1237015) (lf 1116978478555529244) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869908) (lf 7822338320538517733428) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698602707) (lf 828737103596027912) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 891803991590617126) (lf 2007251) (lf 2007251))) (node (node (lf 119859250954395) (lf 1026938369496236043) (lf 119859250954395) (lf 119859250954395)) (node (lf 1414162721943142426) (lf 8634112154473037873206) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 6789167508031340363788) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 122052099637328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 9150539907251877609496) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 8634112179761805312100) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139018789) (lf 6272631657866327261206) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8486529180390187106332) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 6789068426640514777096) (lf 121509793849541) (lf 121509793849541)) (node (lf 129207851638955) (lf 7305658338692754096160) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1253401) (lf 981883680853491723) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8634040095779488186420) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364932) (lf 74772696924168) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 909820589123387434) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1035951066443415563) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 8486529196882861523002) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 828739302619283468) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455))) (node (node (node (lf 9731907717) (lf 3342667) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 8634112137980363456536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352519) (lf 1103475376589717516) (lf 5973352519) (lf 5973352519)) (node (lf 57731273252903) (lf 1044917583901753366) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 8559964864919107715080) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1044923081460219936) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846101) (lf 1026920777309929483) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 7822257256844736544822) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 7305577262904345001996) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121032761) (lf 7305793459875714990136) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117414157133615890572) (lf 6346382606463792283672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 8634085144969901506636) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938767) (lf 1044912086343876620) (lf 52232909938767) (lf 52232909938767)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 7896017195049270280216) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 6789167512429386874900) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 127555698213000) (lf 7527091322972686172188) (lf 127555698213000) (lf 127555698213000)) (node (lf 58829174300739) (lf 134703730999344) (lf 58829174300739) (lf 58829174300739)) (node (lf 9076870068535266394278) (lf 7305649328194964455450) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108257235077) (lf 1026904286984699928) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 7527091336166825705524) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 747672310840082440) (lf 5839167571) (lf 5839167571)) (node (lf 1949932) (lf 7010591501604692099110) (lf 1949932) (lf 1949932))) (node (node (lf 1269787) (lf 1117004865827602443) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 8634040096878999814198) (lf 1515701) (lf 1515701)) (node (lf 6510288981) (lf 8781343810401557757964) (lf 6510288981) (lf 6510288981)) (node (lf 16510730430) (lf 891820484265033796) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 9150422813661565763608) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 9150593986731289870426) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 891794095449096212) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 8412670146501176623132) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173398221003) (lf 5534653800828964536328) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712016101) (lf 7453376403172240179226) (lf 16712016101) (lf 16712016101))) (node (node (lf 84022336846697872777953286) (lf 837764092583575563) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 8486421107193269551156) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 855758701897170952) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 828755793683021866) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 1117010363385823243) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 8265060181606887161914) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558295504352788506) (lf 765688907835981836) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 8634040080386325397528) (lf 11611185285) (lf 11611185285)) (node (lf 118211393151171) (lf 1103463281693196296) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727093284) (lf 8560027923010472411158) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 87970662154376) (lf 3506547) (lf 87970662154376) (lf 87970662154376)) (node (lf 130303739076749) (lf 9150638988642703196188) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 666607517010395144) (lf 130305886871693) (lf 130305886871693)) (node (lf 1062978719843958954) (lf 8560054950105794822176) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 48929945346069) (lf 1026919677798285323) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 8634058110177997701172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 1044909887320686600) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2040055) (lf 1044928579018358826) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1117015861950873696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548445) (lf 7896161338824648720460) (lf 1548445) (lf 1548445)) (node (lf 14832853197) (lf 7453367388276404027404) (lf 14832853197) (lf 14832853197)) (lf 3227925))) (node (node (node (lf 221195) (lf 3490125) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 7822194192156302082076) (lf 15503646887) (lf 15503646887)) (node (lf 5973270537) (lf 1103475377126588436) (lf 5973270537) (lf 5973270537)) (node (lf 108203214782563847118798886) (lf 8560145016600784257046) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 83571943604235) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 7453178234893030866952) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 7453250307880231714852) (lf 16040943847) (lf 16040943847))) (node (node (lf 48932092846089) (lf 1116992771199516683) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 8633913996089433210934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 8191020978444014092300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437736) (lf 891813886658396216) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375612447) (lf 8264843990133075312664) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 8634112166567665778764) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 7010438369321756573716) (lf 123710025195727) (lf 123710025195727)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 8633886957998994522136) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 9150566962934502342742) (lf 14161600707) (lf 14161600707)) (node (lf 15101313244) (lf 828743699055116308) (lf 15101313244) (lf 15101313244))) (node (node (lf 918828892453732493) (lf 3318163) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827831894059) (lf 8412535038512355262492) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 134702523088952) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908841) (lf 7453232287984164061210) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 1116976278524854283) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 7453250292487068925960) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 828753596270444582) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 1008922871206674443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2039993) (lf 9150566945342316298294) (lf 2039993) (lf 2039993)) (node (lf 5973385241) (lf 6272631652368769122316) (lf 5973385241) (lf 5973385241)) (node (lf 991329) (lf 1044942872669454404) (lf 991329) (lf 991329)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8412634115505134338072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 9150621008329054142554) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 909808494495481876) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 8265105201110486532124) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7231754255613330292744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 8781559990880253329434) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118207768879251) (lf 1008900880973791243) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 8560172030501967134728) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 1044928579018031146) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1279039888305635348) (lf 1035947767908483083) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 8265105217603160948794) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 828739301008605196) (lf 121510733373595) (lf 121510733373595)) (lf 3195149))) (node (node (node (lf 319495) (lf 3457347) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 9150566928849641881624) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1103486371437723656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474179749) (lf 765694403246637078) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 1062952877763674252) (lf 9150395803058917769260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 5903633718300100444168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726093) (lf 7305766425083811184672) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301641) (lf 1116991671687872519) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 8634085131775761973300) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 891817184522125360) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638221) (lf 1117018060974129252) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 7453376395475658784780) (lf 15101304989) (lf 15101304989)) (lf 3227927))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637733541) (lf 9150359765465805717532) (lf 15637733541) (lf 15637733541)) (node (lf 5436383241) (lf 1103490770289606676) (lf 5436383241) (lf 5436383241)) (node (lf 135805726957799) (lf 8560172038198548529174) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 83417800140907063963435012) (lf 702645113813434392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 1958119) (lf 8560054952304818077732) (lf 1958119) (lf 1958119))) (node (node (lf 84122774184073) (lf 981886979388424203) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 8486421108292781178934) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 6272568601973985820684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007277) (lf 909828285167910968) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 9150287705672744402968) (lf 4228112407) (lf 4228112407)) (node (lf 12819308705) (lf 8412679184486756958292) (lf 12819308705) (lf 12819308705)) (node (lf 15101321423) (lf 6789095454835348815892) (lf 15101321423) (lf 15101321423)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 7822239225953552613400) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 15101296800) (lf 7010591491709087449108) (lf 15101296800) (lf 15101296800))) (node (node (lf 385041) (lf 3375461) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 8264979100320919928860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 134703328395332) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032805) (lf 7453250302382673575962) (lf 8121032805) (lf 8121032805))) (node (node (lf 7822230220957885309074) (lf 1008892087498440732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6863008549520194945170) (lf 7527109350565335220276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150867) (lf 74772696662024) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 8781478932684030279718) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 1117009264881107028) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 8560027917512914272268) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 999907975236354118) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 8265096191712208519192) (lf 55528357404677) (lf 55528357404677)) (node (lf 954875284410613892) (lf 9150612004428334268512) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 8559982887014198624278) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 9150566931048665137180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 630578720528236552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13355938164155175485482) (lf 7305649331493499338784) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 963853893275631750) (lf 1116987273641295883) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 9150539922645040398388) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 8191246156226359771144) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007221) (lf 882798990822244394) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397525) (lf 1026943867054456839) (lf 88521223397525) (lf 88521223397525)) (node (lf 846779546229620890) (lf 8412724206189379584058) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 1044912086343614476) (lf 120410684874907) (lf 120410684874907)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 9150593950447406153752) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399685) (lf 134699301863432) (lf 5436399685) (lf 5436399685)) (node (lf 9003074085041038983332) (lf 765694405930991638) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 9150404810258172526636) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097415308) (lf 7010438362724686807048) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941677) (lf 891800692518862880) (lf 1941677) (lf 1941677))) (node (node (lf 31338296188949) (lf 954863185621057590) (lf 31338296188949) (lf 31338296188949)) (node (lf 100617327796375) (lf 8634112153373526245428) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 666609713886167052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1044946171204288560) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117288054694580748428) (lf 1117019159478976523) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1432179320012783646) (lf 8486484170782192386124) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 8265136760400524181660) (lf 909804096448970764) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490073))) (node (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 7896017197248293535772) (lf 12416491657) (lf 12416491657)) (node (lf 7047159889) (lf 1103475377529241626) (lf 7047159889) (lf 7047159889)) (node (lf 131407143526599) (lf 909809594007109654) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190675) (lf 819738704125280280) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842879504) (lf 8634085127377715462188) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714439) (lf 6272631650169745866760) (lf 16040714439) (lf 16040714439)) (node (lf 1958063) (lf 7305766427282834440228) (lf 1958063) (lf 1958063))) (node (node (lf 88520954912905) (lf 1053944574500093963) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405154423445291032) (lf 8265096208204882935862) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 66526426882133) (lf 7305586270103599759372) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941693) (lf 999900278654959672) (lf 1941693) (lf 1941693))) (node (node (lf 10625473221738958618640) (lf 7895981166252251250712) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12752224416) (lf 9150566961834990714964) (lf 12752224416) (lf 12752224416)) (node (lf 1008928926708973774) (lf 720657310145576980) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 6715425574329711493144) (lf 10805813401) (lf 10805813401)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 8560027921910960783380) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293082253) (lf 3391835) (lf 95118293082253) (lf 95118293082253)) (node (lf 127555698213028) (lf 8633886960198017777692) (lf 127555698213028) (lf 127555698213028)) (node (lf 12101532535098593280008) (lf 1103483074916057126) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 131407143297191) (lf 7305631313796454940698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339658901) (lf 1008889885857349639) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 6510223377) (lf 8560027915313891016712) (lf 6510223377) (lf 6510223377)) (node (lf 16040960233) (lf 6789167522324991524902) (lf 16040960233) (lf 16040960233))) (node (node (lf 828746454143238280) (lf 1053954470104891403) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8265105215404137693238) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 7231817308207136849932) (lf 8120901719) (lf 8120901719)) (node (lf 16577716415) (lf 891817185730150462) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 9150404799263056248856) (lf 12013838499) (lf 12013838499)) (node (lf 6778691653) (lf 9150639020528540401750) (lf 6778691653) (lf 6778691653)) (node (lf 7181492323) (lf 7453367392674450538516) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 8412634117704157593628) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314768067) (lf 134705073340504) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712016103) (lf 855768597501820954) (lf 16712016103) (lf 16712016103))) (node (node (lf 30238650343447) (lf 1116978477548142603) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 7896125296833490157620) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134467) (lf 828737104132898824) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8191246172719034187814) (lf 2007219) (lf 2007219))) (node (node (lf 981886983818403986) (lf 1035945568885194763) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559979) (lf 9150620988537844842550) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 7231889365801174908940) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 127550328864848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 8265105198911463276568) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 738672805482364950) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125925) (lf 8634103132980131954716) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 7010429355525432049672) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458690250) (lf 6789167519026456641568) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 18143619768341) (lf 1008905279020367879) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 9150548929844295155764) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 999873890375827464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 8191264189316566958122) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386186389) (lf 1053965467167572064) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 9150611983537613340730) (lf 12685107357) (lf 12685107357)) (node (lf 999919527894007962) (lf 828739303156154380) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223))) (node (node (node (lf 10268844169) (lf 3375437) (lf 10268844169) (lf 10268844169)) (node (lf 12282290339) (lf 9150620972045170425880) (lf 12282290339) (lf 12282290339)) (node (lf 7047094343) (lf 134699570364428) (lf 7047094343) (lf 7047094343)) (node (lf 61029808365607) (lf 828744800177422358) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8633995055385167888428) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 8781325793804024987656) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 6789149506826970382372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31338296188937) (lf 1035927978913873974) (lf 31338296188937) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 7453151215494289850380) (lf 135804653068487) (lf 135804653068487)) (node (lf 8120901689) (lf 7453367412465659838520) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214846491) (lf 6641530511643681980440) (lf 2214846491) (lf 2214846491)) (node (lf 1564855) (lf 9150593979034708475980) (lf 1564855) (lf 1564855)) (node (lf 12913153249393488019486) (lf 1044912086343942156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375389)))) (node (node (node (node (lf 548883) (lf 3375405) (lf 548883) (lf 548883)) (node (lf 15100813469) (lf 8264952076524132401176) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 9150639019429028773972) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 7453250299084138692628) (lf 6510223393) (lf 6510223393))) (node (node (lf 774704907479523460) (lf 3539291) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127555698196616) (lf 7822239228152575868956) (lf 127555698196616) (lf 127555698196616)) (node (lf 58829979639883) (lf 16442392624) (lf 58829979639883) (lf 58829979639883)) (node (lf 8781695141208057757862) (lf 7453223280784909303834) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117110136316053) (lf 1035911486239457304) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 8781397851398063046664) (lf 6107603027) (lf 6107603027)) (node (lf 1949928) (lf 7231952430489609371686) (lf 1949928) (lf 1949928))) (node (node (lf 32437673631771) (lf 963886877550231636) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 9150548930943806783542) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769429) (lf 6272613637970259607564) (lf 66526963769429) (lf 66526963769429)) (node (lf 16510599358) (lf 8560181070686570725444) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 7822338305145354944536) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 8486529214475047567450) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 891794095985967124) (lf 15772459235) (lf 15772459235))) (node (node (lf 113261375783046) (lf 3359083) (lf 113261375783046) (lf 113261375783046)) (node (lf 1053944579064422562) (lf 8486457122796149047324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173263995074) (lf 6051162634893771505672) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2040041) (lf 891797393983979546) (lf 2040041) (lf 2040041))) (node (node (lf 84023517438318590189256710) (lf 918828887084204043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 8633995059783214399540) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 7305793433487435923464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 891806189405732906) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1008926172358901850) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 9150503897146556252218) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 765688908372852748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3309887) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 9150548914451132366872) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 1103464381204840456) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 6789149499130388987926) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 666607517547266056) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071985919098699946) (lf 891800691847594016) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143619768329) (lf 1035926877187244043) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104703966975552176150) (lf 9150566944242804670516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1071931485487562760) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 891813885987192880) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 1117015860944044043) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 8265096220299510841420) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 882782498147827724) (lf 14832853149) (lf 14832853149)) (lf 3277077))) (node (node (node (lf 352267) (lf 3539277) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 134700106907668) (lf 7047012361) (lf 7047012361)) (node (lf 108203214755541699262988326) (lf 7305793441184017317910) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 100064618266635) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 8265105209906579554348) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 693629114774667272) (lf 6375989319) (lf 6375989319)) (node (lf 1958123) (lf 765702101975515172) (lf 1958123) (lf 1958123))) (node (node (lf 84628054252200188107210772) (lf 954865384644313146) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 9150422830154240180278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 8559955859918876213260) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437688) (lf 891813887195267128) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2080595991) (lf 8412417942723020161048) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 9150621000632472748108) (lf 12819292335) (lf 12819292335)) (node (lf 15101321435) (lf 7305586274501646270484) (lf 15101321435) (lf 15101321435)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 9150395792063801491480) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 8412724221582542372950) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095008) (lf 909808493555744788) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 918828892453707908) (lf 3440993) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58827831861283) (lf 8486322014807327686684) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 134702523154488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 6789167515727921758234) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 819740903148535836) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 8486322028001467220020) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 765686709349597192) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 828753596807315494) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 8412724203990356328502) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 7231862344203410636812) (lf 66526426865689) (lf 66526426865689)) (node (lf 25770786912) (lf 1044942872669519940) (lf 25770786912) (lf 25770786912)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 8633995044390051610648) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9150639022727563657306) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 81369766690836) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 8634040082585348653084) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7305541231908302716936) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098538) (lf 84668301574170) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 118209782161559) (lf 1053936879865249836) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 8412670159695316156468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 7453376393276635529224) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 7305739408983605051434) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635340) (lf 1053962166686400523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221098) (lf 8486466146488078221370) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 891789696731316236) (lf 122610245066955) (lf 122610245066955)) (lf 3244301))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 8412724187497681911832) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 1103489669972656136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229124) (lf 6789167513528898502678) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877763625100) (lf 7527091331768779194412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 6124994647185017716744) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726061) (lf 7305793446681575456800) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945346057) (lf 1116991672695062580) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 9150593965840568942644) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 6051198665889813790732) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023639) (lf 107758045659184) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682637) (lf 1117018059967332363) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148527) (lf 8486466156383682871372) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 891789697402585100) (lf 14832804045) (lf 14832804045)) (lf 3277079))) (node (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508041) (lf 6715425576528734748700) (lf 12416508041) (lf 12416508041)) (node (lf 7047159877) (lf 134700107169812) (lf 7047159877) (lf 7047159877)) (node (lf 131407277777095) (lf 891795194960723990) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980732527781374738436) (lf 774702707851493400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 720650712538939400) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 90165859450916) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462613) (lf 1026922976333217803) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136309) (lf 8633995060882726027318) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 675616913140924428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007261) (lf 909828285704781880) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 6641602569237720039448) (lf 6375596055) (lf 6375596055)) (node (lf 12685090977) (lf 8486466160781729382484) (lf 12685090977) (lf 12685090977)) (node (lf 14967070935) (lf 6789122476433113088020) (lf 14967070935) (lf 14967070935)) (lf 3326241)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 7896026202248525037592) (lf 2885984291) (lf 2885984291)) (node (lf 6778560579) (lf 8486529212276024311894) (lf 6778560579) (lf 6778560579)) (node (lf 1859683) (lf 7231952420594004721684) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3391845) (lf 253963) (lf 253963)) (node (lf 102816082665643) (lf 8412553052910864777244) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 134703328460868) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 765696604417376282) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230218758660702340) (lf 1026906483658555403) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 1044909887320358920) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7305793449980110340134) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073868947) (lf 1117009263874179083) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 8486529194683838267446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901657) (lf 6789149493632830849036) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 1044943972181147718) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 8412670144302153367576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 8634112177562782056544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 6789122477532624715798) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 8412724189696705167388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 8781280757807751200776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 7453223284083444187168) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7896026202252887867526) (lf 819754097288069172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 8265105214304626065460) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 8560181037701221892104) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023543) (lf 891806190077001770) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 1026943869403299936) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 8486511182484352008250) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 7231952416195958210572) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535))) (node (node (node (lf 1630343) (lf 3490121) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 8486529178191163850776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270597) (lf 134699301928968) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 8560054944608236683286) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8264979109117012951084) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 891800693055733792) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233365) (lf 963870384875814966) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 6789068428839538032652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 5906235440) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414157133615939732) (lf 1117021358502264839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 9150566957436944203852) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 8560199054298754662412) (lf 1826911) (lf 1826911)) (lf 3195163))) (node (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 8043591149838238384156) (lf 15637880997) (lf 15637880997)) (node (lf 5973352457) (lf 1103492969715548186) (lf 5973352457) (lf 5973352457)) (node (lf 131407143526567) (lf 82469278318614) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108257235091) (lf 837753102634795032) (lf 117108257235091) (lf 117108257235091)) (node (lf 167129056133136) (lf 9150593961442522431532) (lf 167129056133136) (lf 167129056133136)) (node (lf 16040845519) (lf 738665108900970504) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 7453340379872779288612) (lf 16040943847) (lf 16040943847))) (node (node (lf 101715631349909) (lf 1116994971229945914) (lf 101715631349909) (lf 101715631349909)) (node (lf 1405189058262908952) (lf 8412670160794827784246) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 48934106603545) (lf 675616915825278988) (lf 48934106603545) (lf 48934106603545)) (node (lf 1810621) (lf 1044936275599753272) (lf 1810621) (lf 1810621))) (node (node (lf 87046200935750735069642768) (lf 8264916047727113371672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12752191648) (lf 8412724220483030745172) (lf 12752191648) (lf 12752191648)) (node (lf 1843297) (lf 6272631656766815633428) (lf 1843297) (lf 1843297)) (lf 3227943))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 123705863938201) (lf 7527082313574408159256) (lf 123705863938201) (lf 123705863938201)) (node (lf 97322144410151951708749891) (lf 9150611997831264501844) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510288977) (lf 6789149498030877360148) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479126669) (lf 3440987) (lf 112710479126669) (lf 112710479126669)) (node (lf 127554490237064) (lf 9150395794262824747036) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663051) (lf 134701315194918) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 6272631660065350516762) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108525703317) (lf 1008889888475185176) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 9150638997438796218412) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632502292496) (lf 6789149491433807593480) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973843176) (lf 7305676356389798494246) (lf 15973843176) (lf 15973843176))) (node (node (lf 828750302635278472) (lf 1117004865827602439) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 8412679167994082541622) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 7305604284502109274124) (lf 5973401625) (lf 5973401625)) (node (lf 16040845503) (lf 104459510874174) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 8264979098121896673304) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 8412724223781565628506) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 882786896194338836) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 9150503880653881835548) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 981897982156300482) (lf 134706147213400) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712016101) (lf 7305793443383040573466) (lf 16712016101) (lf 16712016101))) (node (node (lf 47832447000599) (lf 810742494416699403) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 8043699249423435006004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 91265371340838) (lf 2023651) (lf 2023651))) (node (node (lf 119859250946194) (lf 1053959967663112203) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559963) (lf 9150639002936354357302) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275482) (lf 7305676342096147333132) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 130849266401360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8412679151501408124952) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925767) (lf 9150639028225121796196) (lf 6912925767) (lf 6912925767)) (node (lf 1603338648727339044) (lf 6789140491931134230550) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10805715085) (lf 3424627) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 9150611967044938924060) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7231790284410349322248) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458690218) (lf 7305676353091263610912) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 13745439023113) (lf 1008905281637974068) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 8265123228703135580212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 1044909887320621064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 8560199070791429079082) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230805) (lf 1053965465221333003) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548469) (lf 9150620990736868098106) (lf 1548469) (lf 1548469)) (node (lf 15101305051) (lf 7305766414088694906892) (lf 15101305051) (lf 15101305051)) (lf 3178773))) (node (node (node (lf 684626317392527492) (lf 3440973) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282355879) (lf 9150638986443679940632) (lf 12282355879) (lf 12282355879)) (node (lf 5436399625) (lf 1103466581033435156) (lf 5436399625) (lf 5436399625)) (node (lf 61029808136231) (lf 828744800714293270) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7748434236364146507923) (lf 3277185) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 6272586614173472079880) (lf 5302214727) (lf 5302214727)) (node (lf 1648378493358686254) (lf 6789167521225479897124) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 48930482233353) (lf 1053942377423388726) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 8412553067204515938358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 666609716033650700) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 882806687403638840) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214846487) (lf 6715317487938654404632) (lf 2214846487) (lf 2214846487)) (node (lf 1564847) (lf 8486529206778466173004) (lf 1564847) (lf 1564847)) (node (lf 12913148743045081579550) (lf 5903633724897170210836) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391773)))) (node (node (node (node (lf 548899) (lf 3440941) (lf 548899) (lf 548899)) (node (lf 10805780625) (lf 8412526029114077249560) (lf 10805780625) (lf 10805780625)) (node (lf 15235326147) (lf 8265123247394833252438) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 765693306419363860) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918820095555379332) (lf 3162463) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1400875) (lf 7896026204447548293148) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1103489673193881656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 6789149501329412243482) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 1116976278524854279) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 765686706665242632) (lf 5704933443) (lf 5704933443)) (node (lf 1933544) (lf 7305739406784581795878) (lf 1933544) (lf 1933544))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 8265123229802647207990) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 6789122472035066576908) (lf 53332287332377) (lf 53332287332377)) (node (lf 15973728446) (lf 909834882774548548) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 7896125281440327368728) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 9150612001129799385178) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 8560181044298291658772) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8634031075386093895708) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 6272523563778688778248) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 891797394520850458) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279848181766) (lf 954857684640038923) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 9150503893848021368884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 882780299124572168) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 909820588183650346) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 1008926169741606923) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8265096210403906191418) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 8191120057635816423436) (lf 122610379350219) (lf 122610379350219)) (lf 3293449))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 8265123213309972791320) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 1103469878763061256) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474425509) (lf 7305658333195195957270) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 1062952877763674276) (lf 8264952087519248678956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 8559955857719852957704) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941739) (lf 1044923081459892256) (lf 1941739) (lf 1941739))) (node (node (lf 31338296188951) (lf 1053941277911760948) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104730989123407757334) (lf 8412724202890844700724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 5534689831825006821388) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 101160438923312) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914654638229) (lf 1035953265466703883) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 8486457149184428113996) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 882782498684698636) (lf 15101305045) (lf 15101305045)) (lf 3162391))) (node (node (node (lf 614411) (lf 3342673) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 8412490002516081475612) (lf 12416508069) (lf 12416508069)) (node (lf 5973352517) (lf 1103483073708097556) (lf 5973352517) (lf 5973352517)) (node (lf 131407277777123) (lf 882787995705966614) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46732801155093) (lf 117656804573195) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 8486466138791496826924) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 693629115311538184) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 765702102512386084) (lf 16040943823) (lf 16040943823))) (node (node (lf 84628054252200188107210760) (lf 954865381221548043) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 8781316788803793485836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8191246182614638837816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228112411) (lf 8486204919017992585240) (lf 4228112411) (lf 4228112411)) (node (lf 12819341497) (lf 9150639015030982262860) (lf 12819341497) (lf 12819341497)) (node (lf 123710025162959) (lf 675621313334919188) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 1008894837687255184) (lf 6863008534118911098904) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 8486511197877514797142) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095008) (lf 81369766428692) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 139275) (lf 3490145) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 8633895967397272535068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 1103492972131467326) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274597) (lf 7231889373497756303386) (lf 7047274597) (lf 7047274597))) (node (node (lf 6641530511650192507012) (lf 954848891969896476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 8633895980591412068404) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8560054936911655288840) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 8191183122324250886182) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 1035944469373550603) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 8486511180285328752694) (lf 16711622809) (lf 16711622809)) (node (lf 8120967257) (lf 7453223273088327909388) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 108857557385286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3227961) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404707) (lf 9150503878454858579992) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182341) (lf 8486529217773582450784) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1044916484390453268) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957261) (lf 3539307) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 9150548916650155622428) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 1044919782925336602) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 118209782145171) (lf 1053936877918584843) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 8486457135990288580660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522516036) (lf 891787498379329544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007269) (lf 828755795830571050) (lf 2007269) (lf 2007269))) (node (node (lf 1279038238836817932) (lf 1117012563415990362) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221082) (lf 9150548933142830039098) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 76971183046668) (lf 122610245066907) (lf 122610245066907)) (lf 3293453))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8486511163792654336024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442438) (lf 1103490769484300296) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9003074085041039229092) (lf 7305676347593705472022) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 6272568599774962565128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941733) (lf 882793493264105504) (lf 1941733) (lf 1941733))) (node (node (lf 48932092846103) (lf 1116991671687872523) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642841255) (lf 8486529193584326639668) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023607) (lf 108857020432432) (lf 2023607) (lf 2023607))) (node (node (lf 121506572181645) (lf 1053968763756265483) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148511) (lf 8634040108973627719756) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832803997) (lf 891789697939456012) (lf 14832803997) (lf 14832803997)) (lf 3293463))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637880999) (lf 7527082315773431414812) (lf 15637880999) (lf 15637880999)) (node (lf 5973254153) (lf 134700107235348) (lf 5973254153) (lf 5973254153)) (node (lf 135805324288199) (lf 891795195497594902) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 83418980840614172431630340) (lf 774702701744422923) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369121227842879504) (lf 8412724198492798189612) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 720650713075810312) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 1044925280483147812) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929289) (lf 1035930177937129530) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279136281) (lf 9150503894947532996662) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 6789077436038792790028) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 101160975990840) (lf 2007229) (lf 2007229))) (node (node (lf 1318945) (lf 6715389545532692463640) (lf 1318945) (lf 1318945)) (node (lf 12752224440) (lf 9150548947436481200212) (lf 12752224440) (lf 12752224440)) (node (lf 14967070927) (lf 7305631310497920057364) (lf 14967070927) (lf 14967070927)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8264961083723387158552) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 9150611998930776129622) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 828743700665794580) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 9150422815860589019164) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 134703462613062) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257893) (lf 765696604954247194) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230220957683957892) (lf 1035913683047514123) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 8412553066105004310580) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 7231952413996934955016) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 882796792335859750) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 981902375571374166) (lf 102265051635858) (lf 102265051635858)) (node (lf 1414164371814629402) (lf 8634103147273783115830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 7231871351402665394188) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1071965570348023878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 8486457120597125791768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 9150621011627589025888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7305631311597431685142) (lf 1876069) (lf 1876069))) (node (node (lf 3288604689) (lf 3342703) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 8486511165991677591580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 5534689829625983565832) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 8560027928508030550048) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 963870386017198214) (lf 918833285130780683) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 8412679166894570913844) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 891806190613872682) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914654638235) (lf 1026943867054456843) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548475) (lf 8634085135074296856634) (lf 1548475) (lf 1548475)) (node (lf 999920078253867162) (lf 7305739392490930634764) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303))) (node (node (node (lf 1677795333) (lf 3162443) (lf 1677795333) (lf 1677795333)) (node (lf 10847144907794593103878) (lf 8634103130781108699160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047012421) (lf 1103463281961631756) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616135) (lf 891795194289455126) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 675614716265152520) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 8560181050895361425440) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759285257) (lf 1008906381149601846) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 9150639001836842729524) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 7010429357724455305228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 122052099637296) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 1117021359509012586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 8412724216084984234060) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 8781559983183671934988) (lf 53332690034775) (lf 53332690034775)) (lf 3244315))) (node (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 15637717129) (lf 8264952078723155656732) (lf 15637717129) (lf 15637717129)) (node (lf 7047094281) (lf 1103490771094913056) (lf 7047094281) (lf 7047094281)) (node (lf 127008828350631) (lf 1044917583902015510) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516339626131) (lf 918817895927611416) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 7305649318299359805448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 891802891542118436) (lf 16040943823) (lf 16040943823))) (node (node (lf 6789122479188201341064) (lf 1116994970222805003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 8486457137089800208438) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 6125012663782550487052) (lf 6510288983) (lf 6510288983)) (node (lf 134156258083004) (lf 1071957873766629432) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10625756950164884652056) (lf 8412490000317058220056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12617973920) (lf 8486511196778003169364) (lf 12617973920) (lf 12617973920)) (node (lf 53332690018385) (lf 738671705970737172) (lf 53332690018385) (lf 53332690018385)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p32371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd43b7445580ba115222bc05d08ad114602e84508d431d343504fe18e763f827eec4111fb93ebe02d8faea1eb0b64426c06d109907ee0fd8060a0ef01640b89076a1e7035409cc059027143c6369877ea1df0af4876c8271023230440850a78176429a875c6cf0e1d43a63bf86dd0716095a164c0c7011e023416486e121cf0f2416742c9818e023c04682170dc20b247db41db80b205dc09c41d983b61df40ec50e5903a0bf2871c3cd0dc20b3a870c77b0e1d42463a7876a900f424440350df80a6086c15b8ff504b9437637084d0a1530abc17c47e180d61f8222cc05d08b1213685482988fc306543f0829a90171bb43c747e190161f82400c8931099002e05d815300151f8e3f18800a16b1df41fb4863909e218a831d0b50535027e831809e84bf014c12f47c18f82027a3cdc01100f21e6c3da47b18f6201f23e6c8bb0f99215e3ee88569fe7013c7f950db918a22a2845d08b013d419e170906690c32384430508d813e423409650d783de01ac86b50d98686002a86bc0d3068642ba868d0d1095d4356015807c901342c44044ff385fa3fcc83347ab8f56233c869c81b05f9434600f80ac8f8b1f1404f479b919e1e6a867c04f029a04b23ddc7bb013d418e83182fca0d741ac12f48c591c6231438e50cd84460b5284bc04f212d432e858881aa12f00bc0305075829a02e416d800b809e425c449880104ba002c0029074a12f013c3d787d7212d422e8458260909722ec4255079813e41e410047df8fa61f7a3dec011013e1ef43cc47e391261f8a828d05121711ec63d8809e83f742cc0fd50c9a1621ed2863c5110bbe169a14bc06d052d20fe471883e901722ec40550c58426186a3d0c7a110dd430e5578a13167203b45424aafa18603ac0778aaea187290407889f0910b238c44248d591ae23523e1c7c3013d21ce4718872a1830c0c19150bf86060e7a85ec38307ed42ee10683faa1730c0c1905089818e422284ec0c5213942de02c8355027142ae18190aaa16b027c3de8806900b237c40247fd919e1ff2859c7f12163233c3d550a780a6429a857c051013e423409850ad902e0bf2855c321208e0e7a41ec8e5107942a6403909105f13f9e01d8fe6a14f00b403047b391c21eca852c64720df1c74837889aa1472384403508ba1161ff2850c20d07fd426e029909aa13f027c03d87b18f76237c3d8509d807202323d0c09f0f421f123dfc7bf013d2166467885890b72004449885aa137087c12f5099880a155c224509780c2000c095509580f2424e17b87b32123238440c508fa11a027a40fc81f013d1f4e46787d2a11b1f4c845c8cf0f7d207e3e08fe502550bee17d879f8f3e207a844c1cd20bd1f3e46f87cea10f014401780b9029a42160309061813e41843d3507191761f823fcd0710ff1420e0f6812aa103237c3fc47dd91c21f7283fc2230559215646f8854a0fb027c3ee87bd91c21ef283dc7ef03f941e683087eea0ef035409c47d58faa22ec3ff507582560184839c7cf20e3237c3d347c991c21f22837c8e5118541b63cf8800915f238c457506b9002027c3cf87c2a0d30bb41545067843e0972832c2f7013e418e40b906191be1eea82fc041011941761288ff8a0b71bcc3c55047a08e20f282cc22b045a1cca80bc3cb0bb2405a82bc065030d415609a836aa0a7063c0d9505191a6208e4718822a09b1cec826504f8e8a111c2ad504d86120cc23b6c7510e6a0e1c3b6504b844a009a416c8e51059412639c851b0bae041c2a2504791ca2082822c50d0a71410e2bf84471f3d4106093834a918f231c38e503f8fd221d646b88749107220c47287e4a07b1d2c3c5503b81ca1f6e07187328f471e8c3ed503987263f2a3d2c7a51106169281bc5a7073e40d64458899108940ce438903191ca220a350c7350d4140be39a86ad0ed540b62d3902b8e3a221c46b88c6a053156c438887d91ca21f2350c6a10ed5409e1db83b9062e0a9a812d01d0e65408e19190218fd2209646b8824a03f14442d3501d8042008c31e501b8bb2021c10581dea03308c417782a6a02f082404381dea02b1d242c181270ab93f163908fc4a0270f2c3bf501185da0a92807c2eb054d40362ea86dd08621342805c5792013142c29b5007802a008c21d5005876e0eec801c22320030bb415342c184460b041524fff87c20eda2b0c5670ac2039a7fec5d1042d15ce20885729ff713cc20884ae9ff31cec1c583c7065d3fde7fb8d4308ca34e27fbcfe91a8e11a469b4ff585f23fce3fc88df102d3fc61e183ba9fdf1d542b8484985ba0bec1ed881711be21227f6c3c90efd3fae05282169fd311ec2318d3c9fbf17ec7ef85709fcf015c064817b00cd3f9645d87d49fc7114c338c6710cee1cca7f0c3c106160cba7efc7550bf5089e0548026844b089411387329fbb017427984509fb713d42574fd989fa02b27ebc5d109ad3f5626f85069fa703240bb8216911f237c4474fd182e23f3e06a81189f9b174426d47718e6a1dc27e5c7350e961db22b9c4f3094d15b62b987290ad93f2637087231f8f17641e8877e9f8b0f2c7e1c5d90efd3f0617782a89f7f08a41524fbd89121ada7ddc8d3113b238c44e4fb98e461b847dbc5d10efd3ed624485aa9f6703940d04fb18a3e14840134faf84520bac1364fad8bbe3eae28885a4890715fc28184470905) (ReplayFast.packedGroup 6 0x464e1e38251066d464645686b8a31f146c2a2518d878e1dfa8c5c3c706614626453880ca30f10c432c5185a08e43028c1c75d026a0da27f8c2a11fe1460631686c4a2ff172c25085bca2fb17348b8517b914e21928b8c19b0b7d270e3188026932f01ac03791690a1a221c43a85388ecf18c43b346b78a3a16f225ec6b7097a222445691710e151ade25e8889115a1ada2d6c3c30efd12f625e89c30b5a265c3095175841602b24d9c1130669269640888428b5b01ac03785dd0bda17c44d989a50a2216b24edc0f1036d275e0fb81b4939f205415e499780d601bc2e385cf136645a44cb498385421b1a4bcc2a1076912f68bd84bd13ae2536376870a897b1e4c4ed873522f601ac03689cf116e211c25e877f077e0f1c4bc894d123f0c0c1d144bd939e22d4445806b00de45d44cb9169136617342e5891f097a260a4e7c79313b645ec35b9177139e1a9c3845175a2ea01ac037806d0b9217542eb89b31306247c25e86b70d721e243c587170e3217741e983e1206e25e225ec06b00de01a445b88b50fda21ac0da860d097945ee037806922e21b6445a898310d6140c25e517984460a9a8bbc06f00da45ba8bac74b0f26276a8b9c785076d1ade037806d0d6d45c6037806d0dae1b3c4e789d722df188435c46b78dc61adc37689d6a2db07dc30d516b8db63fb28b4c50d0b55459e03784eb0f75459606380aca2c7172c2e150dba1b619aa8b0c045011d3f3625584af08163f326dbc0bd016202ec6db515f8c661b128aec5d303c5377e6ef86671ba5456e01c808ea2b317cc2f680ad003606828abc5230b79455606e819e89b31b8426c51538b6e3eca404c7550f15189e0ba81388a1f07a40fd412b83e60d0c09540f790120b8410f804f00da00b485380cf0f4e1ea43cb9081100a1f24833909b05361d1c19f83410686189c855839f01ee210428788aaa2a3148c2e385e90b79453e06b81bb033d44562048567222945360cf81a301ca16f2426c2b11099452e33d86810e65452631e8732a28f1dec38351458bae1dfa20ac41508261cca831c06d05c60e6c83151438ba213420e9c1d30efd45062f88612a27f146c2a1513d9156221c2d2513b8be644e637c8788a26f05d487947f98436425c3fc825ca26b0c241974eb39d66199c755513389f21162898c7550be21e32897c6d30d9544b637f8788a0f71f3c83d512b8c5a1952894c6cf0dda1b22893c0590159449630f8648a24702c40158060a243167c0ca511f8dde02b288ec0d50281446e206843ea233095c88bc6a90515101e20388529fb30bd47ec50b3a16607f288ac4f908a1435e86b9066a2270c0c1ce51118baa1512887c6fb01594436012843c9feb0b6c3308ff504bd442e09687cf0f8d44263dd907a8f9b017405640118f9a0042883c5d50efd44161128256a20713ec880c40908a5202605d82d90562202287fc79d1041437e3aa8788a1af1ffc41c837aa1ab0bd4168c4fb01590b36168877b0599433e0e9808ca1331b643bf509584fe1c3a848c2f50159422e329843e9103220446150878f9e420a83ac1e5035600b40fd5073881210fa404c21d005e0a64404806085f70bec3d7484d85b2087442641d583a607543bf440d881e1034399506b80860b2c26780909ffb018483990829fef1d542f887889fe720b44104fe985b63f8e05a8033056e23a23b3c62f004d0db605a82db21bd0b2602081cd05910d961b2872b06d90df63b3837c91d301a484a47b180d21ec2473c05320d52396029908a91c701747f148e185b63fca46fc1e7210d235e16e82fc919f0b9486b48cd89d24262465c6931fed23262ec8ffc918f079c86748c183ce41d245fc06921a922e623e8fe880c3013c030419380d6064a12ec05304b901f6034807c853301b414c419580d6065203cc06900f1112602a844884c7014c131426180a60982098c051026104b6028812c825f0144097412b80a204aa247c06f091d12460378490892701bc249407b80d201ea14dc06d05351256037849491671cd484848ab91ae231a44fc8d7115521fe46b887e9063235c418489991ae227a3f3c8e30fcd20de46788368f97233c3e547bb91be1eea3cbc8df0f2d217e46f88b890a3237c42f484790a2211a415c8511055205642888148fdb21443f648979132225a445c8991115220644c888090f3226443c486b913221aa42ec89910b91fae44c87ea880f230420348ad918222ca434c8c110d1228646088a08f3b23943ce48a791ca22b2427c8e5114d1e564278794917b213c45f486f909e21ba449c893117920ee449883a917722ec46448919176224241cc8bb10711fce45d87f28f3323843cc47f791c21fda3cac8e90f29232647387948e3b233438e48c391961c72429c8c90e391e76461871c880f214c20340118f3a00423ccc79900211e5e3cb801083f702e402781faa1fb0e6c0f782e307b143ee02781e50176056401681ab03f543e617686ed21ef0f84156506780a6419a841c0d300a2420a32bc7370cad0cce39d8332866b1cec19a426d80b609b23b5c7350ed5151639c854488a70174229413f80b204fa0a0c0590281019e02b8066827b016409e413b80b204ea32ac7370ca9196e39b865a8cb31cdc32c454b8e72152a2a3c7390a8d150e39c85428a931ce42a443318e760cc219bc73b066d0cbe39d832e8edf)) (q (ReplayFast.packedGroup 6 0x423c96781c519de01ac0f68fa70dda1bcc3c382ad1a563454467839b088e25da7d3c05b00ae342c0268d4d1f4e0b9c8b3508f865a016c02b8d0b00b2338400d80130796045c0a1817d19ee423c69592fd8f0e1c2a847c3d30686423c82d844712c91d4602d80571a16016467087570f021d4c3c28fa70ea234aa97dc75525bd423e026834305ca23b484752f98472192a97bc01f00261b64328843ca5eb1b6436784a8a5e71dbc69052dd878a4b72978c61f0c893d8e1e483fe8edf119c2398f628ea30d0c4b243878ea20e1c3b752ef8dbe1dfa976c0ef0a794bae02e80571a92119c7cd52e980ba01642338e77029a3b721c0c75107024b32973c05d00b6015c231847d1a114b962c5857913414b8e87f8320a347468c8e44fa780ba015c6a686671a713e1e02e80591cfa3e5c1a186671f0e1e1c7d352e1a5c2161c2cc89a0a5c3241c2bf8902a5bf017402c851b0ae13dbe669815719e137d60a78cbe9bcf051466c426384c605940a681591bd1098e1318df502a6379a131c14702be38f2098c2630faa04c2792c0a10796085a73cc05d00b601647b78e79067e3c9296ec5cd0336077296dc05d00b61bcc34752d98efe175c2ec843aa5af0f841df83faa5ab17343bf52d381de4304414887924594b4691090c0a59f016c02c83e906220dba966c05b00b20c241b552cb8d5610fa827c7451102413a964c05b00b20f941b252c781de471a962c2db11cd08ce396873104654b0e15682a706224b061e183b6a57f17340f152bd85ce097a95dc5d70a854ae601c80c500cd4ade00c801f004a3ec42a352b589f6114a959c40b094d4ac63ab878aa55f16dc0d34fc3878a3f0a956c5a103294aae02881f50f854aa606381bd01194a9e20c8732a54b05c409d52a383860482950c59f03520e640c781a319d94a7e21b80470cb107160e28120a53b085430b529b87a2077c8ae929981ae069a7decfbd252f22b44445295914e2082949c3bf239d1906410882b0f3a2374320876895574a4c94a89ed01de2aaa94ac0eb01e228f2949ca0f150203b459a4ddb9bb637843b484b311a622743224e7b8b12049c6be8e7d096a39ea948c305031e40b2947c5a7207b220c0da476b8e9640f4382876aa51b0efc3bf528b8de64a263a98788a50f146c942c75d0e654a0e2a2854b0a3e10f2192c4250a7a21dc43d88a11056192438c8324a503109493fc6210c8949f63898715244949ee3ab83e50f1949e629185bd235e15d293bc4230d36191285dc77b217549d6212919c8a671c5c2998648a4e71dec3bc927183be07740208090a4df1a5c30f8645097649b643588a2a34f195c32a804b234d49ae3ae856aa35b18848d686b2a4d3188444d88a70d65499e1e886e101160b4a932c0450129498e7828f110d623c6a930c6210c8e468e8d188a4a4bf0924166525d8836151a92dc0ed245949661e9905b8ea6416a92bc3d30f15495644c8840a4a70f1c1975251880a1ef2744cd83056a3a22927c21307fd4936461924b90f214da924c6d70efd491e3758708a48b37d46f981ad1ab9490e32392419142209a91fc30101d60c8a91ec301064548ee07481e0a473173c8c751678dce224c3e150ada2ce42b291bc3d307f548d63108646a467188414886b4a46312242d2522f8b1e4112820c749208148b6285857d0a7148ae31082912453122435c52278a1a163c07792258a72488e1919221905621ea90fc5dd0f1919be3378732a43b0a441d186b5243722b4421520f8426483a6e4ce23035e372290cc213242d463639d918ca42f17c430a52158a46170a7f9c743060a0dd41918ff30695484e1e59211840a0fe2907c5f10c3148363be83fea417148c2fa85c4a4131d543c65207808a0242902c1350a36150c901c56f0ae213e48805201845e08c439951ff8e6608c41dd51fd89d610143338448a3f7034c3ef51f9895212bc2e591b6a3ef01bc27487ba9a8b18043048d44a3eb17fc2f251f38762067a8f8c5d1098a1dfa7b4cf6908e63dda8f7c4fb08ad47b601e8066a3cf01648f351eb8f0e184a69fc52322e13436310864899a312d42598d60997b187c3128b9e8f37014403786b1197a34fc6868cd1016a00c41598405043e033c3cd51e99ad205546a746cd8d9a1b4c25351e780ba15b28f2c4fb0f110d3e0638d66868f0d1c38a834e909b1ac44264e7188fa11cc73851e38d0a09b2849c0b70066424a8f0c6d70ca9423617680ac8fbf01448464193819e06bc0f681930fbe04b28efc2b3052f087c14b51dd8096009a8edc3c90dc2476604482d2900f0b6417b8807052d0a6616c821d05620a62849c4b5056e424c03e51d781ba05028eac4f908ad46be27991aea11f079c847812ea3a70ec480851d187f207443bf51cf87ba0c441da51cd8426472e2e7861aa393187c32351c78a1615dc29c51c5909e226a852c61f2149470e2e98614a3830e4c3b851bf820a0cc28dec10d071a0cc28ddc5cf0efd46e62e78542a36f148c2df412181ae067a08dc121002a046a8dac72d0ca946ce28e8542a3631b3c3bf51af8822114a8d6c64523572264458517b8dae1c3a221d17b097d10e621c8019088546a602284c7234f102c21d51a58602468e4158320a343172428e8544a33f12848a8519d90e6227432287170a6d466e28e8548a3330e3419b51978eba15d28cac51b0a8d) (ReplayFast.packedGroup 6 0x118c6a352ffa5fe3e2c2408f8ca5ff11dc23c8f9ca5ef1184236846b1f29326664f84731931073e23581ce9dff17748f3805900ae33dc6a18ce10c06155c4d04d458bba479c02e805900ae33cc69c8d4519ba15444d0432d80ba015c4658d4a839f119c2368fa4817b332405e92ff1dfe119c230846b039e4bdc7c841cfa5fe3bfc2358467199202f41968f77039e186a986c21f11cd4c26920864a865b11ac230846719460cb47c84eff999202f497f805d00b2007c0098e2b261211dc23e8f891ed639d464f92f704fa055430d8eff02fa073c3bf86511eae10f437084cf11ea0adc6ea530980ba3db47cb8ca108e64c247c5509b85c2426a985cfcb122148163ae9204a2bf1bf48af53079eae11f47ac52ff817a332402e805725d64c1c69c8d3708de34b402b805d25ee315c97f5307a5d6015c9838c5d1a86116c6989309a5ee4bfa983d2eb00ae118c22e8d2f25ee015c62d92ff8c36073c196d1fb0efd073e0be801b00260cb40e78116a5ef007c009854125eb174421d52eb80ba015c6908d2508c6348a8b3cce921170f0c0cf48198fee206278ec2b720c93b5e36d877e9dab1ff412f4977814e015c00e82af054a25dc65682b1195d25de15982b719f51ec600f80130e721cdc21f475185661ec2306c01f002610fc36e843a8ab33b542338ed6817b02f430690391396017402d89770ab211b423592f525d627048b38f1d13421d043b488d3113a422c3a993068ab325dc30690391396015c2ac916713821a6497f8d4a8ab325dc05e860d2072272c02c80570d264bfc6a48ce125ee4bac4e08f1d134215643a887690d26017402d88d3113a422c983c6f30d214bae22392eaa5ef015c9824977817a183481c89cb00ae26442c8897725ee4c16698845b1a854bde3069039139626442c8805712ee017400f8013087e232c3548d4a92ef183481c89cb1322164405e846708da4bd47d2801f002625da97ac46125cf119c7c840bd8c1a40e44e5805d00ae02f497389910b2234e47c58479084a3e7435489bca5cf017402b92e725fe34e2973c0bd00ba4bfc7c2cf8b08e63e5a05ec60d2072272c4788cc900ba016402b92e725ee4bd421892cf137a1a6c97f8f9d1a723db47cd8e7704fa02f47808f5905b64c0c76e92e903ce237c86c84e51f0a1e1c7cf5303814201740be8217035207347f48dd6a5eb40e44e5805d00ae007c0098991087e164497a52f78c1a40e497b52ff8c1a40e44e5858525d54bde4e5805d1f2e16442c2899125d74bec4d052e780ba015c00f8013087a4bdc97392eb1a6d4bde00f8013087a017402b92f59a724bae3548e2aa5cf017402b86a911714b3e02e805b1e464b9c7904f019e0211f477f4e2b9c5611f423f8f9c9c573e5c2408f9899934b3c02e8057199238ac23e8e2ca59f4b3c23592df88ce38d296dc7690f3a2342967c057199a118c665508b883618743268645137918362fe860c8d1f117c697460d8d1e18327f1c05b00ae0a0a306c1c52072015c3068d428d1f1e4c3474de180b63c9c16d80591cfa02840a1814d1dc2085c0d481cd1fc63782347d08b08d6118434781c52072007c00986a313b2111c4d48f910d524bd2845d0390c1a07148454f1d8eb24b7a347c1c500ba1a3c78e84811f2d422e02e8f969f030e3c08f4f1da072183402e8f9c8d1f11ac23681c51f491a3634787270d1939b62ea918e919f1b847f6460d8b2e162c2bf899b25f626a2282c4611ecd140600f80132115071602e8057038a1404690847d1ed9140696785010a0a07143068e6d119d3a1678e8e85035e364278ec1b10356361a736c14308e611fc23e80a900ba016c02c8057003e004c9758f9d1f1639dc7918e2d030217ec06791a1087e194c9828f00919f1834967847d038a40e402e80591cee38b40a392fe8c1b4b3c239847f08fa0714050805d0c1a05f410b8f2503a232847ce8f8b25ee1dfa306d2cf08fa071402e860d1db91406967847308fa071428085050a9a4b6c0a1930725d2028402e805b00b2007c00982171e4a06ec0e883f324924c0c39c877f0db210f47368f1d1f02233c75352498e6e4922983d2db259e11f40e2805d00b24c1c0a38e76a60f0714967847d00ba38b26fbc05d00b238fc0a38df6a607017400f801326154b6e967847308fa0714282805d003e004c96d930326124c1c985c43f1f154c26054805d00b2146c97591a11fbd4c1e983847308fa01747c5530788fe11f402e8f9d0ca6017402d805900ae39dc7918e2d03023c040679305a12e1e9c3e7812b07e63e12981d03925fd4c0625086c4a5b74b3c239847f08fa0714280850520724b6c97fc79312214b6e2a6805d003e004c0be8f9d1f163b7496d92f5a5f610fa96dc05900ba39dc0f3805b1e46007431f86531e0200bc84b821b0f4e1ea43e787f7118e04bc11f800701a60d0c15788df1d5e3e1417091d31e7d4b3e0e285032072017402b92cf0b2e162c2cc86090afe26244d4899b122233cc2ea817d231d4b3e0e2805700ba34e2962c21b25890716233846508c6015c0e28d4aa3f7007c00986d90dae10f28b3c75325b5071622d846708c6015c0e28d30a11f02a400f92f49f4f07b48fd41c5803e004c0e289778d5210fa0e2d2f708ce118c28085050152029c02d805900ae007439c92eb19c2342c69292fb0bf646842e4877f0ea2))) (q (q (ReplayFast.packedGroup 6 0x74239847f0ab23b7c280843b087e3aec258863f043601ec11f8d91055e0ac4266808d1d8e0a948e983c503b901e6001803500ba016c02c80b902b201e40e281e71c9e39d472f80f7214e1eb43f98202838b00d40018159017200b402e805b00b207147908e751eae033c85387a711de1f3c2fe88c705923e5a0e2c0350006056405c802d01ee237a0dfc52f01e903de2fe81be80f300d400181590172028402e8059002606a40d881ab00f239d46ea8ead03ce0234157801b033e0e6402c805d1cea016c7908f57072a429c86c87a71f0620148f982971e7901e600181b1035200d40ac80b900ba028402d8059002611cc0e480791c9e35ec04682af1cbe0e5417d90a680f34b3c0f38003019e06a400d803508e607240d581b102b202e4016805d009a07146da8395214e230486c87a70f520d141a08dc70f9e47cc4638da700da03dc03c87bb0a26122c3148406874f172c26b41c5838a00d41d380a10026023c04686e1003606842e5805d098e32643bf43a78142004c047808d0dc2006c0d085cb262613421cac05d00360b6c17282e11ea647cc79641c9835606a40ac80b900ba028402d8059009a004c7428e911c723a9c04781e7098e3aac03784df1d42429c16d9060838b1df430d8395038a00d4001815900ba072483a8eac839300d40018159074d071601a800302b201740e481c51baa0e9e0df8391120d0e5601a800302b203a402e805900ae3dac0bf81bf120d071600181b1039207140f3803502b202e4016805d00b6006c1ca81bf1e420f2c0cf83ab074e3cf47c182e121b10e560f380b911dd0716001805d00b239d46bd81bf03890726050801b00260724845808c838b029c02e8059003a06c448d83c507a20a944988e570566397a01ac05d00ae000c6908751006a34e20dfc603038901e6036821f0f3100d602b805d0142007c00980350a5e162c29a85911a5a10ec03c879b037e174410b839513951e6e02b805d00b233740a580e9003606043cd8903120e33a42b685e9034106fe306805700ba315c1fa877e80f300d4297801f0026017402b85351a5a10ec258860d0b16016466e814b019e06a42ec8079196a00c43e381bf19d207b409687d10f6601ec05a8d188f8f015c02e8cb501d233cc0f180b31a8906fe02b805d18ae06fc3bf4079803e004c21d805b00ba015c684805919ba46a40458d351a6e01bc26f8d1905b6030c3ef81e703da33cc9548ce8806b015c02e805919ba052c074801b199201e465a803519d206840e581bd030224048c78902806b015c02e805919ba052c0748cc900f232d462b80a1002600d4047808d0dc21f1c3e588f1133e063c2d6897091e31b84736898f031e16b44b647cb80ba015c2668d3708de34b23e3c9191cda245a3cdc05700ba016466e814b01d233cc0c081ab11e500d602b805d00b233740a580cf03da04b43e887c900f232d407481a901ea00dc01a8d2d19fe1e6c0c089011206175c8c7479b814241ac02b805d18ae075203cc05700ba016466e80cf00f233a40f6910b0f3501e6018805700ba016466e80cf00b6342400d81a1034e06a407a87c70f961f3c3da812b025a34a404c83b100f223c46884cc980ba01648d0898d0ada17a481c89359322165c4cd47518006015c02e805919ba34846648d371a7222e42a8846f1a7634b46f0861b07ea1d423cdc031035e03d23a8cde100b6017402b8d0900b2337462b80e9014e0284009801d0efe18343288d190a8a4a0c16d8fb90da647c42678751054e34d465a81f303da34446948ce905661e1c8ac893503521e6a6f0c01f0026173c97a475180ae017469b8c5701d2029c0268013003a1dfc30686511a32151494180c31f7212c436991f1099e0a9c69a8cb51a22137c01887509a8b015c02e805919ba079c067805b1a1235140fe87f10fa604ac1f78d289a8b017402b81b1196a028402e80570036004c0d481ab22ce0232681c65519eb1cb42a44cc980ae017469c82c98afe161481c89ca858f422416382c891e30acc68c468f88ca1a3a477c14d11bf42cc03047a1856e01f22a7c33911c905f63d08506817b086c12e400391be02f42ee91e700ba007c00d801325d63324477817d000635142a78f971dba11cc97486031f16241c2a0843b0bb23e022a7c05d00b24b9423b847d1f1239d42a085511319000e2ee88ef02fa479c02b800325ca11ac231854f08ba26342a08d2e800717748f3805b00b23bfc2338f271cfa3b840a680031eb905f605081d102fa085a477c01b002618642e985cf02fa046246fc0bd0bba479c02d805900ae4bac66488df11e213b41968cf51a36350c6708d0b01860b6c2ab88ef04fa4aac681906d043609741a18d2b0c260fcc77f4cf591e217748f3805708c6153c30992e1134205f467a48f180ba015c2ee91e700b234dc69c8cdd0bfe154430989a091bf4bac2ee91e700ba01646f088df08fa39d40aa855112060e5c0be89a90c32165c4d048df80ba38ac96785dd00b23e5c7ac8e7709c60b6c13e8f010c264c0c76e860311e2237a6f0d2eb0bba479c02d8059039e11ac2338f271cfa3d7413e80031e06184c6f0400389da01340fa855711de02ec16d87bb0fbe1e9c0018060a6271ec43bf4cf58c0233d2975c05d25d64c46988846b08ce3dda988cf6d261f11f47b5432d80ba015c0e788cb065a) (ReplayFast.packedGroup 6 0x12fc20d8427133225b447585430a361474480497780d601b448f4971803201048cd84ac92db1de4309492f81460294153891b804a12a20fdc7f9123624bc36d806f00da01a46d481fb018a3d04689847d1e8507ee036806f00d236a40358e9b117212c4000809d012602440d481bd038600e47648e0d1a2605640fd492f92361fe436d8397125e028c15382a9002e25460128935844602943bd806b00de01a449a804d1b120ec41fd80c9050e1a8c38284bd08a6377a49ac0a5117212c43bd806b00de031404a892d1d260a1c3518705097a114c759492d876224b2497c7f90db60e5c48d86d700de01a4497804d12a2088c49a82571bba00f40258cb708f2372a4a8c04d126a0a1c02b870d127f13f449bc2ef015924d6034806f0d461c1425e8ddf00ba475427c8565211a1e2a497c8b909621dec0498091002e0aac15382ed05de24b41db872b0f1524b60de83fa92371fe445c86db09621dec035806d09ea12a425580250032102c20c84110b72246c74b8e9908b63a7248dc06b00d20e5c15582a701460bb41778091076e362c6c38d7f0e56246633386910979245e36d89369207109c497490180de269c7d689b491e31cac1da48ef80d201b44ba892b11db08e415e48eb91721de4037806900da271c36a86d1126626fc11c82bd101a204c818886b097e106c21389930a8601ac03785090a3a16ac4d748df841a470a465c19b0a0122e636b88b8918f1aac8e048b991721b644c048b98db222e2460d1770472273c45b48b98db601a4036892d0d9e08e44c282bd231245da40fc31106cd2016077922c8d4b1a943b847f98d9e254436b894b22ee22d4435806f00d21b6449f84bf0db6249c03688b7102a1fe432182bc8ff31b5c4a586cf12a245dc45888990c421b6449f8645116a222c3bc806b00de106c21389410a86142428e85ab12851fde1f292b08fab0f4c95847cb87820ed23e4c0d5002a008c21f8e6d08791f1e06390ce8f6718b436886568d9b1b3436347a98e620daa287c159005a143a0c4c13f223a06223cdc5f5236d1e66023811e8ea3109c68646519b923a9231bc9e90b2227ca314c5cf0a89058e0b18cbe8c4f119c97f41cf839e232a306c1cf1a8e22e46a541cf839e38aa2accc0b084e2fb22a9c0e5255d14d63ea812e8a5f086c172825c8a2703148ad45018a3a16fa247c733081a122e31b8026880f100c259848e87eb19d495a43978452403a1cac2e5067623921a8c15f00c10d163698639093e1b121a0c5d3065b0f4476b42fb81aa0d4431342c9844209b2160c2a1059d0a5e022808c847f33340a98df083a715f42c185891805072601f8066838b07144c88581131907162c6857b134100d633392bc8007016401a8003038a11ac2338e7c838b016402b8ce108c6337a0dfc5d903c5064e2ea8548825717c494540f78a1a14da07ac5b9034101f61d282c0809b01a40378da08007000c06792eb006a016c026846b08ce051c1968f271eba02ec85382db0f4e1f3c840827d1e061fe410d825f00f23e1c7d1404d806a000c0748057009a118c22e85531a5e03dc03e89a10b2e03d203ec01f002601f497d843a81eb4bac07a92e081ef00d4026845d08c6015c697832d0006052c2a992eb01d203dc0958193072e240a0c9c01f002648e4965412b9bc2015c62d80e900ba016448889a90302081c2b692390bd2248c4cd860d136e1dfc95080f112fa0f044aa40f7806a013422e846300ae34bc6f080030296154c074805d00b2164466480f70be215b207bc0e90142016402b801b0026240c4c6899f0302081c2a2891903424a846768971032632e4046808f07863ee207ac397135101f67369039126a162c2c889ca809b01f40268057000603a402c818119ee00d46a1845b01ee34c44838de10c35013697580350006033c03e80571a86138402d80571a1601341f98d1b1a560b6c061834303e6207c475838511d901f602b8035260a015c001814519ee050c62e80a1003e004c03e82171e4a47ec96c407d806a000c07492eb00ae051467b832d18ba016c6858059003e006c009801d1bc20fcc1fa820d1a3634ac3bf83430c1a19448d08545087a068439487311f72133c7ff836f21d225dc494407983ea155c0964035806a0174988803500ba4c1c14b87b100f2000c01a802d00ba028400f801301760b240a380cf00fa071496782db214e1ea43d787c90fee1e7c13e8f01043604ac26684cf01ea10fc31f823f055e074c04640f58142004c29780f503520722095c0a1003e004c047843b035206fa03ec05d1c560b240a380bb005a017496790a70f4e1ea43e787b30fee09f4780807d1baa11f46eb407d8436007c009807d056e12c411f863f087901f602e801d00f601f40d787a1055e0acc0958e8b23a63ba2164c05d00b239dc23e8e748257017402c8e491df6033c0954297806a01747c2847d08ee3e220e2c05d1c5501e602e80791d9a000c02e805900f238fc067805b1d8603a401a8df70036429c16d87a7100a1f3c0958ed3038a06a414b8d911d0a47cc0cf8ec70732477a14bc003006a01e402e81c5035203a46fb805b1d86429c3d7879f05b602ec0508013039342a404641c580ba016471f80cf01d237dc02d8ec3214e1e9c3e7812b1da61ea43fb87c90f6600b407a852f1db6016c02e8ec30176029c050801f0026)) (q (ReplayFast.packedGroup 6 0x3a7635486549d3310ec32c4e978086023a749d241064d3a3645188a5105621e474683269d2309341674e8d8e3614ea745c8790a793a1e3a8926d097d3a1659d8e758f262cca72fc9a70951393e315869d0cad392628189509c7f0f844c7878d0b6638ae39586049bef0fa43ab878c9bbf109c8044d8d882213cc25449a1934237dc6c68e2b0786377c3854e2b87860ed439285ad09920b4a6fbc9a10b9616b41e1872507c20ed26efc4f705ea377a478c8f10f1937862bd8c189bbf47640564ddd87920fea441c88322d1376681f91c69baf1d543994d7f814602946bf4dd5a1820c8c1808b669ba70f2416a4443804e045c2214dcb8b2e167452a4dc98342029401184ae9b8f0e0c1b24d819162226493f4cdd81ae045a4d0c9a119ba36026dad035074536be2e886129b43008c00c811c9b2300840d34d8d803e3632299c525004d0c7e29e8537063e14ca6c6c0a9095d362e82391129b1314ec6c3c8791145360638584f705de35fa348c7530d2135fe1568025095d3516469882310e60c8c38d85389a7f093416a4d3b804e0c6469ac5270e6518363a59138839f073c3064d298a1a45a481985369a33149c09b91969a27187c61e4d099ed23492441c88313b533fe38f877e99e746444444cdd853e0f0c14e89a7095e007c66e82d50e1643e438783c304fa0fda66ec9a7011202b24d3c4f70e1526864d389a0831306240c349a7934e172c67949a7893a33fc04583d1033243344d38cdc9a03247c82390b899ff172c0cd8cf39f9216fa676c8ab11621ae2674c2230cb13326212900a934326842e58cc90b7d337615680a7004d332639185cb1fd926be18088aa934312644d78c99134212643c782ef055a00740564cbf8d3230da65cc0ef01e227aa65bc2ef0e1132d611482eb0559326605182ad0042067a4f4c74b0f19273e3548656936b1e4c52149af8b960f0c1d8898e934f092c16a49a185da47cc00d80ac933f07dc91b49998e6e1dfa4c9c58d0aee2d124c7c77f0e3e1e324c6c58d0b1e28524c2c5d3253525c60f7906291d302d44744951884649ba49ac0c305f9238627191f480170b6c00547a1817623821a8c02d06a10b0636a82c0806700cc3d0468f88da1a3a499d2f725fd24b60f892ac92331ce494349178db21c3a481c0bf11ad233602a88cc91df173447748cb8b92232a203c4df080d24061e791be91d70f1c8de48bf85e6478a3fcc5cd1a7d1f2e1c591928deb02c445f4605877e3ffa0fdc30b0f950276368918080fb0bb403e40978d7e406203fc2eb1f7d0136497809d01210006367800100d601a403780971b1201b46d481fb0db60e5c026807f01560aa41d8878f00de01a438286f509f6377425e86631ba501fe0fd8001012e01fc3fc860500d201b40378da90db60e5c05182a70552005c49a407f8db601ac034806f1b1201b46d48025054e474c03f48658e521e32302c06900de376443286051ba522e615382ef0e19181602e86050e1a21b6351845290cb01a4036806f1b521b6c1cb8445009a01bc0348467196e015c3028ddf097a1a8c346460580d201bc03689371b51128e25584a90a3a110e2058548812f1b5c3fc81fb0db6000445c84b10ef201a403680970886128c27b84f31b56369c4328d930c0a119c657486580d201b46d5806b1b0236bc2338caf0a1e368c18f8d590376363430b8603126608e44df44a3800201b403487790ff222e425881fb0db6025c22184a9081610446d284a31b4d16ee4bb8974894701a4036845b1b55110e0358069072e110c05584f709e60a9c1548025046212b40cd85bf1afe362c6c387291231110e25584a9004a105c8b882aa812f025c3fc800100d201b445c84b11b56110c00c84a909ee13cc6d38467195e00f401d8d931ab20c7c2878da288870004034806d1b561fe436b806b1b0222e42588779088613dc2798da708ce32bc3028d930a1e368c18f8d5901ae068408f85bb094610f42a1460584fe1c32287c2810e19110e034806d1b5612a420584111b4a116c6d3409d802e006415380ab0951025e3fc81fb0db6025c45c84b1054e0aa401284ad095213dc3bc87890f1e1ca41d885be812f0bb403fc2ef0f1d00063fc81fb10ca00043bc80c70c2e031405188eb0db622e4258806f00d201b436b809700fe02747a28f411d92180c49988c1137d02760518397054e2544154409780de01b49328095002e0a9c79c8d1308e63d02000c8eb0db622e43bd87790dae12c404880410072024c0d4809700020274035806f00da110c7a28e9b1a2638340de8ec902b201843d687f30c0a07f2221c4b10122005c15382ab05da0bbc2588093012200e402180410a1e481c38684430a921cc449683b68a1f06a4035806f1d1a34047018efd037a143c75e444380de01a403686a3097a189443684430d7123be0cd85c090cb1fe40fd88b909621de447780a5095612a401280190816105c2df86db125e02540e185490ff222e425880950dae095c43248ef917212c43bc86db240e024c04880170032010c4b884ad095202ac153886591721de4035806d0dae21944368e871de23bb40de86171d72180c4df8427132521b64368421132921b611c890290cb01ac037806900da12fc74b886510da066c41e881512ee23ba475c8b90ef201bc034806d122e1b5c4e88239057a2034409903110d6) (q (ReplayFast.packedGroup 6 0x162c823487f8a22177c43f90c6860f109c81a4097878a231c04b830b23be4af49248307038e4b2a7c7c4211f223e3c25a8dcea44b0c042869224a66703bc7c253318e8a4cbe285924ca65b0f840fd932b054d0c1e36b8306a65702ac1779329901217ec3c75327a37e3eb2480c38d12014c9627a84aaa64714943995321890e106c268531fa062169a522c5790b26291212ac57f0b3228e2087c10f04aa0cd298ec88710ea03da981c04503c1405628885df20293bf60778efc812f4c0c04b521186e20f4c90853038b9a0f149244ce989ea12a2183c3bb076e0bb467440f38dc61e22008c307002203ca957c3771419492e077922e9c5738ac92552a786020f14190837107c248428c1c3852305025e8ef92bd012e4bdc74292af0f264a9c59752af96522d1c5a984210a1a122495752a7969a2d7c286931c9eaf1774614c75523e92ffe1b892128383169495385aa812f025c8ef83c517fe30a43c98f57172630d45ee858b08420c041f0924920b630cc3a38625249a142c0e08c129eaf1e4c95e83c50a1a3d5c98f932126064c42990c50d0f264c7418083e10842416c29b8c4910e221ec3a3879d10561874990832106e20dcc9098a66a6431b5c11a89cea63f14345d3930726393d5e3c98bef16ee0f842c5830120b62fb43a386250f3a21c429c80ef20ea28da614cbff23be025c95e8c2917362f9497d8c2b18820c042108f5701ee4c441f090749eaf2f942448871206216942ee928b1eae30fa694c2051f0130a66948b8f0b220c043a1837507c2416c61486990ed2234c411832301de293c83ac391242534a695e850d20ea4c84180874306ea1644694530387c24c7a694d323091210841e280f71a5221dc43d8879031621a441588db260612fc19183210ed201c407482350d2607843bc8656a6470f84210905b01ee30f443c869911b61da2990c50d25ea2e642448421255f14dc6948871031640c494385dd0b4941d65f18b710b220f84180874306ea416c5f086990c4a4b6a5ffd1df012e4af41e2924917fe1e4c5c18bfb181a2f4c1f0830120b6302c3a386251eb614445fb81c18eaa492c0e083fa9eb712244558887255d2ffe8ef8097257a0f145e68c0316f62fe460083010e860dd424483e120ea416c5ff86990c4a3d6c46987690b3a28ec98fc20507f53d6e5748823115e0c8435c82b10d523d6a98dc50d0912162c210850326354abe9578fb4a63b10842818489263714dc25d886910ed4c662ee91f4a62f14342d3522383ba07840638090a39f14347da4ce999d20a9c00b80250875025e1e287372446473c3ab83e9062237dc95886f9012e17ec2b18732a62b00fc14353138d52094c32d47f98bea1fe2988c59325d54c1e2c58b9aa60b0c043a18348a6071cbc3189000a5f730ac2868c02a5ef4bdc5aa858b16754bde2cb859116654bd62c88b7aa5d7296c972c58b14854b66972858b0b2e4b62974d29b07694b96974859125c94ba65f8858518054b962bc8c1aa5c324bc26852d98afe2fda967c4ab09ea13dc77852cb84a20cd295ec3c50bae4922957c5a5254f062c9534b0f8e861d0458752ada5360eda953c5dd250d065e1e28ea5032e4a9a954c59d0b0a2912953c3c50276488a950c0a50bf54a6e18b8319004d4a1e71591f4a5070f841fc526f87a61e32932c0170121492e1f09027077248ee177878aa46f1d043a18b84a4470c441f4875723020dba903c5fb09fa1e2a8fdc3b5012e1cca8fac3e10f1947ce4b4891106e6000a74ec6d71d3947c61ba8379143d478e10483faa3bf1cdc36e8fc29e070f74949875d07063c0a8ecc071247521fe443887f2029470e20584ac8ab7156c8dfc87f110d46f609c8574a35307e40d9519d8db616b28cbc0772045464e2e491b2a32310c42a15181872e0ed2800c3bb20020eda8b8c37506f228828b3c7390db21754946515b8b9e184a885c47b08ea11a47c450e98e5e0ed286cc5851829433e18083730641422e4128899064e422c3245023860203ac1b99023036d3eee7dd8768a167172428e85432342102c854c0490879429e31882450cad422e20d80e90a91123e3ad848ea103172428e804b008e152220cc6d7083133a667482a6a0eb1b5c20c84aca0d71b6c385506386220ef2830c50b208f109481ad2812496228a819c50b18253ffe3be861293431b64385492fa06624bc4d083bf07c21e3c47884f70df63ffc25749a18db22682819c92f095613dc1f0878e8d131a8c344501981de14e2674c63119d1403e025843ea017109c8ce4fff804a0a9a7e4c021054d3efe063808c9c7f1cdc946492f9c7e0f8436c908f0db61dec3c788f109ee1bec49780ac9f0f164c1924f85a44614f27c1c0f11d1a3432745ce8b11453e061c883fe9eaf18947ab4f6986023d5e3a3879c962b1cfc58a49c38cb6195c21a89c29e8b0c041904f3d8d521c3a79cc52324d53ace1e2819b1d653c9631086471e431a4c3874f03872e207a780c4250a793bfe03881b89dfb488c4024efb831606ca778c74b0f113bb625f926d0c913b7e1b887709c7f0efc71f4edb8dc61c2a76bc04301293b4e10986149d9b0c041ba83209d8f105c9534e87884e3a1a761c57b0b1a305275ec6a90e0d3aee34986e30e113ae603b84be9d6716fc756c7230efd3a9e1df8ea586220f741db4ea18e5216fa20cc4190816) (ReplayFast.packedGroup 6 0x1d5461b8c2709120ed460a8625051e144440f47f9812e40e40fd87f90f26311a498d17116260ddc50745818b0224c23fcc7930ff124c62cd8a46920316045f947f983f640e404b83c50022274c39c935f16b20f84715819b1f8610a482d8c2f17d21d543ab8c450912307c5d08625060f0c049a441fb83f61cac3fc8307138a10a61e283e108510c1e60780110bae1fe40fd83110e560bfc39883c523020c1c1f091f5119620242fc9049120247c42a4841b19e608e4498935899e74d4c1904307a3021fe40fd830b0e560f144a38306981f07ec1e290390ff2272c3958c0e8ff31e4c3fc903913be07ec39583c5181f4604183c3e123ea0c1c465498f8f262d7a4c4c2391d263432480c3c507c238ac0dd83fa8ff31e4c31081fb0e5640e41e2801112021fe41f08e2b23ea20240c585dd0bf21b8c4c78989135f1acc4d6d2970b51262639591f50bf20f8440483c50912459c4c49358931f26dc9ac47f98ff224060fd91810e56232e1f0920723e9207e6798fb483f700440fd85d7078a0f8430283b526560a9c00e881f07f606ec2a2481f8e5210a6214878a89171d64399863509151576215854881e7177407941fb83360f141db87390a3a232c3c291fe832f090c127802682531b6426d4011812e0f1400881290aba30e45fe81fb169e38ac0c5819b184e207c0cb8b94903f14341f083c50e860c0482d8c370c4a22ac7ad888717be169c2ec86d90bba263a0fdc09718720f1439d830b1c560f84480818b033607ec52a8c27265a16542868223066a03a429c88712062473c7e18bde8abb1e4c09441979e06065a214c6f926b104a60089039012e0f1461d8c07188e04a45ac8e2b07c2062c0cd8c2f0a1a10a4443887524962984909905b070a31145d086250e8e26ba214d0c7262e3d5c60f4129812e40e461d83c5061638ac1f089010316066c0fd8a61185e4cb42c7850d04463f8419a837f01d22e8491791bf10e2307c818875526324c5a008c3c500221d543fc84290252157471583e123ea20240c585dd0bf2207c78189ad15f62b3c5798ad70c4214343a18c0e935b26b44e29358935b18849ac905b128e26b44af89c1047214343a183010d2a41bc8e44c0f860240b22aec01108521d541e289910ab904a600887f908521d5481c83c518822bf461592fb07c238ac8fa8129031617745aa8f030b4e08e45cd888706022094190837107ed190636c8bf888531e4c0088641103e40e41f0842915a61fe457a8755078a38ac8fa818b0bba4c5c44388752496280c5ffc39107ed10a6320801107c210a42869039103e1d541e28e2b23ea3c0c404818b0bba17e42d38887104a2ffc11c83f706e20c84180896926b12ffe4aa9358885340e43fc89b70eaa0f142144bf98de61c1a40fc7f9103d2e3e3888646970b17e43c44805849e0cd2320c7930c81190e6c093468c8300443aa9039078a266c2aec3e1085347d4183c78b0bf24d62094c30b0e7638ac1f091f503161e2c0fd85dd0dc647ec1478509268e4a5c2d34011878a38ac0cd8197002204a4214923726be0c1c60c8aed167a2e14607862104720c041ba850d25c50c1e9af8197002210a491b8129078a38ac0cd83e10af6142c2ae83071732190482d8d12860f0f841e28e2b03360044094842926be1574285857b032e48dc0c586210c822b5c5c7823920b62e5c34a91c9206a0c1c44d841b16e240c42ec86d90b4e1774970464186020dd43ce924d0c82234419086430ed11576285857b16a6416c5a88695206a0c1c20d8b290bb21b64970933b09a110a609483c51c56066c008819707c240e46208afd18364bec5cd86210e924d7c5aa82390602230c3ce8879104220141908bff14b504a61e28e2b033600440cb90391802300c5748bf117f22dec31092370a224d7c599823906020dd49714011832e0f14715819b03160f8481c81a90f2604a49af80110852304c6128af1171a14343108239266e0c0482d8a4d1846484c3a3837125c510a61e28e2b0336062c1f08429160e30d45d38239218e4cdc4438a67104a4a9a214c50b0aee188421485df218e4c74443842711324d2c5bb8adb0db208e479244298a162bd45c982390e920c0482d879d249a30cc44d842723922f7420fc693122d04a63c98bf7181a2fec5c186210a22431c99e888724264d2c1c68e8480232d145a6895712a62d7c58c89930a16177c86386210e9246fc98e855d110e107c214812910ea22ac00891c6a6bf0f14715819b103f0f8418581fb265a088c7fc419787c20f143ab8197070a207a7e1c6d91f8546fe3a48127237d4cf65fb8bfb1486074c99e535da44214ea98fd31f104143fe87f8326a6b71d2418088c2a6b31bec8f180aca6af12249a4535586020dcc77e5353a48234322aec55d0b4d4d263a4851126911e963d2889aa3030f140cd8e2a9f0f03bc7c3481f8622460440f53518f3a226c91a534f884a49329a6c30106e603bc191534b86021d24455485d90ba228a9a4d02b1f594d1e31086b4a1db08e415e90ed065147fe8ff9000a68b0af49a1c81511494d0611c9260a67f208c3ec533d824e1d2428891bf8bbe431c2aed1bf0ab94cee27a85faa6734a5c35942d180ba0b426c3c53b1b0e49fa99bc30106e6489a98ed31d262d4cd611c92cb8d2e472295ec48909751216451885d0909477e206843c918f))))) (q (q (q (ReplayFast.packedGroup 6 0xfda4afc74b0e3e1ca42ee85df136e17242de85bf211e006c946877f0796067a4a3c793120d15d63aa805d00b2148c2ba4907920e257c1c192c8920f241c00145758bea15d2483d3af138240e44e5805b00b2015c1b8837506ee251c4838283051608d41288693137a187c32388a310f20614074810d1322164478053af80b6015c00183710d460a2a9d6c37125914eae02d80590e5e1c9c1b5539786061e729bfc205023d4bee9a38235259b0a3c16752a58db61c2291dc08f05a925e61e18978a3fb1d6c96649838daa260a0e2c54d038a266c2bb89ca9a7f0f2469f42c78ee60b1a49ac2df1269002e19f800a971705145c546f78d461bda80dc3c7203547462e8861aa30f173491d410f879e043a7d3c6dd230d0b061e182c0806702d40194f038b9a4bea1e0c3c126fd3b6606a92a49723173c8a044d587964742269c4d50ef2134a297c33b0a5d235e16e87c30f3e235a42dc66723fa216c1304b8b83ce3b623ffc7ff0f5a0184002825e970301ac7d34b6b8b8e4e5a511c049200e04624b3ca2312ce186c30c877d0b8e173c2e985dd0be22e445c08a97171614442be80ed0a7221c481885a7031e3c0c5b546358c6a11429d4c74b0f120bd44f453a78076019a9d2c3cd04920cba9d1c511031e169a9d0c0f121814e7e1e6877e9447259c511861aa45b0ffc77dc77b0e15288e51183910efa259c1ff4ee18282376e1878330997b06ac2598ee0973f414c81090c092db1e2c17781fb0772038c0d049679df6184c2f9896d12ce2e7c3c58ba3842a4e6a5cfc96715b3085488749cf8dae273a4b6cad907e225b256cc75517161d2c5d38213144616241068a97042a1d4c5d1873d245a17b42f9878120d61c2c3868ad90ef61b6436b869307ee2dd42558093173e32f41b880771bb548b610a89670f1e443e37c910e9df7184477d922d0df21e3a916c77d12d93bee2e98a970b9e2e042e38b910c221df40fb8967042a084c9cd80ad144644c43c782ef171623c42be903f16d525b61068a970426288c10a81f712ce0f849cd8b6b0be64e7c394871f0eaa1d2c5c58ba70b1225b45c080ed207e48b45c8887b0b8e16fc3f68efa92db173c4b6877ea73f259c10a913b273540fe28680ed0a7240fc829539d87ee4e6e1f380aca73308541fd53978bda185a941c3bf25054e562c8859718014e4e11f8e211a4a051c733536d810a0b527f4cf511df237147f48f14926724cc698936d1a954e4609b857126e215ba989c71326a11bde37b870c886b1b5c21a9312a71f0314048442f8c5e10bc32a50a1879642829c6d37b0b854e2e397872706d11a0e3418732a2bb0f2c106915ca5eb143429d4e69a5ea39a29c4c51d0a42069a9c3c3d113331b5c2ec8998a647012408e4e998c623a62798c75d26452f362cd8bcc9bcf0a4415c4cf184c633c46f38cc29e574a5435a4ef5878a4342777c82b11ba1da2773c42f0a3e152269ac7591a693a6636b8e989b5b3cac77382b71b4536466c882a49b3336647988db9056a3bd26cccd9905620adc6d64d999b320acc77752fb83324bea9c2c29107394e0e77c8dc5056e3d429c0c22305554dfe1858330847f08fc0af814919c14df606e8138a6f7102c01350fb8b2e16445d74e99802e009474c4ed9819e04b2754ced91a623d5471490fb1d514de617682aca6ef4d845695375882e129a299c05901c214cc0a0537382760daa97ac59725e94dc627c8452a6df155c7d353498c5a1b5c04e86cb04464d22942c30925094db622f8d38a6d74ad4386418182660602819cce90b8510a6214903317f54da64d384aa9a5734ac711536788124d0a954c59725514d960708732a6c73d4477c82b11e6d4d86590829116bd4d7e232847f1a414d463ae8d34a6931b2c37882a481ff195c397862f0c620cd407f8026a6870c3418780268e270c4c389531d95fa162c57553118a464c72389c315004d14de3898536a5d74c44975859918054cf60898336a60f1d7429383150e6507860d381e0a0ab1d7482a4e69a60e2e0a695ce69028e34aa12ac58b04a94cde06c80db0e654cb618a8366a63b17342de530986060c045b24971843e25c24c2d175015a02144c252fb8a5616fa91bc6d507a243462e9877e87bf0f7c0564fd787a23f3604282d29f87164c5094c0fa612164c97d4497892e3f5a105c0110ba6186c1058612892f3f3424b8fda841700447e18725181e082c38f86d9078a207c2f990d1246e06f47eb53198b3a2822520c5910b3a290298bc5911473167451c5237876e400491b83baa6132fdc2c38a42a5f715e452652e3a6120c82970c1390ae14a9e7dd9276a52f106c93f524b8c4249da91dc19b0b8548de00e908ca45f2c1411c8b5ca4271e1430947f98ff2184a8ffc40908a946fe31086b2a3030a2c8f68284a2e3234c3b4503580220834816c3c51e05406e1c583fe840f081c30d4f5b8d463d5e379870c9e4b065c1974f0387c20fea192c0ef06493a4e1f091309d0b08342e9861a9b030c049264d13a6860afa607c6d900220f140cd8c0f003a4002607c5d3078a066c75983b70776406c2f5908c938b188411c830126a11fe62f987f8903f0fac37d878a8ff345d430d44298a1a14445fb41fb87d648ec1da409794aa162460a401183f6025c3fc8c39137a0f1400887391c560f847e1842920b6062c0cd8bdf0e56) (ReplayFast.packedGroup 6 0x323462e80c306a2432c49a4575841e1ddc1b883f700ba13e48468575194d1ec638f87230ad515d62ba86e3041e1ddc1b883f70e6e1ceca2a8fe304ae00743d84fe38dc6083c1b894531fc650aaa2ac20f00261ec61f3942a8aeb1dcc37187210d8e081410787770eea1c7c16782d30086023ca29942b0f12007c3d885751fb61342a29c77706e20f9c1fb5451a2aa15baa15c71f170a02b2893c9470eee0dc41fb898d224d329ea159091194d449e10783e712b71c7c3918ca70f0e15bc2b584fb224d251e3bb837107ee1dcc385895b0426083c4a3910e92b70f944c6873b027e31e40a4895b1415513e3c98a0ca89b1e4c588544b86e25052a21c0ed14e950f60778735149a0814a2152e588ce32824adc375143923ee39c873b12b623ec077893c94af109c5974a39898249b432547198e320c824dad06b00211a863508a56931b50f44da898d01de164439a873925ca1cd4526944b14b5263639a873b131a16445a2944b16a926d651c8599147250f439a8739136928e651c8739287a1cd4601859d147528e6a1e944b0e6a1ce451c8bf6a8971dd48a05449a0de191264dc47708fa326aa23c08905a9511630f8f68a8871cd439d9442a87b1ddca1e8f8184263e02a21cb450e6a1ce45fb80f1156d51062fc9138a87b50f439c873525b250ac3b9943fa21e1c2aa1ec777287150ee603858b187550de2c89436a873083c7c054378b2e2ff2a1ac7370e7241caa19ca1504722982a18c7350e721cec59d8a4301d62ac2a17cab101de2a1aa16c139004209b2a15c71f0e46016402e8570a8531dcc387542794ca03bc5ae54258422186a04fc0c3013d26be24489aea8470c0ca10c2910745507e1c583f6a83b0f841df83f6a8370ecc8a991fa81eb035c07a51458e720f448a25419882e16d42575417879250561f283f6a8270f4c1ce52578dc6495a886c017221949de02080948d4349dc3508a5aa4ef1c4c52a93130d9e296431086d9146250444fe86f320b6504c420889924ed504e1e987f707c2287c51383052709504636d93138d462fe28c8c0c9042d23be2ea919090334c4c01347138de61a7436b8706891f1284477423d8e26123a10ec0bb05b2087401782b105ee206411e540f8ef21dec0ef540d87ca4ac41fe940b841e443aa04c51b280f1d7409a8570a80b1ce42e4877ea807171c2e981a0a71f1de43be82d2807300e49c747a58a1a1884213864509121e92a00d2390b9e4fee0248542a05340242859028a46314449184e838daa0a841dc83b50e5e038c07a86ca9b074fec6c181af1d054ffe36e865aa7fb175c2a453fb8362360a9fccc2314ca15f4605426185ca09829fbc3cb07ed4fd617782aca7e70a3c0c5839b07722ec23d9c6a90f654fc69cd878ca7df108c3224d8f827e0f8c9584d839b1e06ac6c153ed8fe620720b2c16527da05440a78d24a7db059466c816919c105960b38165029a399a9f5c021022d034e069812ca7d34cdc08b53e78796077a8a6c3b122994ace27a92b2a7cb194c9d653e3a40240420c3c391030d4f860708140a7bf01dc50153dd833e4f6600a93d89beb0c141cf415b82b637d29edc6a30e1937d60fb82631bea33c204fc2df013d201e10e82b1100d4f66011843ca7af0094011831b081905160a2814f1ab94f561589064a7a70b6417e516d8b9e45b29e8c0dd02754f3e279841108b14f3600788e6a797102c67453c98dae3af29e3c4f10dd14f161e483f6a7874ae414150e78db6439a9e0d0e107f54efe1e48bfea77b12848b153bb8b8e17b42df53b981aa04f29dbc0f124794ed62e4879aa76704d40c353b185e60b229d7c20507963e029d6c04b04ad4dfe27a84a6a6f71cc4395856ea6174c2c4fe858d13f14c465758afd0b1e280a985c59b0b2a2ba2377c9a70dde1b1289ac3c722694bee1bf904ca26b0dfc89a521f8c42228445692fb0c8d4466025937aa11f17d498850139f5e1a1c3c4495d85520a9411886c4823b0fc43bf40a9823a02a41b8908f218e25748098739128e487c36786ed22323fb43c485c90bf5487e964896906021d2490f911980b6015c009801d22320a0a90fc9df2592016c02b801f003600741e483f705060a2c1f08235049a1a4c18d89d3246a188444d879d0a121ccc351863ca2e71bb436345018b9214024aec37113520dd4964895ca0270dc4809805900ae006c009818726fe0612863c3711f95423e1b889070f26423a809c00306e2404c86392c91279431e001901311f20dc41bb908f9f962552809c371275a257c80983732615404e7e589689ec3430491091c69e0f0f4c90f4f01831642fa73cd0210365272e3958729033645f41e291729383066c1e283b6823b241c3c9811c92bf0dd41bc88fa8abf1b0425441c5831e431a08ec11d0e96255208ec7550e9626a44e0875512be1d2c3ab8969023a26a40e2899b0e7a241c02e805b0abe3c8a08ec9a9038a266c02c801b0026244408e812701de37c22afc50b00ba0e444e591c710e221ec43e882b0abe0d0c19f8f6121820f844be49cb80b2015c07480f102fe081449149c18ea6111c4ec49bd88c23e4a4dbc5d72025257e001875506e21c9c38f89070152029c02e805b00b200743a587530eae26a44ec8969088e257c73c85fb0f021e142e489911fda4a3449c897d054a1b1c4ef82911e0e0cfc72b49918ef6)) (q (ReplayFast.packedGroup 6 0x353c2578d511aca418c32e86851ac60e5c42b8d18872f4b041cb83bca0c709b41f492c320c5154e2a98d56a1ab1c9c36250d389ee1af48fc509787e6354a722c05100a64c446a74b8180da4f5233cc7fd21a5098613084091c890b9649a861a84c34dc46b482611aae19e41728d6c8a6b0b7c6ad42618a6a359c0ed8d5304c2154e16d8d5a84c34dc432e84f908a215342b38d4f03ce09846af944323a62e046ac85531aa114d66b381db1aa613e422885671a9e079c2a693710cba13946b7930d04c30d0c29a82609fab076c7ea8d52a10711f46b44ffb8032019a7eac1511ad135fe90082ac99a30ab42578399224124de8f48ca8926b1de4387483b85be0bf23ebc0bb212d0df684187d710760df46b447bb817e1eec40b8902900715446b446cd88fe359a32fc5b50d9a5062297c4fb08b1104613c8d5b0cbe35b2203c2751ab9076e0ed8d6d1ad20b9623d8d6684bb032403341db84364bac13f8d5503b6357c17282811aba356c29787fd1036101c6b7825d1ab20ac4a2582f6880f09fc6aa81db1abe0a046ae852f0ffa206c6ad8299926a359a0edc40703b5097627d80c900ae24da0edc1db043746146b141db80ae03248468d5904fe35546ad82e104360a0412c81db04ba1fec85182990d5e43546b786b11aca46bc2088ffb0d3e391401f85e1a34210fa203d2eb09e613e426e8057019243546b78d5b05ce09fc6aa821b04b2014c6b2806f1ad6359c0618d7f1ac2334414081db04ba1fec40187fd10c221bc3df84070bc23f526bfcd550436096406481c9050205dc0ed8d4f04ba41b495541db867203246ab8d5d067e353c0ed8177002a019a098c0c31acd001e0038009026134663c38d6a8fe7037c9b247db85e2317c01080e30fb61ccc9a8875904d91f6e011802105e219f413692b50f0e3462361c46d1ad915962728d668aa701741d8855309f2423462f87f31aca3f742dc8d7f0aca069c36187da8fe713e484687f31ad1514e35782ac8fe702bc02884df00de1f043f981510c120802a25cd672887030c6ad543584f635723ddc1e905ba1eea8eec40d23b94c461ae8d56a61b1e1c6af530b85b64bae13c8d56a5cf0b746af519d85de13dc36084a9095600942d982ad233a0a9a939c4f52831474e036930c88d309fc6b684691ad140462708d669feb16e47fd42198cc20b6c03e806d00d600246ac8d511fea097c1d882ed055e200c15488bd0d5e1b9203ec2db00a6239c3e192c520ca086410f88931aaa0abc6ac86e500fa474c80886af075a400242fc4671951197e49a865f05be138440b885f0dcd49162318d68a30b35a42318d6682f305e487acca91edf11ac6b44acd843e2b3401a8d62959b087c173827f1aaa0ac412f865d235e35943588acd1acd39166b48d6108de359a339d185217d19be339866e9c830f4404281e29c7b1b64939446188c24b9c698446188b611846a14d83a5d635d62c8859d0b2e28ea6b8c5950b362ff23e4c6db0f9133de6c19244959b030c87a4a6b94d633dc76881531c8129ae7b7815502d638f2534ca69056a0ac46ba4a699ae20acc72249f9a6164c424fac5690e65278e4f189f514d603bc53449f581d603b456649e393f2278c07889f49c4f33447134e31a86a38c425b8d66a86b12e42598d64a5cb4b94651411f8082047a556c049023d2a0e022943493df27bc55680ef150533c65888ad704722e52669c0e3033d33062108e288667063c81b4263a31a0f2c08d4197832e0cca0adc26319e2056c660814919a550f6233845b1a6550c62388f968b5f130c2d792b2a8570c0c312818f2439502e2e98206a673142c2bd85389c27143407685389a7f1b7c69f4e019c3e38047098e0b0186201a97fc5dd24f5494636c8706a24f122499c85a49bff0ad41598dfe9f8f1b847e34f6980ee1302687c62519fb14447b44cb18d2611b497f4caf89ce4942656ccaf19fa32b41588cb099fb0acc15a8cfc83fb06b40fe4cfb8e621cac2b548cd877e0ee242bc8cd10ae24b2657ccaf19f60adc68750cb8a4617124e1c6dd138543268d784d686370094011831a9fc71b7432a4cf58bae321e1e5924894af17542188cf51f4d28160118529033e458a4adc027033a4ab2491c4990bd616f2123c631048e3e9a3e4c3cd04920b3a3d8c5f521bd0db63bb836d06e20ffa37ac5f9273515d686486f486db256c2ba8371131a1ddc39a87730e761c2c1b689550f920fdc10782f51fb202b427d87b08f931cd439d87730e1628540af87c90e761cd44aa910e86db15d41b8898d0eee1cd439c8923140a290ca18837317060fdc104836d191928162ba87390e6a248c4cd877328161c2a491c3710aea256c3b9870b01de03c438f87770e6a248c48889f307ee0824a20939a92471c7c39a82051246510437d820f0159256e2ba87350e721cec5fb943d1689251e52b8b3a91f703248f647c9819231722bac98d128e15d4643877706e20fdc1f387c911f62814104942b0dc6256a3e4c77706e20fdc39d873712621ce41bb83751412109465387870e6e1c7c3918c9d0ade1f2409c4ca78ee61c2a502c7390e7628141bc94431619281639c873b140a286c07889e6990f1ddca25436d867205240af8c7918ba0d7495c91ed190e31941b68c828937126c3624575928e263438f8723194e05dc2b785750ae1329e893898d1946) (ReplayFast.packedGroup 6 0x1f8c12f4005800a356a007c59f095e3592002c0051aae003c654804f01ba354404d813106a601ac017826908221f0c3cf8298801f03746a8809b000a355c1788d5f05d635641cd8131100e09c46aa400582620d4c04d80ab01ba3544035802f004604dc6b584f1000a32a40078d6307b204c496291d31aaa35641768d5f072a50d2007c1310cce4b142348d54800b0d4c02980dd1aa201ac01787bf10b21f0c83681791ac6199c01a88e5001e001419c8449210a15340a1813e82f3026c05580e101be008c62f88e30d9a35b209bc56500a604c41a9809b01ba354403580e101be00bc01187c30f3e41b40bc8d5f026e32a40ed89031aa504de04d80ab004604dc1a74179826202ac17682191ab235b410f8acd006a32a40bc8d6286a7026c05580dd1aa2038406f802303e207946b58d5303b632a40bc834f9ede358a0bccc5f0d9a159c6b6867108b1026e06e8d51004605e48c28d63013607c46b581378ace114204dc01b02f202b41cb8d53069e0d4c6b78d5b09ca02bc09b8d5f0136355c06e8d5100d6100c03e439786a635bc2b280dd1aa2079420183971aca0d4c6b7801b02f202b4057809b1aae014c035802f019a008c01087c10f8641c444991d30dd235643578cd0880746146b1817900460f6632e8452872f086c0bc802308a20d4c6b784eb003605e405680af0136355c02980dd1aa201ac06f802f0a9a15846b581f10b421f0444885e686a7006c0bc80ad015e04dc6af809b1aae014c06e8d5101c2037c017802318be1e0c3c387331ad607c41a98d6523ee205c17e8d5a86a71af436041798136355ca2581791ab2087c26e813700a603746a8806b01c2048c01780cd230a358c27c84f309f635ac2e28d651ade07c42d086b10f861f1447383970fc241b4431866120ce0d4c6b687cb0d562d2c7f98c3482f303746a8817903e20f620bcc17909e6086a0bcc0dd1aa201ac01784dd0136355c02987c120e21f144318179019a00846b28397055a0e6449683d99ad613e410d43979aca35bc26e806b005e014c3e288630f86224c357809d06a616846b584f91ac6199c372435389ba008c00a84950922100c258843d1ac105e626e80cd004213ec27e84f71ac635ac6b285a1125a10141a941378136355c02980dd1aa201ac06f802f019a00841e981ef02f2512c1ec9071026e137427d84fd09ee1f146b18d6b1aca218c2d0892d080a0e6c1cb8494826f0f648388179289603746a883d30136355c07080df0042317c2a7865d2296358c2b481371ab115a60f7802f019a008c10f839b23a6426c0ca84e70ff6167c6b290a3095e1abc14d41378dfa04da2a7c02302f215a4a2580dd1aa200bc0f7809b1aae037c070854f07b2212c1e980210cfe04dc6ac839b07b519fe0298c5f0d5e1e0439986bf0cfd15a60bc944b01ba3544035802f03de026c6ab80530046037c070854f0f8a218c1ec907107a603340108c5f1ad61a0c6b285a1125a0e6c6ac81370d7e1abc3998495080a358c2b4852e8d07354434186c1895e12a42e585be8d07014c35786c10cff25c46ac454f98be153c6b584ed09d2358c6b285538a5e434c4fa454f8a6a40446b145358ace14ba1ecc179289603746a881ef0136355c029806b01c2037c0178c5f0f820f646b58d6709c2137c6b18d650ace452c9e744ef8f021cca1ecc4e31acd05e6a258178872f1abc09b8d5882f335bc06e8d5103de026c6ab805300d600bc1ec84110f821efc448885902f215341cb8d630cce4f3422443978a9a03746a881ef0ace35ac6b488e11acd05e606e8d5100d600bc0f7809b1aae014c20887c31126008c0bc8d6b072e199c22a8d62872f00bc9e386af072d05e604d8d5701ba354403581ef0822008c8998d630cce05e41ca8d5c82f313bc0bc813e89df026c6ab866701ba3544035802f03de153a208c0df01ba13c427784eb1ad6358c6b28561279d0f663a983d8872f03746a881ef07a6026c6ab80df005e00841cb43d98cba35bc06e8d5103de0f4c04d8d5701c2037c017802118be1ccc3198397826e35642b291d2826f0ab496082a68137512c09b8d6300aa03746a8809b06ba357c0f780df01c2317c1b18733067201ac01783971ade359c27087c3100207bc017802121fa0f646ac83990d7e4fd21cbcd670822217a09bc09b06ba037c0708c5f06c61ccc09b80230cfe14bc22c84f90f21026e07080df0042317c136809b1ac60df633f86870e65026e62f80e101be008413683bd01ba3544017809b21e90d4e24a839928a5026e6b784ef00aa01ac0ed8d531ab6079405f87c30f3e20ea017c2d7072e14d46b780210aa600bc375826c805f0c5419c85351ade1a0c6b183970aa6026c62f8d5b05b20b746ac8d5f0d7e0d741af83530e66353c6ae80e51aa200bc65481db04f2354c6b6814506f900be0a98ffd005e355413986c28fb7008c01088bf0d0a1af418a8d188d07154c42b831520c6357c1ae868300461a1429785270fb6039a831c315072e154c0118c5f05d20b8c6b78d590d0a1afc68cd3510a5d215e2a98021117e1a0a1cbc3970d0714d46b74397872e13ec10d467da48a358a1cbc2d700420e5c1568d5905b2356a1cbc2d70036154c01180150042317c94d8397077a09b41f492e71ab50ef633e8682872f008c00d801525360e642a982d7019a0084070852b01ca))) (q (q (ReplayFast.packedGroup 6 0x4ce47d58cbd0b4d201e4a78ad90c35200e30f86970cd1200604484968ed71dac3bc861a8ed717c45a186d90be617b42558b2d0db6253c5d18213042a08343b58a13221e02b40498b5f0fee363c73d8b168f9f253c2f885f316861d043b4837108921c2c9168ba3132111263c3910f042a0ff214dc29b1f2d096e36f83c91d2104be078853c81631cc41888313033e4e3203cc0f1036500ae32392410f950036058802b00c21e9c3e7885500d2013c0fa84ed00f2155c842800d025e096c22447ff8622334a3fec585262d095612a8a451476161c5f847fb8baa150a358c6b114d235ca3f7c31b08291f8e2b880d525c11f86093834c8fb7049c2b247cb86060c9a3e2c6d70cad1f0e14187c185e209b23dfc03902fd0bee28d918f0a86012421e8023081e10242b8817502720bec48c47918dc61ec2004c6d100111c6618288c48de308e444e88230e32191a18fc58b084a0c7a374c1370e5a4ef2373c41b01d226222bbc5771bbd1b961a9863d203a005c08b46cd86064b8a361c7530be61c0c3c446c18d2a468a35fc05d26cd1ac60388a691c860adc72946ab882a1142343c01700420462341c04922351a064f7868101da03c45084681947e03ac59b467f818e024a33ec045223519ee26d85cb095e134a33cc6ed0fed19c605f839b100d077e0ef804103b9199e0378cae8cc7083c82b4197871e173c08685450e62147c29081968bcf1ad490d839c8bcb0f2436d94048b37035c0d04569818e159e020808e8acb03ac1b9816d267e48f22b0c7791e79154e37688088a9f1b4c98045358e3e233a1a2c025054a0aac177834489cf1b6c71e44959a26191a234d4030efd116636c8fb6889b1bb43c544118db61c3a203c6f1223d1016213864488070f1c8cc43d9878e44d402392fa847b146c8c794090a86042c07e844d04790e5e1e881dc872b0dfc1fb438989b6135c20584ae86fb17c493d43538046006408b41d383a60d4c2ca859b17e103860708dbb1b360ac46d8435b80a201546f6435383a6306c0e9858f17ed0d3e1a78def1cca057c66f434f869e332c0a98e1e869f05240a38d2286874e4c07383431bd2058466c434382aa052c661433d945a28c42c68a3685d71cdc97742d9852236b214dc46108e634e214cc3cb077e067a138c06905b20acc8324261a2765094056425f85c2474a0b2c16514d508fe181823928460a4447681af064d086e07892d10a79086639d939e83b70f3c4d941798af6377a0b4c41b046a34320b1c69b0c95051636a82a10d9504de250912e82631b7c1268e4e81cf08fc0ab816b02c503961e583fa81c3038479982b51ded038615b82b31de502f61e392fa81371c943bf407d8b620682002cd6701c200146b34035a1c20ffa002c0051ada11ec6b44005800a353c6b3944304f209fc1408d5b1aae35546ae930b067e19e405e40059ace00140ed8d53006a07ac6b585670cf90016002813b0436050c0ed8d5304c235ac0f58d67006b356c01a930b03b6354ca218005248a358c1408d5d00fa050c13082011ad61fbc271809b1fba05046b291f71c8a0ff204dc1db1aa6050c10087ef111e09846b5854d0bc901f66a99443000a04ec2b38d691ad618640b484e31212241483c403583b6354c3048d68805f0e241fe400f84560d6c13640098c5a1962003c40907e900166b3867d000a353c028803518be003c0038d57001235440f6802f00d61a146b782690d0e197400d87890dce13e445e80ad015e1f12004c0e301ca0df2003c007000a353c1a1833f0012357c6ae81e7212d00266ad80051a9e001c19f8d5d0686357c04d8ca9001e197401780cd004604c400484fb07e6354c0a687ff1fca04b42a68450801300bc01a800f0cba00146a780070686357c6b7813100fa0bf40048ed51035026e00380051a9e026c0028d4f03b6354c0f38035001e001c19c8051005e359ca2180e71aae1a1413a8271028a35546ad82611702404c6ac40e7801e00d40028d4f03b6354c0f38d67288619740038c5f067e357413d82811ab635546b692c5043201ac6b78d510d0219ec81d409b9abe0d0c19e84071aad00d626e8007000a353c6b384df09ca138c6b28d6f1ad600d46ab83432619003e0118453000a353c01780cd09ba13e42798d6b1aca359c0fa806f2886026c3ef800f1a9d026e0028d4f09f2200c6b54007800a353c01780cd000e137427c84f31ad635946b381f500de510c40190ae800f359c0028d4f000e35ac6b4809b01c3420c654409b83b609840a88d52800f510c01184530cba1144293854d000a353c01780cd18be07d427190af00d6001c6a88d5701c60df201ac0050042317c27284e31ade35ac45f87db062a3fd4a0c80e6801f3f5449b4005805e03340118c5f01ba037c0708d5100d6026c1a980051ade0bd417782f31ab6357c6ac8d5702620e6c0298035001e358c29a8d6b0aa6359449684e920f9003e04d80051ade0bcc6ab800f05de356410f802f1ab6097c3318d6d05ea357c833833b1aba03746a8839b026209f44038d54801f026c0028d6f05e6355c02980dd1aa20bd46af82ef1ab20e6c10f8d5b02620d4c055806b005e033401187fb0ffa428c3ee87bf0536065427386af001d00d604d80051ade0bcc6ab82ef1ab2087c6ad813105ea357c05580dd1aa2038406f802f18be19748a58d630ad2) (ReplayFast.packedGroup 6 0x7600989070f26000c1b892c912d2028402d805712aa0f1c1fb8e4323020a0c1e983e112721a8c354823512fa27644e983052596226c41e839d0522277c00dc6cf1299004e00183710142016c02c8057003e006c0098187003a1bf43b1837706ea23e439d83c72142390c8c0828308b25074479819f011e23d435186a9046a23fc47e8077121a10f4485861f084612546c28d791b3e32cc0c6800a803b0074073903912d1039e0c380e70eda2442073c2a5030e000c1b8805900ae039c106816481cf016402b801b0026045c07342a580b2000c1b8805b275611840c3838123fa24dc70f40a78522190a00ec0030ec6061c1b880a70142016c02b801f00260074964895f127a1cec1e38d4f1c86116448a8929011a4604a0e828312b21a8c35482a5046a01dc4b28961087a187c21184951966367c3d08da48dfb000c1b886fd1f96000c1b892c912d11bf674890391bfe000c1b881871222390c2c381271d66396c22386fd13b1396e49c80a700b200744ef82a71d0625f41488e5a9c87016c02b8e429d67017402c8e769d230ce40c3903912ab47cc4aa418780b2015c0c34e838616357a6ffcdff1351061e10981869cf717248cd4d99995a36640aa86b09ccb0f441674e5387a2022c722c6e105a9390e12482829c7b044c1e793fd1c571cc41984e1f80ba016402b8911135227642c384471a72054c73b42198db608626ffc5f123cd1bf602e805b0c661bf43484def85460eea6f6c0492605026e36a809b1fe108fe44d88a5107a2054415823e9a7b0e4469e43338a220cca6f5c5f70a0126f603b850308461302313c6271a8e26f47cc48eb821a0e344758d3d80ae01640c248eb821a23ac3988d3d0a8935961768b169a7b1de41c6870b0df23592542c4871f59189e3138a851a791efe8eb87be9bd30c141818b109a071b7421885d51a05377e2eb854a9b8f1d549014dbba21e4e6c4044db387d211326cdcc3905222eea296c5c70b9e14b204fc4e5013d36466c88dc3018636ca6c8c0b5016e3d3a6c7c77707fd35ce03b800488bf117ca184d6f9f2a3e7422d8fa4967304bc0788b389adb16d427a93749ad70f0c1da4d699f62152240ccf31103113b603584ec9acf03f42a34cd38a5614a401346598f322ab432c4983828a13dc4c1455f89ee157a1d7c3af19a52f3e5e7842517cd35963be90b507fe083c8484d63a0a21da26b0c739220d357e1f08d5d877e0ed21b7c36f070a04ea35bc92f0d6d356e1ae87c08567001470782b31c2d2de65bc8d5b144a15ec50e4d5b8afa16545c64b7994362de42c48b829ab337fc0024d5795b62b4c1b98a0283b3171c2f585c0817317b4309406183b2078c2e681a6805b00b405c815900c135561e68249066d354e399833101b647726a8c3e50729353e1c590a09a33109c7458404852f135c14b84d089470d4c2514d1399b2187c8374cdfa566184a66cc6970c3e4fba668c7570bda1e32665c06505053316477872d1f4d330e2bf85110bbe413a65ec4470e8a1dec44d884f10073b6c4014caf8c3e4d3a1c4c77d0ef60e22654ceef21812b663aa840915b2114a5b1ccc502aa37aa584c513059901e69d0902100f1194e2f88ffe85ef2c2454480f116c50806025865320e502fe05f82f727da080262fc51b2371303e5cf8bfa979b4b448224b81970250bc07680eb16752e0652189f301e228525afccd3204a067a5adc5951799086e212821a96a7148c2fa879b0eaa51425a5ccb505992d0e9ec8548967348841934b378842086a596c6ed0f612c5e39587250e6235fa56cc5f923c9050606f81408217067c2e140fd81fa042c01341fd83ca07f2331c3910cc52b3636b8f3c950b1194a1e4a05893a2812535c3c31d0529a61e591e28ddf1b3c3774a4587964db229ac5d10a6915762ea855c9247171c4914a138db2450a508c383282d27d6367917293df1b6c6e949e98ba24a7235bc5c90d6d15a60e685688da31b4489549b38eaa51024c7c6cf22bd25c628d940092db173c2a543eb87d625b207fc3cf01fd13b6276936e90b70b9c42d494f87ce4caa49bc73b250924b63fe8c0e92130efc715490586ea4c12473c5cd1d65239636c89a691c71024209854891c3031c8b048db8b724cea45fc047209507f605981fc917b045c08d80492325034e0f680d28f5302d478e41c78762028c0d38d9101ae390203ec0d7038e01f2230c7290f510a6e14d846108d6118c22e8d2e85370a6c45e847708de34da45ecf8908fa34b214dc29b1f1521769798f6a8907217424148938db64512448c3d3208116de398872923ea16dc302488f8796218e10483fe890b140c242474f8e9e40ba42fc6f30fed084681c821090b341fc7eb42118422263c5a948558bee44e2242d3ef0846121241dc18b0b851dae18290408d4f4f8488e85448c1b09ac6e345ad8dc216b2108c94f0ed62154596883b16be18344f493a91de2470435386130c32173c2e39091167210e4967916504223f0c7c74857887238a242ac76b1b5d20ee41d876b1b5e2cb49458b5b0d321cfc93d8b170efa173c2e38b391696164421080f710f2236c3b483771f02284a41dc76b0c25205e2e78ed2900f1ce48dd47cf8ba2185a3b5c76b0e16201c81c8b5f0ed617742e785d30ba2171c3088b39150a2cb45a5850d0be22d0c2bd8f210f9e234c43988852012)) (q (ReplayFast.packedGroup 6 0x3a5c1694cb7996e0a9a32dc6930cb6195c21b87669da3349471081591da123be21891b511dd428e0138767085b10b48f04bf58c4a449a51fd01d266d24d62f889348b2b16545fa8589147d16562ca857b149132fe34d8cbe8b1b29542c68a3ca137171c3bf50978d261042848c3bf211b0f7485e5085802a024283cc3e50d260e0c83c50838a0213d41b5508193221c2283ece7b27ba140283cd0e107ed0dae28e85c90216035c2e1435586aa0daa838c3cb257d41be3679246a0db08240ee50678e721474399504b807615221dec3bd0e1924064808bfc877b50a41de435586120d5409d80d506611a3608a904a8857175434685450a8610ac07e468d8baa147c4cd80fd0866152a345d3d9034118d6346868b09f218d233ec4d10cfa135a832d3fb0a8924d649a861292e325c421e8c5e917f22fc2a4506380964c52504d0631412162459850638af61654505503b8a3a40ea82bceb30159414606b81a49e7349ec27e87f68bd317a479c4f659eca4302825c103004d40f61c183fc9e9f0f947a7503b8e724204882503587a6179a817c5d509a1401610a83fe87830c2c1df8ff90716093c80283c101ae0462812c30b07164e92809c3d31fc94046286935d2181402e10991d09fff45b40d94ff3878e507a7d8c2131f6124f6182812720823fcc41780e91279399636d8e649feb17248624fe5841a0392483c38b1aa9128e2518ce890171bb436789070899154e1f083bf0eae49ec7f287f683ff1bb43678553089a202c395872703fe0eda4aac32124c2209c34988ad12aa4a927f7c6211082210c44c8811115a192447684b70d713f96a0d92929687459c1f083bf0e72173c3bf810d2362242485d8fb30342166c5a1483b890e20ea7ecc41b2575076e37687390eaa146c2a9878927c6076a7ebc23906ea1b027eac8d10ed133b61488cec9f870c043604449a4f61fdc1c18448936f1ce44db4dff870a37fa7d8c39107f936d62448511031e36d42d54fa78b9e18a43948fa680af224c02b46ab89f21aaa02bc7390bae015a7d3c81f04c1190635186409f1f40f42d54f898eaa17d43c64057878a015a7b9c6930dda451c8d84f6f87a61daa3fcc81f0ff1241e48381da8fb707e42c187da9ecf0a441084f65831e4c7a7a7c38507ed3cf6a1c8e829e671444a224ccf852245ba0a4c1530292333a798c3e10bae08341048f3103764a1c30288cd0e5624fc3c54f31a31e151439488ca9c8f08242fd893f033623326e1c5f9015935de6bb8e47056a39526e0cdc31b8212d42598dbc9b833d9425c8dc09b87370c7b984b71ecd3c961e5890a9e3b481c3c64f01834e4f9a4c2c5f307ce261277bd3d708793bce18d86aa840f175c1034687a73235e219ac68706693bc610983fa9b773a14377c3e114d21bbc4dac9b31b751bbe1f08a690dde272c6bc878a8ddf0f845348d7911964ca439386ef13693bbe1c6941c9dab084c769c39125053ace10a861a9d23454c0d0831923f504362f6810c9ad30e2ca0e47f98ba61fe2001c0031ad124fe001893e9d07000c9ce4cd38006334a40cc0031031359e0018d66917f000c45f4d538006354a07ec00301f902c600180b08893000c22441978006065a11ec0030479122e001848a84c3000c13044078006101a6ddc0031b75396e00191189c87000c8484e1f800650fa37ac0030de9256e001895a8ecf000c3b34d3b800634ea6ffc003281936be00193f09b3f000c9744d8580064e6a5d1c003174535e6001910e81ff000c07f43df80060f7a6b6c0032685261600189849aa3000c9ac4d3d80064a6a68cc0032559270e00189c28887000c22149df800642324ecc00322c9274e00191749353000c7ec40ad800602b2013c003004d266e0018fb092fb1bb4150897c931f1b6c5fc497d83b61e224b4d1b1206925962f6917e8ff3000c3fc496190f24ce24afc6ed20d525762f688de8dfb187c37e495983161e6a4aac6e3237d25368059170927b20fc78081dc927317b46d749378e760c24355480180061b6438586ed1002443a494c487131d24567e3871f1ca6499c111891105db0ab49fa82ed0f151f1e476918922dd125e22c85d10db236bc30d8497018e1f1c14b80191fb5244636c894c921b03bc1b98bcc92170f9485e490785da25743f993e283b744a40ed89f491ff0f1c6a848fd846a439a344c633131e15cc34448f9891246b247ac6ed0e0d1e96393844c81e71d5424484270f4a03cc8d648f39fce0ffa46dc3d3073d1fce39493751ada44b237ec23901e200aa04dc3c301351af615090e9028912563989186891f123c1d893bc891f1b4c25087870d9111a68bf848f0e5a0e062e584a1026e45342e042a58b8e17b439687270b7a1af413140b98b8e02e2131c5ed0f11080e0018f2483ff236c36241db8c724dfa0c3c6cf0e1504368fa871f0e520f843c783bf11e24a1c0ce85c70b7a11a436c919c81cf1dec13140a98bea15ba050c3b10345026606a813a80bb1fcc09d405b8db2358202cc11303b61cc42a24057a362004200fc6d9231900762ca80ed1a31004e101809903fd000e001837100b6015c00986ad0515004e001837100b6015c88b8013120e1e4c4e9801d00060dc4964896900ba016c02c805705160a0ca0e86a3046a25f44ec83050e8e187c965889b0f3a14247f780a91352142c4cd810d1a79) (q (ReplayFast.packedGroup 6 0x1dbe8f68067022a0cda236c46d1a3d141642e876f0a0a348a745ce8b0b3215fc5264e8b94b6161c60d4d219d16348c2318d209d1711ac9874d1f9a4e3de42338f708d1b1a341984a5781da1eaa400c6970f571094745928085cf0a4457540bb9efe34947a88f151b8a0b9c05d87ab22451dbe3b7845b1a3d0cbe1978331008e3f3a001c00314ad091e4008616800710c42ea86dd1dce136c0218003048e023405284af201943f62ce8585148d438e011819ea1072274457927f264246fa35fc51d0d7e102c2e146358eae09ac94586f30d4618d2840c235057941b6179878a8153148c3aa80a8a0c31c5c29d50338af62532812c3c90db21d544d9881f288e02b27fac5cb04a53f6e2e891409e43146c3fd4f038792016a299c5330ad93b0e36f873725a93a5e9b680ac875b1cac9fa83ad0f152cc62c885851661393e31094489b6b10c473d4db1846a49826b2c50924b935562c290609aa3091472746bf8a3a40cc280438f8d7e0e3a298c53124fd28be2c28a2e9a9f1af45914cf58e7e1da2676c3210e2a1da265fcfdb125d0936098824d0dbe3012658d01d1bad30266048cd917a125662e58958988701dc1488db0985b1e4c5a74c1191c61152602c2cf05aa3ebc9e14be78d524ffa5e5c6d919612f0e1e5906c900317b44004ad995b247fa20bc4f5082d270e21689c28d7b0dcc91f462f87861af202cc5d700b110b6317842c875b0eb46b2414186b205022aec51f0ab908f639c823c96970f2c6a840b1862a02c2333c0550ccd09c605a82708cbf0f4c9f94417882e197a2cac59527f1188e5a5931c883b10743118644969716442cb8ae8962f4ee409e830f23150f361c58d55022a40945e183cc949716742c28a4a945b1b6c40349078dc2511a1e7c42508462dbc516812717950f36483838b04920f341e78115162e2d2c04780c707fd2f0e12490e3196a2c5e9d2824905064ae4033925f01462c5a5d4c36b095204848414b9d884a108c51643bd8d46085c06483bd05152016212842317511a0e39d8683100a446a3d4c0690f512e262fc8f3c879f0f3c99e448b8e761afc245420387160f1c39885210a3e080a37ac6f510112e1e10685d322ba035c9f34581a08a304204bc581012d2d0e182942088071b0c8874109849e04242014b159fc6456257fc3c91f012a562ea8fec94bb1d043a18b8692bb1d0c39f8b9c927b005c120923a92030f2436d8b6891df1be4386486381d62e7a3e4c62524391f161e5886313691a666bc88088d0f3b0c48045eb8e862c522c6c7870d0d15861fb913b220d149639f85ea85e335c42c642c9851a0a2c16482f305e242021d7c3af02420cc221bc5231e0646f2217c0230a4a4b821c7c731061e4b8219ac30d0669081e3c98a90832f0f8482d410f860a33b207fd0fd040e0e3c3498197085e1b5c12880ff0f8a1cbc087442fa1fa081c1c781971a9e25721c7d0790d260f3436d87c904923ebc16a8287050a0e3c95c41978ac2081c349912d0b9e065c36b842f086e35b482e45eb8e821d0c5c44197a25a107c2b086990d36081c87e907915862bfc5ce8c4317ce065c03b8a5d06ee406c1c58ff31ad219fc834911d1785158610386930ac209443e2872f20b9158620f86990d36081c87e8c0515862bfc5f38439084201dc3b1901b071619fc6de4207a1fa081c34c869b15290cb636e88ee840f158439c85eb0bae0cb42b085eb19ea17ac2b08c2d040e1a6c87e907912621a6434d820714ba41e45ce85d7041a0f2c07283d317222d0c60e893d178530b62b085eb19ea25722f5d0970bd52f3e2e786db0e723fb22f5cf2121fa1a6c34c8ac320f22e746218aff0f2632fc18085611722307420f8be700ee2d0c5e182911b6a30b47fa85eb14ba062c8114b699d2e0b3a59bc0f11f09257687e912a8ac31d8434c869b21fa2a5459b8e850ac21a6434d90fd1e4230122b0c6990d36257487e90790ac20dd41808f210d321a6c3498ac301e23e1448b8421179d15862b08b9c966f257487e912b0ac31b5c39b8561251925763b0895d0d321a6c87e8a958d2645ec5ab495da25a2a5459b85d30d321a6c87e895d190e30124aed0fd0ba64ebc1e592490d321a6c5e18a5d12ba24346164b378ba61a6434d90fd20f2321c5ce4a95a1fa2a5434c869b0d262cdc8bd8c04966f0dd448b917b15862f0c59b8be6952b1a6483c869316d22dfc54a830301e2245c5b984210ec63e12896d0fd1e4244ae3c98cbea093031c16947bf87221efa7b5c36b234125c691c835312e134de3708d609a5b0efc3a983e1121204348fa8e910f151efe2eb83cb2092041c10281e30f7e0772658c5d509ad1a3e658868f1a5a11c469b446da6be348c2368f6aa2531e4c5ca45eb8b9e147428085c30bd6128a890c6c30159447e39b86dd1f6d44761488da2a233046c0025117a26217c44f48d848217171c085510f87ee441e5d183fe92c34e84078896110512fce2c2859117e5263e349898ea1fb1a4c7ab4a3d8b3a164451e50f58e821cfc5a050e98a5e44cc3c44f218dae3c82869d337023142f63ab836e9fc708546ee436f86de0d9a45fc5f50b9249e21f6c3ed0df64ac232dc4311fc5094e2fa9156848b094c122802687df0fbc3bf4437802a10dc32d8693085e1cdc32a872d0e4e22fa85dc7370c5a4c1a857c75d272133a6674892e9d2f) (ReplayFast.packedGroup 6 0x5ec1138c0684871a8c8374227884210945f4417b884610945e9411994c2165c52a410591de3612029c7550dfe2e1201ec49f225d007e5328c0b0b1e30fa005c00b00a60f1c1c59005249e47b4033803b066d002e1c5811900a605ec01e800b078e041419887310e5635b400f806507ee089c2258d84844f0ffc7e98570803f014c1e3801f07fd0416082805282f7014c1e388f3066d014e029838b02331f14005411388461094570410396f62e543d58b9880a7002c1c58053078e0ffc10a89b480a723fc1e3838b07fe014c08c811302f646bc0818219818e134a0bdc64100a50466029838b00160f1c80d8ff302320cc4398872b061e4b845c4817a82331b6497e811880a7002c3a7805282f7046467d8330823341dc2b64053878e0e2c1ff8053041e040e4da800a81531e4c5b8405391fe0f1c1c583ff00161d5411380531a3e02a41c7833081531d54511851b02061f8c2458dc680a7002c1e3838b07ee0ffc41a8d69044e02a43aa83af1fd6276439d831d0486360c2ed9249043246c48c6906900a60a6c38286a310da009401180190f8204640bd42438a36150c2b7877925f9089e83b8ddb0271080e3c98afa82830504029848108ea11ec697400d801a338a04ed1af256a02720e7ce311c4e38920ddcd051a3a0ac468b414180a6050423b846f1a8d0506699847d1f25044e36c870f000e1c2a084c023087d007e47d8334801704241c5801f00160f1c19b83ff040a23ea084c38b003e04161e388f280b339f47388ce080a70c24029847108e6352a029cd4308f23e9200fc05300160f1c0829249003e044c02c82030a89007e1e3924900a6007c21c41058016175c02985d908720944029800b0bae176421c838b200e0f1c68f8767139d014e005810500a60e2c14d8109039e47bc386410980a60e2c7ab82c880a70a6c1e3838b00a60cc439586a301770bf422b405385360f1c1c58243001638f408290a104aa46341ff873b2362042410c801127021c14643831d03760b1c76c8d090d4609cc05d845710721374029822702a6342a084c3c7226a0e2c7fc86a30211041610281050281090e00587792036082470f400b8716002a101c51f0096045602d843c801b39fc2398e728017003447583c700161dbc06483fe8017006c1e3800b226a494c18683508017003400583c70e76093c1218ff3040613b408a862922b60cac3c2840c844f33bc68a8cbb1a3633840f68270839f09ac1aa4115801a002c10191b88017003447583c7001644d49298fe1066e2c5c398872b061a04542768227081610242a0836b231a073c38283ff1fd63f7c3c442278016494c00687310a861de4387800b226a494c18683c7065d002e00683c7049e090c27683bd0812073c1e3800d049e406c4758ff3077a089c1fc805b079a025413983c70486093c47584ed0812008c09d8feb001646841a185fb03420d7a005c3c70486093c276840919ae102c20780230e760cac6a987831ad21e140cf835f07820cfc0058682878334940058f76877b003480d88eb04060f1c7f583c106560ef422b829a844f1a9435682268d07054c73e43cd801a23ac1e644ed9ada1a321fcd2a91d150f067158546871b173c7f6400d8036003219fcd3919c235346a48d410aae0cfc42d4155871a3c540aa8e4c871b05ac0a98e50870f1b546e9437b88720a6a1afccd706be002c6778d391976346c6708d49016a0b6c276400b88ce3abc73b8f6d1f363d640f8800a86bf3d746a18e7d1f2e3ad47d182db1b6e13b2046cf231e3e116c793400d878e0034046901b07160cd67f38336811b0f1c046800d066a44d41c58351851a0cbe35187c286133e547c8847f1a610bf627c91388493012421f400d811a0f1c006827b11f60ffa006c38b001a0a2c38681cf0d0a47ba113c387059100361c5800c81f708546bc400d811a092481c892d20360f1c18e830907ee400c56686a3049e09cc1e083af001a1b64382867f01f605ee1a180ba81f710e408c802308aa0a6a006c3c707ee02345668309125a1cec18e870b231a47bc07d83430536335c3c38d7908721334057817b1a4a399c7b6800d1b8905ee67382db05fa206c858883706a20dec19f8ce081f7046480e878321a5023604680fb00ca35e438640fb811a0e34146808d02f603ec1c683c7008e0cac82e8f8117fe090c145877125b23d6c691835f044e1a0c499417b871a0f1c49b4141871a0f1c0a083f8811b0e341e3808d04fe0cdc0bd83fe811b0e341e386a3126e023489a925302130c343e1408d878e2ffc1c6808d1dde0eba046d01b1db20cac08483c7287209240468bff200609cc3568f8125b21a8c354838d02861cec18e80bb23de0a6c3c1911a81771c2c05d86d9087220e419787ad067e342e7388e7c907320e46854937a09a24da197cce1067e0cba41ccf1f08e63c9a3d6d0d706f620e43d691231b4a11cc6d5400d801a3dea673cd1b1cc23d647af800d1b71335e6858f2308ce3c9a49bcee1030920d60518216865f0dec86b883519ae421c6734309878e2c5c184832e8eb7114414d4355878e0c243ad836706121d6c1aa422786121cec49b8415044d05fe934923482830cc40a0817e9a470a2c347c7c107ed189e34786268f871f0c1fb4d1f8092012c19b485d90ba11cc23f8dd090bb378c23c8dcc86a336dc89183510009)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c57c8ad719b20dd47dd44a384724be4452882b00363b345cc823f16c90bf65488abf1fae29b215dc08d003a002c5948a7f014e3d6c5a840a78c3e002c5678077129225141c88dff283a2c4458e842319b2226c45188a5107a229c43588151ed2006c108829114461ad415d818d013d00767ad8793003a023425190910fee19e437180a708462b8c51885f31545029e05384b313fa2964513823f05f912ce1bc85f301d62be456e873f1951029e5608a9b014e29b2251c8f323e21da446988230de229b44fe86bd15ad00767ad808d003a1e4c005808d165229fc56780770c360e0c84883e50eae49ec3fb8679163a42d41fe83cd09461b8c108867f052236ac6d484b30c85186e046800b16a21cfc5948a0d16220ddc3b488d30c2f227466c401d80161e4c5948a7f16662d44506861f0039183652a8abd0d7a2e52114ca5506f22d3a0c2c9ef0a26439c7b193c50822219414185690d4608a40c245f384720de407586f10652234c413876911422e3a2f4cae3266a2f822a4c591263114968a891af0bd100be1f2802e84d70e0c135860d265a04ea046c44901190e1e1e486d5070e24f428987c2811b02341b8852505cb03ec1ff82e507f914960468371077b342c38587790ef6484c2b0408d9a3a023437993db011b02341e4906b01f6163430c408d80162b34046859d0b0a25940c3838b9f02084c7d8877b0efa4bf430a4187941627ec50e8a47170a2922046c0b9159a02340c342e58efa47aa046c08d01f60b92046c6ed0df212ac04685cf01f6186a046c43912ca47bc14d8279213a0a040468f751df237147a88f7705b6424a0c3c1871df63e020c3cacd001602e41c585cf030e0ef42f984ff0e521e2c5d1861a89ff1514832854327b2045a1dec5cf1fee1e243c787290c2e2e8c1f984ff0a923f9c1a984550a090e2e7fb85250ed2234c439882300160ef4555838b166a48f45be43bd90462274005801b24ea3024310927f24960ef45ce8d4f16dd34763498b2da1d603fa123c5d1048d0eb611783ac8d7f172435f44178e5a105a073c77d01cd1bae27e8e4683b72cb40ed44a389ea128a344c6eb0d11346e1c88f3c97130e445c44b4b80164412550c6f9169522fe3aa88be8aa70f9485e448f8aa63a9a234c2391fdd071e24784688143071c05043bd8c8a108c1de8aa09a2f083c1fe4d158722342e4c8870a83c74a640f14d058e86513267dcea10f1133be2c8897c99cf3f8c0564a6b854229ac478429d87c20a746ee89d919c71be48354ce1a6821b0461e4cd785222c72665cb991f8630f25c2c2391f8515ee2bd850b25b5129e0a28983094d21967b193c51fd6031c4ef410b8a3a21940858b8499631b8c90f4ab58e7232c24f8c9f10b122ad2658c6d5071914de213853712990c6e18d8ec686a30d442fa86b697af16145eb4c1d8a164e5a0c2cd5b03091fce3f986c489ff47fc8e184fe97533dac8d0919308162ea20f0c5d7002a04440f041a7834e42145704b87841a174c1e59270970b219473d4b178a36463c8328353215e045a1eec3dd26f10d96996813b06c92bee2fa927a95c308342e98b871e0100be109802e954b360c96c8205070a4eca531c3cb25a928be2ce8a2e929f253c1544a23959e2d0c58e4a0987a23b0a4bec0f124fa35143b449658be23fdc4a8c0fb0c3124de2fa8c28830306040134933936a1eb247fc79315ad23ce39f8743172d23be1df83e103fd2206385861b042a101a432c3531751216e1e9911290730f843aa8c29101217d474845c78b8e2dac8a08213141120de2cb8b289037165c5a8480b84220dd44b347ad8b2e1eb23f1c20f080d15d62ba91228b8b067c2e247ad8b0a2cf2337c66f2296189a3d5cc1f185e311c9188be88843108481447a58b964262355c6e10112387a348c6f325161aac348476f94a6122451b45338a6615aa364cbe9185e1224623452fa79e14ba207c2a1081e25f2297c52f0d911d3e3c98a6c8dff405c6c246c7844a452221bc755211e17d421b456d8e9215b2352d1290d0b1e4c342468d8db63a5a342cb970e7e2dec4a68b708d074804176466b8dc2476c04490cd05d9191e0c78a528c732f945e9858f146d16063c98b7a8ae31e4c5f0456d91024052293c527171a1d145d245278e8e1d2461140039b6a000a276caf100ee2f62252cde11801127e75f8e4b029a3412163cc03084e2f9212ac44704a9042e16393d90215122e281848912a10b9e1738c4682cb356c0b244818f021c2a21bcd8d086d11de2938cb088eb2bac5e98077156111963248d0d0c3e312222fc26d0f8241b2207c72713e91036603858f18750fe6886840d0c790f367e090690f150f1e36386c90c72129a1e0cd591bf90ef6210842515490ebe3d289f4871f17ec3c4438ba67216021c0cccb01590d7e3a0873f18390d5630f866a86a317245a943458dda202c3c442a58bda0a944b2838110c90cfe13e90ea866f42cc7b541198b3a046219ac59b20010cc62138d8908090cbe055826c86571ac40a38cac861f47bc383430d8d2e4bc2184d13f07f10bf693f92f114c50b9e5e2829116010b1e8e193cb20f909c60cd85cd0a5212942e142558c3e19a48e2864684a330341738bb0807b18e41a2803c849f50dca1d4227849e442c1138f9308c63e32127cd6f08be3e442328f8a844f11bc22e8f9882f7) (ReplayFast.packedGroup 6 0x3cc007823501520c041ba86c10ae2090c3c9926117c502a600e80f30151007634d816301e6003c11a8119003a084c15d837528223b545458b7515aa2d841dec23f2469084e00e811902c603cc007823504261d0c18092611e8a20ac09588dd17ae1da2109c00f046a2dd49308303032e2d8200ec11902c603cc0078235003a0aec1ba8aff1daa2a2c5b98b7515aa2d8411f91c8803b003c11a801d06021b049308bea803b003c11a8a8b16e6472436088a5060620ac5b0832901d200740758fa714310466121816301e6003c11a821305760dd476a8b7316c21cfc30f91c90056226c07481190039084e0b180f3001e08d4109874306021b047a2882b11ba0bf43b4858517a9084e5b9873f23921b04450830311b22d8417e87691daa28ba0b1c0f302c605e63c98b2882c73d6c079800f046a2cac34a861f2392226c45088d9107a2c2c3a18a7702c60ddc5038ed51f622c6c1e983051bea1e740c5818f0a124eec593416396161d0c3b485910b0a2c8c5c88b2481e73474079817904260de41ba8371077a128c9e283d3283a0f2400782350846058c44d883d0f26287c9848b6528720e74147890089470ef41ba8371283a1e4c2518ad6877b0dc40c3800f046a0de41ba837105ca507421181630e161dec367924f101627dc11f8a168427084c1de8371278a0f4ca0e83c9001e08d4211816311361e4c41e8b11163a37a41bb839d141a0a3ca1c8900877b084c1b8800f046a50742118163114a20543c98acf163a01dc15e801b1ecd0bde9578b1084270dc417283bc830f0f249e2906b0f0615820bcc0f3001e05e40c382350f260bdc1098f5b172d0bde3c986c123920c0498488a5077e0f844158bff065203ac50f4187830e173c39c800f046a45ac2118163114a20ac19480e90a96062688693ac830f003c11a81871eb6108c3258cef114a46945bf41878d8247241818301114a20ac19480eb01e20bdc76a8a1a82f303cc00781790f26061c0c48b5104861a8c82d941104220f848018ed7159e310c58e41898f262c443a182352392228446c87690e721e4c3d689330b3a146c3aa8a0d044a50e43be83c920ca095a0c3cb110e861d7c59992f7129905e60c38179001e08d42118163114223640c487690b0a3d6c5c88b40831317ac0958b0e82f3003c11a842302f2058c45188a110f2236429b87690e862c320c3c00f046a06242e787390e7e472445088d90ed219742c2859d22d647344b8818683131cfc00782352392228446c876902f32cc4907854881e73474079817903120dd41bc89e7239a081a0c4c0f302f2003c11a8189040e0c0429092610f262b02290c00f046a03cc0bc8189040e0c04360879304862afa0c4c00f046a14ec0c483010e863d14930882b11ba2e443b491cd13e1062600782350a760c04190800f0b9e08d441388a10c96106c8dc854b0a42011c08b8391031114ee11a8b91151e1d0400d8a97246a2294450882b11b20ca485c876901d22a242c48fa713cd05e6007823502f20dd41bc8a8d040e279c213920f0c962a3c29d88a282f3003c11a8179040e1d0c3c98aa90b2225320bcc17904273d1441388a10846192a0bcca8d084e1b343258a8911463a4c43c8179151d03ce68e8a7501e60ddc4f285c7239a12ca0c4d20f0426062413f90ea8b8f003c11a8a790f26109c53f864b241e228c53d853b90f205e2079ca750e86003c11a801b042248d4450879311b229fc3b480f31722161453d40f394f2171c8198a7d01e629ea259c79314fd0e1e39687f285fb1bb47fb4229888e3e2a0edc4270a7504669cb85090c51023607585890e8232a200eca8b01e22dba007cf5b023237fc08c801d04520e44007800b011a2b343af941d049e165c2c28337157a2d3c57b8b951776305461383750eaa076c0c783cd0346366c74a4229959a046400e800f011a3474114401d87920072114c793001625741c8941d169e2bdc61b8b9517764c241ba876911a620fc457801b1872366c312839d0d6a0f4c3718d14823304643ab8383283a28441f2808d159a003c005867907fa0f3433f879315ee08a46cd8dac8233003c0468acd0ebe04644ae8d1d001624c40c2cc2d0ed2234c41187930c190076a1c8391278a0e1ca0e83e70db6439c49e82ac801f3d6c00e800f011a439c4f78185053a0e446ba92a90036029e39c87550a361a0a007c01d0ec212cc6ff84b3014e007456683910b0a165ca0e808d0ebe4c2417e800f0472128c2f98be08947108c251400f87222bb431189b30eaa26d468d87390a36028c03286630efa150c141800f20ca477a053c01d0b2e023400588371036029c53f44b3803a002c04684b307060f9485a8d75162e4aa2259c793096602348f8861b15c62f845c28b708c3712cc00e800b011a2b346ba92a90e72146c2ce8423136a13fc4fe89eb0946028c3be83e103fe20e481344b3803a1e4c046800b0b3a283200ecd1d0f26007215dc37506f2286200ec01d28220aec00e8a11011a23cc87389ef1f5e144c14e828326120dc41c8876911a6227441183230966336451880eb154512ce55f80eb0d410aee00e8a11011a23cc0058b2916a2187c50890e713de3ebc289828306e24a9a00ecd1d0f263d6c15d801d07220234a0e84b315c62f845d582391bfe0c0c2f9c6c106ea2dc2259c08d1bfe108c479930905fa)) (q (ReplayFast.packedGroup 6 0x29fc5a38b1d031e217c33c83ed07fa2d44108861f135e27641c48b28862b0dc4a0a83cb0fee1b8ca0e8dff14220de43c986a113fa27ac5278a270c3e063c181921d0cf2296204ccdff06e21d5c1f2941515f60f2c8d0809906d20c5445e4313862600843ab90590aa5125e023825688c30efca0a444b9e7217ec93d4445852211a4a114135826a4154230937b280e4dc422587cc879f3d8c107890086cf4de465a836686a309cc65a90e6867b248c056426580420c4c1329372833300540cc80f924450aee36985d9078a3ab415d42f78016023668e808d05ee0dc4850801c85ef023419e879305ed0cf69d7801c85ef47c417b408d803a0cf439c808d069717641e59098867b0074046833d04121b6470f433f8bee1c0c944433d803a02349d786d9003a023419e80871c3d0cf62ec83cb037e4f9c06b932309b50c2e9e282e584fa104215dc4a1230d069e3af8b5b0679064e10688df1fca2dac81689848227106c4b64103834e2e1a046c63f02261ce400e83cb1126175c8d881030dde4ebc7ad808d25521d540bcc2fb0f8902360c987430ed2234c44e81790de2023492587930bd105e6108924b02f1064e31f879319e22c445b28ad71bd23382089c1130db6504400e8103275e1d7c31f84391b06064c1e982bb0d0a1d0c3b488d311a2227441682e506020d2c185923524fe08d41e78a4513690c2e3af8d830ed2234c439889d181210944a692ed14690aee36d8e1f111e0cfc52241138c7e1d7c00e810300361bbc9d784391b06064c83482bb0d461a943a1876911a6227417286f1022649fc04642e5913a0844925927516450aee31f84391f2a3d2c0898423100a10941488bd083270f2c82d83f714d21a64550878f23aa143c14d41039d0a0072046cb0319b22b9200ec08d0ec6002c0468765011a081c00e82bb0baa1ce4046810306ea1d0c36c8fed03260c2c10886210f262b3c58e8a7f060a14c436c931316a22c7439c85d51fda2b3c148851d16a612cc59e88a9088e200a15dc30b011a0dc400e86d905760f249e2870b1af21e0c33542bb811a040c1ba801d03260c2c108879316662b3c58e9047084a3554148850d167a190c3c88b468207040c046820786e250720cbc6d3080e126a081c08d0eca0aec0818739003a1754467830b0f2618fc5cc8b1116ca2a4467883bd15ad040e15d801d0c7e24443c98b1115222dec078810283270dc436c82e50e15023600e808d01fe1a4c3769250811b002c00e808d0e721754467808d003a459c24b8207032e14dc0c9874311fd064e0cb8497040e14dc00e808d0baa1ce431f853b060649843c98cf114da1b6484c931303262bcc0c7835115da129c2c28fd486a31b649898af914da188435789b313420e243718071213a420c81188a911a627f433487690722111469041938f261abc28e835115da16143b48ca911a603a444e9297032514ee3c98adc892f023400e9167040e34140cb8207011a188400e944d0f262b3c53f8b1d1bd2125c298cb47031e4874290c6e31341125e24b87930baa147425988d30ed22d4c3d644b3907e22bc51184a5907645ba24bc79319ae2b3a103c01d011a1ce410386e10719081e00e8197011a1ce43578939092d02360cb808d094a148425982070f262dec14e83011b61081e00e82070a62158214ed0e7053a27ba290c4a5032e12cc290858106021e4c9a08ae88a43081c2988520840f1d7c29d82068967129473a84a50ebe51343a192f70ed249d446944a5811a0074123c3bf07c2116438f91f50b1a1e2a046c197003a1d7c25286e10792091c25985490e860c042b8879324c208d42988baf120e0b3c14789b517e24b6404687691476234c9df883f282514c618087430c424edc4be882710422284298879c8ae315843c98aa88ac30c0493082350e860f2431087930af62acc48389b48a9312cc12382070b021d7c29dce6912f912ce12384a5003a065c31086af289a1d0c1e4879316662c746f4857b09662cf2123c247094b065c15d84a50a4214dc3c98ae90ebe188c4be4537a6821e4c9844521840e0c049a0874e894b065c15d801d0f262b3c5998b1d0522268437184250c850aee00e81fb8db21c2c07d91d0832f00740cb86e103f61ce454a41fb832e007415d830b0a4207ec1f0879320b630045608ccb12fa08d481284a483f70f2400e86e10ba214d4946872507c247d40fd8b150c0914860cb82bb06160f2400e82470f2630045608bbf12c23064259c9b50eaa19aa123c01d0427091c07d906a82331b842e88fed0e4a1c8408c420380a6445a0cbc01d0426065c185820304721e4c3208cca894f2be456b8aed1e662bca251c1172221065e1098197239a2e4400d89670e86292c3b488d310461bc491e8a0101d629c2109c01b0421071e1df85d121e21c7c39283e10c0a07ec8fa939922b1065e10981c7094623bc10182390f26065c66544a391de0842109c1c704260aec185879319de3002185c91100390aee00e89110421084e25982070e861e4c5548a6d153608e42c88d62838f00742e890c5038e084455789670e8648f441588dd14821da20e3c01d0ba21b64440416387923ee48dc414589420514317872d038d046615089791306476c1ef401d8c7e002c00e40f386163fc425380a98046068200ec01d01e602a434a80ff048615c2054c01d02c6) (ReplayFast.packedGroup 6 0x6dc0fb80771bba2c12195c00b16b90bfe1e5911e84c702641b98b82843b2aac17b8b80837b2a640788b8282df03c42c84159854a17b437085d10e461ddc38f85bf04c61e3417a833d01123264169413d813224c2006c00d027a33543308ce4827b11fc23c8e6e80b309ac8ff8455004604f402c41218a2218c2070c38301c20bdc56682fe81c30e0c7d78393072209bc13b800b043a0d1c56993c102b20384358813f285a028c09040e1801609dc1c88393070608741a380e12782031c0ac8b19142a3ebc1b88121168a05bc7df801704da0bcc386416f818e07dc5ae874704b23f940de8b55119a160c5908305069a20cc3d1889702de35e43c785dd08fe183a0acc00b04ee09bc13a839107260e0c10e834727822b4c58c8a151f5e048c0938b4502b20cac0638121a262048410b432b865606ee21983c082b3002c50a812315a63ebc8448d98829b005c9f5412184121a62070c00b07260d1c569821d07060e4450a8faf04ea09bc13b81bb01c2128c0a681590bd60fec0729137077e04847358e4b1cba398c3388e3a81c33ebc56980e1018e1a6424f45eb9c0a38441588e18893f2c6450a8b45027e049c7258e5d0562398a1a3c3831f5e09bc873421d8726002c1c18faf04de08748738ad2843b0e441c187c1004242dc1f98393001628547d7827504de09dc1a3849f0376053410e434787061f04116826f139e002c1c98b5d0d2e0bfa0a6c4a3029a06ea17fc39300160bfc5ac421d9cba087473142ff84ee09d41a3838305ee3ebc1c9839104de0dc400582ff09460fcc48b82f7001e3f94616434784ee2cb217fcfaf04b2002c1a385eb159a283c58990e715a206ec0a681670ed2234441682fe868f45ec5ac42ff869a0d1c17f830507a6357458f44a399f23afc767821d1d950ace508800b09460acc09d44a38fee1f8c25147639b0638822b0c56115a50446088899a8ec30f2c4cc474f9b16430238dc82310e61c6a396c0eb03f22e7a38dc3230e364062390c2911e564302381d2df1c591bf63768ebc8da33774360c3c90c951a9600882a88d431b3c38446758446002c12b424d87920dc4126466b8c42425c20245fb87223d8a1f1c23907c517a611c912488db3bcc228441584720c0c310818b2712508c845884087c7002c58c436994060a4451543658cea47ba1b1c41521d1052e6958b6302c2052c66d4109802a0422135c45708aa02947fd426787c61152132c3830b6904ee5668028816350cc501402987061d5ca0e8a1107ca49ec1b2807f04ce09ac79c8457282a1df43bb82650bd2112404c83fd0bf627648c88d910a0a11b49f2813b06d21ffc0588029009219ac1b191a113c50d8e04c8339195a36b46bb832b1ffa3a2209dd3d106c604ec37493d88d2b008400a825686c70d8c02e468580ce0724825466b9c36382c6f9839b1c01026600580988cb72b1c5e28c2f0d920b9c0c78e9a8cab0d4c95b464ba0922da224dc225093518d636f87371fd918c62ef912681330dc4a0b80988c5f111c21046298b3618a2209d1d5279e115420985bc8c1b427476b828c8be717cc5014099889202622f9ca3702362e040498d7313e516d6870941485671b5c35490a70e6e18b42da85f281332b3430682b301322d3c1bc8dff14a918363c982b2886b1b5c35490a7086a428a2f9c6d70d52429c3d990bb2692396c36843138be618c432d42b38566431c04c8acd1875010e0218fbe856718343ab88550566148c2fa8f5b24d637dc8d78453211e438c86542b386262b3486392d901320dc458083ed0eae215484883e50bd219e46ff83fd05522764159431395f62b3431a90c70132307c622857f088e1d5c42a863508ae147439c90910cf20c4c17682e71e7d0ace5c0811b05651836863860d0132186e5668b588c1b431c5668099160230bc04c837121221fdc2f4885f0cf22f143718ac7188a50ac62345f3885a03f468145e9879650522e3c7410e7e305a2dac3110caa195c02588188b233a343254581907a1b8c3ea91128af740840dc4579959603c46064571981603c4564456195d603c4539455d83ee3bfa2a9c8e509a510ce0028d59056e38221f1c35311c50b6e16d88e88133112404c43dd94e603ac5014251831e2d3204ccf250cf237fc1b8809907924f147b186db07c63fac4ec83dc813310cc6ff800b01321db45c0811b0cf218fc1b8844b00161db45c0909102361b646c187570fee0f9479c83cd07da1b8c1fe90b51c1e2764128870f09ae0acc2128693090e46b4583444b9b06112a251c3e5207911865218c0303f22ac2225c17b10ad017602e901d027510ce1b884610cf237fc005863f06e23c9422585d50db2154c3ab83e51e7249eca0a83ed10be0ff44ec867b17960e2421980b10b6a128c80e90668aa70d4c2ae444b9e4a002c22583e51eb642d458b444b9752112a1eec2d305aa088c1ee45498ef60ffa29dc5d7022237b49fe42558472095229bc69709650d56454835484ab1a5c12a44838846120c66c43bd84720ef2298c579266112ce2858579208d129e4ec82d289374804167435786ae0a0a18ac7571b660d1204cc44900161d9404c8dff06e250541e5941d142241e418a944f0f262ccc53f867914ae084218ac3790f261a844fe89eb14761bf4513409986e250541e5927b0bba1fdc371941d1e720f9404c83150f26))) (q (q (ReplayFast.packedGroup 6 0x5440a180f502aa3f440b1821682a300cc0ae8ec1190a05442b49089099a133c7f6415582aa341a0a8c1511c0d09160a88d06806700cc786814301ea07240b3cd0702c311f478a40339b3a02dc0a180f50972116c23984711e1e341c78c827f00ce3b9400c8f09056e00cc1fa87b71e361e7c16f82f882bb0584703815d1e2905860b38d07028603d49d3415182c23c5207ac2b31e263c5423e8d071e12118c787847b1e3211bc78680071e360b7c27280a5081211442a680c91d8218240628d9d00d202bc88a8e4d00a205440f3817d048a442425a8e0701ea3c42159cf131e2a11bc78684631e1e029423d8f19220219dc0038788848b06c483d8b8a81eb06a40d680f51d1d059e0b38f14838f0c0c11c92350522498444d8371107a504c1fb408d811a08e404c92608137066c04d41b3857600420a3c42d048a270a03fc1470ae900f63818ccc803f01fc5e383e10016007c9e2803d0366299436d8b5d00fe2f1c1e48ba508221c2c566869304fa1b8c62282c121ce3124147921f0c86209c21286bd1816451456441b3a77e007a03fcacd003e257c1958c4900fe302c00f8411188a109400f803d174a1a4c94088a3114a21e4415934d14ca4ebc57f8ac9187e162c09741378dc641aa03fcc49188a01fc195801f0bca30cc5f684890db600f45d28305136e2b240c78137217e0e8c1e9828f0da104de564801f007a2e944208843104a22b435e916f14ca0a3c1c883ce821b1ce41c6407f9e06007e01e8ba5160a007c5648137038e2fb436c9167178e0c140058b5d021a311403f8c33031e006c6248621077a3aec90e410d821a01c409b81c717da1b642ea843109b504360058b5d026e071c5f6801f1592043461f803d174a080c53281b3188a1aa418941b380162d7409b81c717da459c5e38b05003e2b2401e8ba500fe30cc0c781b3003631220d9c29116862694476407f8baa01fc0d941c78656071c1e0420381d61af40fc857a838f043461f8503063a48bc2118b05003e2b2403b84c11472219c349889921d6119209bc32b0782007c2b8803d174a0c0418e922f069a0c9c5f68827114204dc0d9c911189104de20f9234821b007c01e8ba500162d741808acd188a48bc0868c0b069a2fb42e8900b14ca4d548a08c22821b06cc624800b159a3114582803d174a2d7418085cf026e080c61181c7186601fc0868bc6840748e43738c5e838f1d24288841f138904de5668c4503663124310800b245e00f45d28b5d06022c1400f8ac917da01dc0e38c3309123bb420d81371846149c4b6851101d243fa0e3c01f036604345d441b380162b34622922f007a2e945ae8301003e071c0d98bed069a080c19b8c328407007c5828ac900162d7401e8ba506022b34622922f03662fb41a685cf00ee071c5e3818f2046299490c881718461774288903707a63ec20d9c1c7178e002c5668c45245e00f45d28b5d0602007c5648203036630cc0c7836f159203ac15941b38406002c5ae801f160a00f45d2919f239a308c0d98a6486df0c9c41482a58fd63ffa101c00b159a3114917803d174a2d74180801f181615c4193882910f20a941018c33208a402c2ca41c7803e0dbc0e38bec86df002c5668c45245e00f45d28b5d0602007c564834d06de03ac8e68a6486df007c5828ac900162d7401e8ba506022b34622922f00ee0efc1938827105220443f588ed036e0a3c0c583e107710d362588c0b0ae215641938e8d1052192443c90608567402c53241b395921af4414887924b6302c28e82a527762fb40c59196803f3a1400f41378836317c2ac401f803e06cc622401f807a2e9409b8c0b160a006c6248011178e0a440058b5d0602007c5f683cb245e1564234898919e6444c9089426836704dc605801b189230fc00f8bed07961cdc36b92d5263630ca09bc3cb0e72175c8d88b05003e2fb40058b5d0bae31240088bc7026e0f4c01e8ba5187e0c046438aa1188a2024310807f18464d5c6194137807a2e941808291073a11a46438c44803f006c2ec83cb160a31240088bc7052204dc84c871f079a4ebc00f8c88826f17641e58739213101fe582829116ba0c0428e8621245e422c42088b1094a2d0a01ecf25159200f45f68137160a01dc8488bc700162d7418181b3104220a441e87eb056601fc0dc818f18660f946688dff187e07e453242b39592002c5ae80eb1bfe29920d9c137160a42445e3800b16ba0c0c04c832104720f0209bcdff21222f1c0058b5d060600f45f68ac90132299407590c1104220a441e87eb00fe063c61985e518164b4c57d8c2280ff236c0d9403d801628448488bc716ba0c0c1598c45069a2b2404c803d245e42e4410883d026e0a3c03f8d01073a062c0c783d31866172c25093bd242a1ca4398852b06dd04de1a69091178e02641c28c330dd204dc0c5915521560f4c1c1938a870b42445e3809921722084818834d0da62b240c783850d96121c97f85a8870b02648488bc71592063c85583d3217220a43f58821206220ac181834d0da61874397839314ca0e148c1938b184614bc8aa85111d46169c2aa871c872742445e3818f01d646a42248c3e85670acc1a6c09921222f1c624800b069a28441c983c1959a31121c9cb0505222d749179347252a42e21a6c6e30fed0d1e1f68f3905da0f341118ddd067b27644f741b38366) (ReplayFast.packedGroup 6 0xf2c06740db81320bdc49840d381320dc40698099001a1e4c50f40d38ee22892006c0d3001a03341b880db0ee227ca06dc3710ee2036a07ac3c90dc21744467941d100e056451581a31702046c529818f18cd036e069800d01b6245c51b40db8822034c006837101b61dc450140db8962034c00680cd06e2183476f80db22f6298403b84b1084603d4870900500ce47b401f8d9481eb002c146818910ba32ca06dc00b01a600348bd80b0801b0034329800d1166002c0698371200a033404c80db274e019c91c8015007e2e0406f80f5028e1164638842516b20dcc5d040f5801a22cc00580d306e240149d3923901be164c0668b8100ce00fc66080dc81b70034459800b01a60dc480280cd0132245c06d93c505160a3411087c104d2092c3ac80ad0bde113c29940df84c62cea06dc0991aae033c04980dd00ee035c06d923902ae05ac8798caa81bb0264597837316ed036e04c80d7247243cc65d81531af9035e5c0911881a7002c0668099003a2b3409e400d801a0dc4201877b17f1003600580d3013200341bc80cd003a45ec589400d9dbe026400580d31632033406780eb01ae046c04c8b79171a007c223800d1c59035e0668edf019e002c04c80d3163203ac5c6801f0b9e099c22380d71c5e1a5c8bd8ba081af3b7c00f80d301322e342238587019a173c0058267277239dc0a9814f1a723f9c76e40d386e60ddc76f800b168a049c00f80cd019e02642c3844701a6173c133800b01320dc420882c91aae245c95c813f165e01dc6bd40d39702046c02c8e2c819f033c1b9837700162a1a067c09915320de40058a74801b02641b891ff04d6115c22a91ef0156009409f826d069e00340a9814908e2331a066c3712141030e7d782f304da0084116822b033e0ed43bb84ee818304e406f8476816f111c55b409d804a006412b408d822a403a03dd039011a01ec601408d811a42445d7408d811a2ba41cc809b8db60f241f28f390eae0fb433c8ddd068e129a046c08d0cf21bb481c93c918060bdc5fe408da072300c0468baf212201ee17b807a811b002c5998303180203fc046807b959a2ff2028c5cd0135013e2e885d3001d012637a90de8067059c7898f1501ba3c54069809d0812013c76080f5007e019c0bb8e4d020e012470380cf016e3c4478984df00de00cc003827f1e363b9478482df01861f7c42681f503e63c1478b8f0b09f2277a027c0d31e2601ec6ce80511e1a03d402784b122c2011404883d1016e3c4420480cd087a175c175404f80f636740288f0d01ae3c4c30185dd03ee03d4060804f00aa341c78792b908123c5430c847b1e3221b47e586a30d5202ac4e491ff026a0bdc4dd40c181ae3c4c30180c1016e3c4427481eb00de05f407a82d701a60b4478d82df1e11035e06b807b1b39035e78a8f1703ee06546838f131e2a0124237846325723c3478791150305035684e8282816f3c4c78a846f016e3c3203dc0491c0e06c403d40b788c60354787407b9e263c5406d8f151e2602dc0248e070062034c20480d71e2212d426f807b0f7211ec4378f190a0e1a8c2ff93711e2d035e06a80d381a63c5206ac40b00923f748d780d70b5e035478a918f1a0e00fc21f8f130d3e037623d8f1881af3f742a691af08160124703803301ea3c5c06e8e8f01ae059c25884c50986131c01f8f131b3a019c01881af016e463c03d843f0f6a35443e9813302a103762058fdd01ba15cc2d9804902ce463c01f843a81bb3f742a691af09e6102c02484c50986131c7898d9d016e138c07c8e4d02ce03748c7803f1aa210fa07cc0690092381c01980f5019e07d40ae87de81af46bc20584f31fba47e431985730a0246dc21c87790d3a469a066c4b1096a10ec0228d9c8093012404ecf0d00a33c542378f1280933c4c0248f0f08c63c52024c0491e2a058c07a809d01aa341c03380f902e639340288f12813b10240248163013a03d401080cd1b3a417c2b380d51a0e019c7f3842b0c3210fc098937081ab058478940cd8812035472680d71d1e07b40668f15013a17f40198107025a1f4c3f881fd1d823f9c683819588fa3c4a0b3c1671e25058e850809c82bb0b5c056415589fa02b204ecf131e2a027406dc46f1e19027678a809d01a70554787409d809205746429073081210ec25881631d1e036c07c8021019a036406a8e4d013a18ac69a93370e9a4b6478a409d83da102401991af08aa114c9b89103013a3c442a680ab09ba3c5c06985a10fa21f74430819509220e64156926281f3002c55640db82ba03d40e180f9274e341c06d82011e3211fc78940db81ea03e49d3815d009241cc06d864d0511036e06d80d9009241cc204843b0dba321499b86570cee375c22a41c382ba01248398409086a10ea0b1c15d009241cc06b8767081210ec36e81630bb2070c6a890c882c70124839840908761b74005865882bb3c4c78a815d1e1e058c0288e4c820f15342a8845109f23c5a028c05101ea11bc23d847d1e1a3c64683853f0a8209fc00386851fce3b947848f1b020e3b0406184e505be18240f387a91b3a458425884c702fa01bc78841639e2a3c4c07a846f08fa3c34683853f0a8205cc342415d9e2a05562318f1282a3034c726403380663c4a020c11b022e036c2a140338066050c95c803302ba3b041228e07211201040e685691a0e)) (q (ReplayFast.packedGroup 6 0xcae51b8b2f17ba218c5d6431999d63ac42338eaa862709f4386431186220c248e682f486230bd41848acd17e600bc17b430986120bdc56682f8861337fc17a42f98b2e436217ac2f525520bdc3fe85cf0eae0fb489d905685eb2b3487e42eba18207f2174c0210202036419a418390fe060c2d1856c8097012c5a542d79d023df40ba8e3681bb066c06e42d18856144a166d235001608e401442bb959a28a481c8a2b0f2607f400582f706fa04ea159c5990b2601ea156c8ef002105860b08ce885471a5c241429f9d22068a14bc2f520d50a563a9869080c30f2c0304293841a1baa146c3d10d19069e0d38638851735c4206428984f62c22135c3091b0509a62c98a5684cf03c4286818f1eca3c1c339426381d646a212bd3c926260b240328d78849b1aa4208424599de01ea11ec1e920722d520f4cacd169e08f417b909103d108f63898b4f10be0bda0f4c1fd16a21cfc83c80990c3e07a43fb86e301362b3c33c8211246622c446a889f0ed2117433441e98c3e41e4978889b114e19e43fb82110dc61ad4147929303fa026c1488ace80eb0fa418891fb22a63a92039c489031e2e7c33990c103d2209c4108829115a40c441e87eb1f6a16a448f81b70e2e145c28c8293052a01d403986b309e21ef201bc2390c420c0c14890b91a0233cc4138821006e2044456883d11da379c35a86b9222602d40d784b705d213ac0f7909e845f0a4404c90c10e42160441041cd839a0162050ca45059a1de4050940e845b3ef4918422ba466495c9c2422187924232084c0231b9219ec26b85d50211080611a800e83fb2b345dd820103fa2f0417b822d144e088487d85850baa2ecc11e92048443002c5dd8b1d03fa2f0417b869b0456088456e422d83fa2f042ce800b17760bdc34d8b1d0456026c56e422b81321bc4469885f0ed21cfc5de4221977607f45e0809b05ed07f65dd876d03f908061009039178108065dd8bab0846002c17b80991e4a2a6c007809b15ba3b5c0c48077070636f20fed03905ee2f020fac51d0b92170c26286be83db13b455b41eb94062b4c0778aea83cf02646ab41cd81320dcc5cd41c3969a2aec35e8b92836340ec143419595a62bc40ca8ada811b023456d419586020dcc0938323104220a441687a32082267c0b64183a64e40520b5c0770405048651b86af14a6051c28881211f5a1b8c443934b0fee28920b3c329064e02641808a2482c7026417b416181be32fa0aed3d7215105661968cc50dba1d84218864f0a964a7c0204029959a283c01490391429055e33c82f682a717442d6402985ee18fc3c98a0d06fa00a20a8d09105ed053e28184c124da33620a4c447184904f609e859d0c6d051e3b78a66828b294c2c98bfa827b27cc2c98ab082730c0429841359d8a368c0d88e0a82631b5c37e412d8c22254438541158b0e2ada083ca3727be27ca082c223196d037e566802d8db200b42e5928d0e4a357a046c3e3174101563bb8725077500b601684a1093a023402a892f24e6037c3bb83a90d46041439992010c79041601684a10db2120449740df805a12842e586d9011a24bc3bf872525fa0eda046c5b9125d015636c808d005a128465b8231045e24bc93986d90e0e1e1c3c083b70eee1cca016c6d9005a172c3bf83ab22c6147439483a90cf900b636c83a70e46461c39c873b22c6067408f808d213a0ec42e586d90b3e12c414b84d10146031c041870b0e1e001c06f86af0546009c2008105020e01540168c7508ce31ca02acc5b18a2314c62c8c5700de137c02a87ba820f1e9c3d788510f3e124c6458903192d04166278c8108ce31fa06fc739054e009421f408d8db20f0c082808d05aa0b3c044893f0e15023604686d90b960f0c3bf810501be0b0c1d340df8e4a0f0c36c82d31ad602244d4870a811b04141e186d90b9616e424c808d0efe0f0c39292c10776277c04480de811b041424e84990b72172c1e186d90042005418c895b0776277c04482d5025200542e592490119041608285cb07861b6475685bc820b051449740df87861b6416982d502520a7c72d40dd892a0eea02cc059282201644af814300b20dc49e283e71ec650741e480990db6301412082ad05a6031c70f405986e2507400580590286041408a801b020e08445ac869301322c641b8937701ba08340678a5701be2e442e78b45027e049c096801f04ce111c07d8e5720d2342a096c2150dee448206ec09900162c64590830500364ddc08a8b59042218841b885490269016608a800b16aa04b45ac801b0422188404c81050d262c641b88599283a2c849bb830500b2033c52b80df02621dec06e813587fa04ce1e98edb0bcd03763be877b003e050c34988350552037418287470c421c2c37185e721060cec1aa40dd8286033c04c80dd1aad04c606783710286507400580991aae0ffc1fb805b20d2037606e867f00ee140c6d540598016006c1b8814316aa04b4a0e93770b32007c04c8b1907961f141fb8b45027e41a4093844700b2395a096c6a3020904563548104820f164c2c380df17222d12082c09906e23d5c164803501921c3c082899081f30264126400d81a6003476f80f906e60ddc0058b5481f3026452d91f100162832069cf5701323b7c005917b01b60dc42088d57283a2db48758ba717420f8c58c80d3003e4b2c34b823f038e) (q (ReplayFast.packedGroup 6 0x27548bb801b13c1019e1e5800b0e6e019a073c00b077e0f842db89371356039c49289cb22fa1e2c14992d681cf255c0358069000250144ce80f11bb2276a060d0391399019e00092d4803b1e4c005801d047a058c11c82f70fee0f9483c86f111a6030433c885f061242441c181fd006642d4181806724c248149ca4067954227aa00ec1a9003a1e4c005823d0472026483c86f111a603043ab806701ce0ca441388a1246a47241f2844d20b630f2073c793001608f407480f100f64654188406780ce1e4c005823d047206a400e907901320abc31f841b275a1b34111929303f9019e0d4801d0f26002c11e8239013241e437888d301820abc033841b0d9a05bc0fe807b0e72123a060d07901321da467687112485019e0d4800f001608f400e9079013209143fd851b0621018681c892c807f2ac46078b3a8077507401ac01b006701640a18fcb006a1aa4351803b00c2019c01f8339018242841e583f701ce2a941a18f511a4a0d641ae836100660a0c3d08f3704460d9a073c3cb07ee224c073805b1bbe06241ab82f0818300fc0a180350182039c3518b170efa242a073c143027503060a180591f9600d434986a300760184033803f0d5203043b180e7022224b409e83430a4a45540a28df3031e2f145d882691791044602c8e2081cf01642ce8e20818300ec01a86a30d521a4c7e5805902862e0434090c315561cfc2ce876911a6227491a8235050632d41a8936313c500fe0a180591f9600d401d806100ce1aa4060803f0e720874637403f828601647e5803500760184033803e8183050c02c8fcb006a00ec03080672142045401fc3430d461aa401f40678d461aa403380c107e2039c850888f03a2044408ac7391b063252088c6a901820fc4351811d0db21b6c08887c3004a443428289b508a904460c4826b1a11039e0a6811b0f864de402d832b092d030635186a907ee4f141e5814d092e0a0c13682f31df5019e351806707ca0fdc85a899109aa039c58b813a80cf1ce408d90a1154a3252030c03b006a1a8c3548fcb0286363c1ff8f63241a0ff41e58061029a125c0b2828280c301640a1815b007e0d741ac83610506017404e86c70ac6146c30a8d831da100fe060813e807700d435186a91f9601640a1827f257227bc03080671b1e0ffc906854907fa0f2c1e99069007e003c08a803b026a33dc0a0937703162b7c1ee867280771b9401d93e90f061c2a01fc3cb007e1b9401d93e90f06268201fd2b9022200fc26b838908161782088d2b90251019e0a192b90192072403388c90251019e01a827f02864ae44f780c900ce005c155801903923f9c0308fcb0d52016413c84a90222003c08a814115a62b9c58083dd084638720a0c0591b5a06ec0759360822b2b2c53982d9153d044695c89ef0352428408881a680c3050c02c8fcb006a09fc95c89ef04f202ac05282a90392019c9d38553002a018408a81a9214204446c18fe8822b07dc0528067002a4ae42a99191033e04544d381d91b82050208ac0190ef602e4256818080c302944f783ff00c20a640078cf7136a04549c18a7283034ae401f8dc113de05040d490a103c2069a0a0c00f04e900d67ab80350b6a0b2201ac143028223ec01a41418286097414240cf8b96233a02cc0cf06e60ddc8638058819f431c0a083790286034c06786a3003d033e86380ce82bf1b6c70f40cf8286034c354814302820de404c83711742187c0af90a1019e03ac04c8ba101a61a4c1b881870301057e0a1865d01a605041bc80991742187c34981cd0b32090406783cb0496057c07784851706016c5bb424b86e2197406983cb01322e8430f869304961b6c60282350dde00ac5b64241828605041bc809906e206a4075824b07924f147b186db106a3fac60289d904820b4c87c870a849702645d080d30d260dc40c0c08d005650745b6414186e23f2c0a180d300b21aa406d40fd8052430415d40a785d608f2040c95f008b224c04080450eaa0f2461485f507d6370c10792d6808b02043aa83c90a361ce40a0849b1422029c12587550016146c39c82d1008a359c3f7829a808b10ac168875500161ce49eb804511c203f40c0424b82820f2416941418dc21d540058a110a361ce43bc86df20ca3bdc2a140818eaa0f2428d87390282092c34186db136a0204169424b82820f243aa851b185217d42fc824b07d602b40408dd30ef241920a0c3c91a6e2e443aa800b1422146c39c814125ae30a41f082172322031c2fa88091a7e02a41448d190caa102421742898eaa06841d98023065e4f6433740a99b3e02a41dc414194220d341e48d370eaa002c28d87390d060a2412d8ef7069e0b3c13e8140869f1ce43aa83c91a6e0d3428d868304b61de417d434d879234dc5c887550016146c39c941d0d063d8c10b80c70d824e3c36f84fe86571b6c3258f6284a3094459040d9822e036423b42f18eba1ce41fc891884eb0cac55340538f2608f2024c0530eaa36bc02487011b8508ce17b82f0834f00e46e081a71fd104466ef92bb0466044212ec27921c209d41fb83e504f23d5c1a78017069a09d412e83fe869f0d3413a868e869b09e48704347a2a6419466e8544867714247ec4337880a1c5c0ed42b394aa01ec5ca8c270566489219ac439087e0114722432f8042005480e8d3a865b115422b8025065d) (ReplayFast.packedGroup 6 0x280a023c00b22ce2e02020c0bd008e03a402080e701164572073c00b017a0f2402086e1008e201c5c04041808e02f456682350036002c01480411136229441e882b01ce0aec85c8371278a42841e989f3170242fc085864681cf0104452882b008e02f411a800b0052039c5c0810d058a4a4c51282071e89039e020889b206228dc02380e9017a006c53385d3041a45741cb92dd0596062c5299145239e290a023c235001600a40238041114a20ac0b34047808e0aec05e83c91a6e290c2e88acd14c208d400d8a6701be245c4d08a530d261b8c286817f1b0e121c20d90dc808f02f400d8a67159a29843108235001600a484b802a80832b34530801b14ce08d4686841b017a002c51b87511486173c08980470326010205ec01b14ce2b345308621046a002c0148a03017a0aec1b4830301ce059c4c4802b104e1a4c40888ad122e23b48b784b7146d039e05e82bb14062b3453085fd0036299c0058029121e3a1403689f2817b002c566801b14ce29843108235017a03a47428b8122ce28dc08381131dda46840a340bd801600a45669091144a0c0404e801b02c2280c5308a671312106c5098423146d01b6000806d077901be15d81c700db00dc035c693001901a61e487370dbe426c52988870036447c0868147148614340e04055a1724a54915404d94060da49a28750803b2cbc543807715a500260808d3d1bde009a000c00900d601b40008acd003a015407f806f00d2258c02687430ed21e4c188800b137e252c7498d0112e901be004805501fe0074035806d05ee03cc04c800b0fee49ec1088d0112f61e4c1df858d138d0156004815700122b340348054803b01bc5668009003a0bdc4b18743009a08d400080ff0ed21e4c1888111137d01be5668009003a0bdc02ac9630e8601340008d1d0ed21e4c4df82fd0b0a268a00ec235003a01ac037806d226a01a402a89430fee49ec33c86e30bba08444d6934680d32b3400e806b00de01b44d887f724f619e442f86e30bba274425e8625135a1aea02ac235226a08e41c1803b142237fc47b404d8012258c1ba800b1295007600e800920f20264000885f15f60c4467a84bc803b002417b8acd00121e4c05c89be8003234c5668055001620fc02687390bca172400e812900024a3200ec83f00120bdc05e84490039013641f87e7009a01a400482f7107e22bc8bb8679022901a60a88008809b01ac037806900da252c094899501be276c48e85cd033600049468c6111ce039c3928c7d18f613d413889c1009a0f7c1618a4480ab234c442800900d601bc005811d0232424417b805513610476469883f110a22bc0058009023a050409e82f6828301ac03689b1025227448b389811f6a1c5c914413d915e20fc8bb909102290476469800b023a08d4411867900120bdc4b18ecd129504764578885107e002408e812922ee055c08a41298b76252a08cc885107e01ac0378119027a25dc094413d910a20fc4b78977023104760048151077e0024035806f136245a44ca805b023a003a09ac41902c104a68b48972823301ac037894122d2250a08ac21112ee25ea05ec63f01320024035806900da05444958977124e0f641bf9135017a19d46d192a31d290446027914081e748d48d591768183177c7d685110e8a111c2bf855a80cf24442074055a2d22652004d03900122b344ea4009822a00244f0806722ee22d402a893b079204f4086899c80ab04a409a4009826a03044928055127601ac034806d063a000407983bf12fe25dc4218845102221a43f588ed13b627544ce811121020022079c055127603cc060892500ce01ac03780690efe426c2e789b911062672079c06900da1cec3b987390eee1cdc4ab899d13aa04f440988ec80ab0304492806700d201b41e48ab50daa267409e8845028225fc08c82a101e6426c39d805518c6255c0ce811f01e231aa079c98b124a01ac0378069137245a444687ed13b6255c07982c10c3a18b411a89d5084e3bb20a0c3c900d601b44bb83a10746255c1e98305072a25aa09ec0c1124a019c035806f00d21fac44589db22d2255c4dc873b213504a6034806d11810306742806780d601bc0348067207226e40948913018226748b4888d0fda04f44bf800b07c2255c4ed9075124904f6037806b00ce40e44dc80c1133a45a4446884712ee04d600589568183019c81c8129122626e4035806f00d223ac4ab8001136e249406081b51f1e1f942889031107a26ac2d489770eaa17748fa897e818303040339039137204a448988eb000226dc39c806b00de01b40fb81350b563eb42d48509135617743008755010230a43c681a327c63a7a09ad0390252244c4758957111a211c4bb8ed312fd04a60608067207226e40058957000204d44ce812903f204f2094c067018240e44dc800b12ae04d44ce800100d601a409489ab0a22177c947813d936e249209ac0ef0b1e265a094c00b00b203040339039137200044ab80690e7226dc040892504061cb44b5848f12fd047600089b6822b002c00040e783361734035806f00da4a3463d8c7d0abe1c2a033c06b00d2002c060903912ae039c4bf89771086211440888690fd6019c49289db036e00044ce80e91cf6044439c85c91fda24ea088c41b00de01a403688ed13aa3ae4218898a80cf002c4ab80e712fe25dc42188ad00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x83c70f40198dee0cfc0564017817230ea006c1a3034200540544003959a2984006801b14ce002c01480410162000c8d0919301d2106c9a981668007006c5338acd14c218840018a5b002e002c01481470242006452640418036299c5668a610c42000c52d8017001a002c01485e5008a048452640198036003402289b50032280c5668a610036299c00b800d0006002c0148071020e015c2eb8209057610549f3401980162b3400d800d008a02c4501851b14ce29843108017146e00a43e38eed051e0da420d83bf12120f84478919500fa150a00bc00d0baa1ce44678a030036299c005802900b61b648b383cb057627cc00b8a61016208fc00c9234802f17540ac400d801600a400b8b81008e003443d882b0082059a006c00314b6010c005801702362e0400684871486471c52689b51fea294c97a90450836182c30382191bf1011e0018a5b0016005c5c08a430052011c11a8167105221e48e38a4d00861b840068487136a02241d384d314a6106c97a40478086002c00b8b811486000c52d802921ce27bc432829d01120dc415d89b51ec22932021c00b002e046c5c08003159a112a00bc00d1486000c00d8a67001600a41e580171406004415d8303008628dc0a385cd190e29840588427088a01344c4818b23b1010e00b801b14ce000c00882bb001600a450183cb0bb21b649248a61038e00663498bf90d2e007a00bc00d0036005c9c38a09028d005e53083cb001a121c0018a4314b6006c00580290db6005c45188a510f220ac00c828f24ce399451b8147046a15dc96a80dd05761f2c1b690b88033298400b889b114e006c5338137268d005e00684871486006c533866b146e17640458e5302d21362006c0031486006c533800d002e0a3c02180190dde298448a916f146e22c444c866a8087002c5c080470006296c00b828f001a290c00d8a67001600a48b788b1104a226443a81670cd6471c11a8a37149a27bc04489b48033000c52d801b14ce28249c38a53263628da00bc00d11fa003412d800d148629841e486db05a6006c533800b00522844a088a25003e0c043a3895506e23d8c84b80c7214a26d42858a4c801b000c5218a5b0036299c005802914060034038801706d20ad40088b81020e059c4148879238e29344da89b301be1b6456689090212068200bc00b0082002c014801b14ce006415d8303002e010c00cc0190036299c0058029000600445c0811b1c06059c41388ad22de04d453040198036299c0058029000608d400c80111702059c41388ad22de011e5668a60803308d400c8043801600a415d83030036299c389801f0c4a1ae445888b7104a211c0b3832122262e041b883d3216a321a00cc00b00520aec18182350036299c00bca6122de22c445b8825108e059c190911317020dc41e993f6801b280c00d8a67001600a4006823500320da43e3801714c1006600d800b0006004406b804325ad005e00d8a67057a203445386b90c4a1c4c00f400d801600a450180030036299c006801106d2005c3e3876114c1005e00d8a67001a290c0058a37002e011c00c84ad0b9a321c53080b11d0d006600d8a670006004451b82bb0796280c00580290032368404880a509561734911818b088a321c53040478036000c0238a6700220da400580411b25011e00886a5055602ac48d40178036299c001800d00220da400580171b2e36a40588e990555005e00d8a67000600340088369002e3bac0058041959a02c200bc0110d4a0aac0519264801b280c00d8a6700162e0408d80d7001a0da400b85f3012a029400c84a91c060ac470a40178016046c5c08017099613240208e3f01610106634928c801b002c06b8b81140600a40068017098e010487781668083002c5f380b0802f002c08d8b810006360c719400d8016046c5c0801b0be6025405180a5002e006415384a91c19000e00d800b0082000c74280b9028e00345018107008e2e0408d85f301ae028c05280950956005c70a8e03054e0ac47064047959a002c00d80031d0a02e42e78047001a041c0a38a370082299c53080b10c423bb46cb9277022500365e7800c808f12b401280230032147c221400d800202e45298003146e3a144f9801b14ce002c014890f14862e040068a6101f201cc15d8069104a0182006c0b914a6290c2868e8500162e040018a3713e617f400d8a670052188421381db0662011c43d8693057620ac006806184424edc5124003800201042fe801b14ce002c014890f00060f2c7298a0300d62984030820b00dd01ae17f800280c3002c014801b0082000c7298a670162082c0b382bb06d22084181883d20260e72001c5d1008217f400d8a67001600a44f9800300c20aec1df911f14c201ac15786e10b5a34dc08d8dd304420b3c6368071144a0a3c180806d06460dc407a406d904e20a445687eb268e06dc0dc82df03ca02fa035c01b14ce018415d83bf223e2984001800b0052280c0588167104e228420f82cc80c302e400585d1000601ac5018061005227cc00d8a6714a6063ca1182a5108901864f9801b14ce002c0148a430172294c0c79423108221d4822914100c101ae00185d100161b84781811b01720e644f98a53031e3fb40d18c66808f14346c3806b2021000e4f985fd0036299c0058029121e03a45c0800314c2011c15d806d1e06) (ReplayFast.packedGroup 6 0x36c01686930032507401d8029057602ec0178f3907ca19e41f688d307ee0ff441189d921720e2410040bb801600a4a0e82bb0606036c00c82f712ba27b4528818f014e1da46b18ca911a608d455587e7107e003c39c83a3073e175446783d313fe0ff415a89d6814f28f46e5923921f9020e00c800b0ef61b6c36786d90e0a003c0c48ed70fee08d404e831305ee12b4a0e803b0106036c6e08a3281070bdc4ae869300160e2ca1c89b5021500b6005802d072250740418dff0086029c3c287730ef61b642a4815d17123f9c05d829a814f00b4041839125fa010a041c02d0106022e1e486db0115020e0168083012f1de43be808ba872387a041c02d0032002c04187890e521c2c36c800f03121a542a1879881070e44a0e927b0086002c37687830df235e43829439041e0194065877724ee28fc08f808309a22b6429f856b0d4e198a041c00b063612ba016c0e90d26006400580db0236020c93d82f712ba027c053802d21fa1da446988d1104621f407e808b006a27a404b40a785ee002c00c905112ba046c39c835301b603a44da93b908aa43f43b488d311a21f9c411887d01fa37540458b1316922cfc58f8a8116ae173c8b5812720a6111c82f80d0813f459ca0e809784fa003a045c0fd1baa029c5898b49202a2cfa041c00b06a6020c9d393711af21c2c14d86d92151020e005811b003200b4950805d8b9e3aca016c0a50016046c39c814d0032020424b800f1222016c06c8083071100660058acd012e006402e8739005a1bb43c087870de635e404591a1147e22f2045c3911a2d00b604b85f50622025c04585f5159a1fdc17b8a5d003200b405c800b0f26027c11a89a1001d022e34986a101fd017600c805d001e08d468e80b9012e17d40168acd0016022c3c386f306221e4c11e81fd0b8e358c6bc83711a2e036a045cacd00320174007800b046a347405c80970bea00b43fb82f714ba1a1c084405d8172006404b85f5005a2b34005805d0fee0bdc3c9823d172a07f403d8abd182a0dd44b0405d82021ddc04b86d900322b34016891101ba17d450284b101721e046bc87870de63f04057913300ba0e44020405d80160c4408d80f300ba383c6f88e231c6a0d6c71682e303e613843c9808a8203025c00c800b0bea0c4405c87a5134235e43c383fb041e046c0798c7681bb1b641e489a11af21bec01cd1db20fe511a00cc3cb0016242c04b85f7007208246c283f7003200b417b8acd0bea006c18880ff020229743b488d3104602e4550878b0e3e1e9408385f70bea115c28791a106f500e6005802d0796242c17b8acd021a025c2fa801b062203fc0808a5d0ed2234c41185f7017203943c38785134203740749071234200e41bd870b0ee611b2086c0970bea006c18880ff02022b3400583cb12160bdc52e876911a6208c2fb85cd005a02e408880e5021a3612088c3cb0b9a025c2fb82091b0a2a8436d8cff0f150436720810781d20372080cacd00164ebc06d4097803649ec17b802d159a02e400580ff012e1e4c11e8b950bca0dd408082451579040636d83c90b9a33fc3c6885507ce057c42c828c812f49ec0168101020e062c07f82f7159a02e4005879303d22e5457b8c3903fa4a2c1ba87432846025c42086e311aa437c1888768820f17342df8cfb0b821ca429484f70f1a1bfc2544101a4f600b400582f7159a03fc05c8101001e08d404e8695033e041c3bc8e5f24162974085c31102131e4c04fc1e9172a027c0fe41018b96041c2908100820f002c93d82f7159a03fc05c85010f360c443c981e9157a2e5403d837512f90406945927b005a0bdc56680b90016062c3c98097986e2bdc61c81fd1bd21f22016cacd01720efc1f080970212004408088f10f1e0bbc8bc802d001d040604b8109121202e400889370622041c56683bf12160bdc52e800b0b6203e406d876911a6208c1a3810082130f841df80b903fd041e1f083bf0172041a04bc3e1077e02e404b810783fe03fa04bc3e1277e0efc4858937159a02e400585e501b60bdc04b8a5d0ed2234c41181018f2608f452a807b269a2e5207cc391283903d61c88256808f016402340f38f2607a465c807a81cf2bec21b40dd8f26029a069c07b25a607f2068cd7b035a38e2063c745183900c67948f9d1bca3d2c75b8fa91dc63e8471b80b300620b8410f81f101a2199a05fc45523aa008c2e240bd8b2e162c5fd40b1981a007c3128bd3181a48a45fd40a9800208ba04fc3751ac500ce05583e70df64ca2017d09120f20264005867910be026c01783110ed21c543a0873f21ea2bbc6108acd26820d7a017c7f707ca2a846ff8793001649ec2f8823d159a424404d8679005e41e41c1803314aa29644f583bd13f900be3c981fd20f2026401782bb013e02a43b4873f06fa217c5da40a98f2607f41be82f4813f1d042c48768805f1e4c01781fc80971e4c0fe40378e72089402584970a8d00363aa83bf12120f8449b801107d606847e4800c8003000401b40958002027a048c00111ad022e000817c811300043cb407d97de2b9c1488bac80e73dc4693846b05ad01be3a2825480db4b2c036842317b501b668692cb186101ae02c832480d31bec384406180b2015e57f8002809b03bc38d404781a6000c1ba800b0051011661a8acb17924e8c61240439a2e264470f404187fa)) (q (ReplayFast.packedGroup 6 0x11c99940c1967204bc11a8877139e228466c8c1e810b1d543a58bd90ea6007c39381310dda1b3c60f86c5090e3922039c0310e961d4c00f801d0eae1d5439e8727085201cc0428bf7171a0c04053924d0c3e189460f81311849029e5ec841b084e023e74e8c1e810b01cc3a58753003e00743ab873d010a2e0c5cd8b9316ee177c317408580e61d2c3a9801f010a023c05380bb85462f72053c74b0ea6007c047861f010a00c41808cc2811f1d2c04780a1959a301a047c74b011e027e5668c2e811f0214018830100e61d2c3aa84290ea6007c39e87270bbe023c04f86ed0d9e1b1424380c0813f1b24043913c811f1d2c01880850bbe0c0403987550ea6007c00e873d0262330c3128bef02921082042c03100e61d2c3aa84290ea6007c00e873d0e4e01ec5f280850c3e189461d813118810216180924d0836109c74e8c3a80e71d2c3aa80310ea6007c00e87570e7a01cc566808f010a01ec61d85371881023e214808f17ed02163a58753003e01cc5668087010a1d5c5c18ba10a6e2e9a043c61f0c4a311a042c03106022b343a5875508521d4c00f935b10f2330c5fd8cc9185d01ce09880730da61d2c3aa842900621d4c00f801d0eae1cf439386ed13ea1b147d78487279e023c22380871e463e7c5cd80851875023e5c68c1f060232ba043c4470182410c7918c2f1726021633284251b0101ce018874b0ea6007c3ab875500f62fdc5c18bfb180e0c0430f8cc280a71c9c394854f0f0245fa018c74b0016186c005874b0eaa1d4c029803111de2c82018c00b0e7a1d2c3aa87530eae0074029801f0c3e2cec5a2850b163208f418288ab249a221c018894680a7007c59d8b45006f14dc10840318db21d543a5800b168a1c9c376854f0d8a2a145a6402392222e9a00ec74b0eaa4b6200ac3e1002a0efc5ff401587c20efc01880b9041a085400a91f50f160fac0aa40158062083481c800f0172006c8488e93042a000c1df800b0e521cac302859b03420054011808f095a00dc5c080d7003a34fc22081cf165e2ddc5ec935517a50076007800b08ea00740f6857d26aa06545bb8077153100de05c86288063006c01b804900a600c41f091f505261e2a029c01b006e01241f083bf00163fac8c8905b00a647d43c588cb0bca16dca02909112122b3406187050361014e1f0905b0092002c394872b0c0a2b3427f84570b921a2c14d40498102003201bd039001e0f8400d800b006e00347c486ef02362e042ed8635089500de005813b20721bbc09f800f0006074c1f083990016464410b811b170202bc0a58df11c2e07cc16e83db10964392018c9cb1e61003e566800e805f173c66f91b880331aa407a400f806200bc00783cb0032002c01b80490022014c69482f704661e4c11e8c27172a07f403d890d14a9014e005803700a6012400c802f05ee00c40078011129e03fc39c85d7136e1efc06d807301061e4c042813f26fa43cc5e189b4810b309c5ca89bb18722f7c57b8a550912366c72c8f471e5e04943828f49012a3d02041c00b063612b2039c04901fe00c401782f70032002c39e87550ea60c443c98769047a309c5ca8c39182a30dc68788d080a7006400783cb006200dc02480110bb2013c6bc8ca72131013e1e58209202e021c94c81be8093003c02985d9079643c438f86d31f8a00c400c804f07c203941048048809f003c02985d9079643c438f86d31f8a00c400c80490412021c02740498092101c0cb838e80a700dc029800b006200bc17b800f00321e4c11e8c27172a0ab49d7834503fa372c52a8739121a01ea029c031005e0bdc00783cb00161c7c3aa805301b61e4c11e8a55182a0ab48d885d701a5014e9d7800e806f003c029803701ca003a01bc00f006e014e104815e806f338c01b404f8796012e0f193e6806f003c1e580191b0a0ffc04280cb04f60282018ce85001d00be792800e8053403c19a400f801e00a4208400f8052003c01783bf07c200c41fd402f801e00a4017870d21c21632017c00f005200bc018c0fb0e1900be0178615001d00be014800f005e24d417b8f5b0032002c3bc877d0b9e1744027830f17e63b5c68e90eb013a1a540828709095a06943cc812d0b1a4ec4018400f805e0bdc7ad80290ebe002c596804b00a6093c17c85970eaa146c11e8b95006e0dd400787fb1cda2b646e380e9024644dc0b9807280a7012c0148b2d005e0bdc0058793047a2e541ba83911ef9012e0148f5b165a00bc17b800b12ba036c6e58184805f00a4132402d8d861bdc1f08ce680531a8c349802d010600a41c58dff0ebe0bdc017824f05f2463c4da877d287100be1c8941d0096002c00c82f712ba014c01991290722010c1e983750ed2358c4688235105a241412c870b0df20e02014c083005a1a4c00c800b01b600bc1c1827d05ee003c4ae80a70ed2234c41f887301762c4c5a48a810052384c59a8739013e175446783ef163e2b44182818f07462d0c14783af042102ee00580db05ee25743b488d31046003c05d80d901a228a206cc00f05ee002c06d801922ce091c0798793056503465b386bd153902ee457883f10460bdc4ae800b01b600643af83032182087439c85d5119e0fbc05d80eb152629bc5618ab912222b141488b430c4a1c642d186b8817728844f68a5113fe063c5a183a314be0a3c1d7402f8016) (ReplayFast.packedGroup 6 0x1c8d840bd800e4f8a05dc00703a902c60038ef4814f001c82c40a1800e1cca02cc047001e002c02c803f179a40fc543409f8e921f82036c0db00d901fe003877e80db0164001406b80160162033c0071f8d011e81c800f00d6001c023806d07a208d45668c2f0db60b54038806717ba108c20886a3003e053c1a08c2a80d7001c5668c2f00da002c5a680470682224c6158bfb017a01ac046406d800e01fc5c9809f00162d345668c2f15ea08e40339091177242e4413831510be2284036407f813e002c5a68acd185e2bd411c8f45104e21a4450830100fe30ac0338bdd0846140c66c8cf30976007c4948c34813f002c0238059011901fe003800b169a01fc5dc8303008e174c5668c2f15ea08e40338bdd0846027c67986cd1ee630d204fc0cd008d01fe0238007078a174c4b44067800e0d2c023d039001e011a030c00702a5011e0308a11008d018602390911772027c030801f15ea002c5a68047013208e485c882711424b2a030c85f008f2b34033903900fe003c55d8b93185e2fec18080f1008e30ac0308af5017a109459b812f16720dc443d82351ec61fb42ae89ee80c303c411c8327104e20a44508879017a109418f8b36808f40e455d8bfb17260c04023806115ea08e4047c42502dd018681c8abb01e22e4c00583c90db601849db88271052228443c833717ba24444d08cb11869011e55d8bfb01e2002c3498697084a007c1218c3513122bd457f8145008d01fe0078007159a019c81c8c2f00fe0f2436d91bb207230ac36d83c901024c4c02d8c130176007a03fc07f20722bd411c8b9306022e44609808f239a000a047cb93001601640e188271042228441692cb2082496400f407fa0722aec6158af50472006c61a862100fe2f7421185030c9249b47b4407f8db2459c9898bb9011e007a033c00b2072003c5a64007994e01fc00382812851001e05080070eee493c03340a1800e019c03f871f0eee1cd439c872300ca028496c83f71b1e26a40bb856e8143001c033807f00ca001c033807f0eee0fdc6c789a91fce05dc7218ca518ee31e427d836d0aae3282003cc932852325400384631921001e003846f191d01fe03f80a1014e01fc050846b08fa327a053c77328521c2c0038c9a814301fc3b994290e16316c231846f18ae001c62a407f98ba029c39b873925ca02846468c9d08722a0c204911509623194124900f18f231dc64182b700fd029e0538c5d014e328ca1487730e1602fc053871f0e4611cc0588c9c817f029c62e94290ee61c2c1b292e4814f1dd438f87350e721c8c30980a7024615bc96c40a7814e316c3ba86130ee61c2ca14871f0e6a1ce439192d9193602c6003856a814f1dd430987350e7211f462680b11896029c6c140b18e6a1ce44c6854d25b1029e0ba81711b1d02862398ca2810b003c0bd4073801e2e02033c73b00b21cdc39a80db0005015e8d784550a5202fa029c053207210940058211001e31042bc858b0a7a21dc4508f5b061a007a029c00f20723032028c3171bdd00de028806680631b6c1e88fcd1c3d008e00d801d00461b64385878101f61f3a011c757001e2b3401b874b0ea6007c043801d01721d5421480230e7a05ec0188ba10272307a01bc74b001e1d4c00f8acd0eaa008c0058b45006e2d62018c69728920c044b384b31719008e566801d0172002c3a587570ea61d5439e800f003e10a459d8bf71706301c30f8301118a230c429882f111622b40188023181a2cec1808bfb07922bfc29a800317a602c402c90410cbe3ed2018c74b0ea6003c00f801d01722fec3ab8b830eaa2fdc0058b3b180e187c67e889b266a2baa011c00b0e961d5400e80b9001e2cec3ab8b8317f6301c3a9801f0c3e2fdc67e88210e3e48dc55886bd00ad00760078073010a014c018874b0ea6007c38f801d159a303436c80df180e2ec40118aeb14c62ac4047c6970779008e38f80ce803b01cc042801d00a61d2c3a9801f0e3e021c35490e10f4900760188023060201cc0428053003a1d2c3aa873d0e4e023c612932f08363a742128c46811f008c042807300621d2c3a9801f003a1d5439e87270e3e028418080cf011e142c997935b083621e474e853901e214dc563408f95e22adc078808f1672262411a89cf183d023e20d8425011d028638f86d914c502369d78002804701cc04280310e961d4c00f87570eaa1cf45c18b9b171a008c285862501be2db49cb8871258e471c00193af03790216018874b0eae02145c18b9b0e961d5c5bb808d159a2e82046c7550e961d5c5c68753003e18fc30f84270aee21dc43888a1018e19245b68235053a0232042c74b0eaa021460d807b0ea6007c39380a118763a74098841b1882189406040a18e9602143aa8c1b00f600c41808753003e007430f82c7266102163a580a7010a1d4c5e9801f05460282053c08500620c043a9801d0eae1c9c0538e9d0dae1aa44e7841b046a4254804887b10560c841b882c88183142c0188301003a1cf492640a78e96021401883010ea6007c00e87550e4e029c37686cf0d8a4f3c21c817b0451029e00f808702f64cc2042c03100e61d2c00e87550e4e2fdc05387550e962f640428c2506021d2c3a9801f0eaa1c9c38f872901822adc2e689cb176e2b3460f80c3090e170c0c5844515e21b6c1e492d48187392400f40478006))) (q (q (ReplayFast.packedGroup 6 0x3c05c8047001608440108acb000e3032010c027004236ec36d80830066387c018907f1489009e007802f181a4ebc007802118820134013800b042236ec5e483030006489c77e804701ce3092017d3af001e002c1088b07159a001411c802f1b762f2401390b9104e228401a905b0f1611943948fd8806b003c6dd8bc9004e002c1088b07159a001411c90b9104220b4026802f000600d43fb8ba70bae0f4c3c2876b02f2309201ac00f0fee2e9c0138dbb1792437c3c78f6f184900be0078dbb1792009c00582112172209c4508821159a001455086f307ca007c2328ba706765112013c00f00d60232010cacd001e36ec5e4800b042200540c98b07000a08e485c8827102202e42fe83cb0182040c57080af00e222ec47682bf103a4f4a00bc6bf1cf5005618e940b00d9004e2a291a10a121ca40858046801300bc86a40078046099a002c01b0026002c003837100da00143bd8041000a1dec0058f5b003e311c5ac8009002a2f141738625060604ca002c0170016004c003806d1eb6007c6238005183e111c3128ac716b200545e2830300120b9c5808f8117fe50e40798c3b20d2024c5f48cc300ee011c02b8da6802f004c003800b012e01b2009c0090796004c2ec80f2800f3d6c5638009002a0b9c5e28c47000a307c580800b16b2007c3128017006a29846ff8ba1088e008441090b9274248f460380e9000e304411a8f4d1e6a0adc65a80d51b7d008660f8745188e189441e88a7018e33f49cb8b430d72301c02385090316121c00385c2802f002c5ac83910706000c5d087db0d7a005c4108cfd008d005600480b1001b005496b40098792034400483e100c21bbc96b8a6b002a311c2e59167000a008c78e4009803600246234007983e17242e780471876177c003400981362e84068800b16b22f141818005183e1abc006800921ce0a3c65a82ed01ea0eb401080250462142429680fb1876007c2bf86252696413c42085dd24de0e72006c0230ea617242e7801f008e30ec3128cc280131b6c1e48009014602ac034827d1d05002604d86db0792002c83f82d30062002442a80cf0bca0404289837a801341fc0188ac707921b6c169809b178a002c02381a3031e387c35580a5018a1b249b481010631001635789b3136a028c002800d178a00240278013006241fc146400d9d26507400682e50539002656386af000a011c0c780090bba17c4003400980162d6418186af000a011c3aa927b0f124a2c9048ba10dc6007c1e987470c4a42fc90e8841160222ac040850d180d00164d987550016001429185f5126e2bec94580c3241604248fc40079876167c0058b59000e0f8406e80b120b6003484886c9003e307c5d08087060d001e0058b590b3e00cc6238bc50606001c36c804d158e063c320801f010e002460f89b513421b8c90e8b01079200e2004c511006e407a003cbc51876167c6238be90012007c82d928b264a001c98d8c070102253c013400787a6002c5ac83030b3e307c950833302be001c563400980162d645e283030b3e021c0048c1f0f56144401bc74520550026043859f0d92002c5ac8bc5060600cc6238755136612ac00486e30fee2e843a3913d0a1214340658c070102009e00381a30cb500265f48bf5135e14340c78c07158e020401b40058012013400240098bfa005a002c0830796173401b8bc5033600441388051000a08140cc81df004d00161e58c3b0b9a000c002851d00b22f140d9819b002214ec911827100110166026803787320f2c00980bf0bae173401180f08027001c2e9820d25ae2f140099217183d004e1e5800701b602e4364820d0bfa311c58081a907320a4408180a3014a0aa41ff84ab06e23b2407280130f2a1fd2003c00b16b230ec01b8bc505ce0c0c0038c1f00b201e49d78a6100da03941048d790fee2e8409f812701da1d4c00f80870306011c8d09193229e07d2076c3cd0f160fcc72a40e58ef2002c5ac83cb01ca062c0ee84e701d229a41e9874e81cb002c5ac8303123e21044188f2517422244072407998760f2c0028d2914c101665f4800b16b2311c4db80fd0046011c36485df1f5608b444686e3108e216c3c54007806e0b9c61d83cb0eaa0f3402c89b701fa00143648a611e9e08140038f430c163b2202cc03705ce2f1461d800b16b21de43e289b506e229a41e9874f01d24ebc530918f000b301c0778ac701da07e400285fd0516050c00580b116b201b45e292d300f201644ac8c1e81df0014026c5d9079603ca002c5fd0516050c603800b16b201b40778005006e2f145e692d3008e307c3d886ed01cd00162fe828b180e050c005806d16b22c0402687d901de2fa4563811b00ee07e40b5800502da2e8484e867f02460e0c0ad4037806e0042086c9510f11042e82d878d0f16007c2ee86e317e903761f0830b053901861f083c300c200541fd40b1877e037c8b380c1004623bc00688ca81070f2436d80dc806f00dc58082af055a1b3c0584007800e020a084c0070635033e00380ce820f001c51f4075800e01d2082c00706c50406003846c81ff001c18a40fd800e298a07dc007052903d6003868281e7001c84c40f1800e0d1206ec00725a9036e00390d081b3001c69640d7800e123a069c007053d0346003916a819b001c7db40cb800e35fa061c00716bd03060038458817f) (ReplayFast.packedGroup 6 0x430428480e9002500f67ad801f006e1d1c566800504b20d2430b882e8027151405b40098f121e343719034800307ec0149039159a001400480070c42004c05c8047001601bc03c808300022e4403b800d008a01f401e8099015100f602283030a2208e40378621010e1d249a5810f101e210424682b911da4e14a1180b503de024200ac0d30f15000681c8013011a2b340028009000e002c03c8029010608e40008069084a3e0a000d039002600a4041800b00f201bc0048007159a001405c83cb041a174c00a803d0096011403e8071000243b201ec0230ff100a681c800e801340e400786ed0d9e02e401488071222002489d844d01e20e941e3400981720022014c9110d9e008c47a869301720bf481c80a500262b34002800b00f201dc07f8083010e08e43a483010d12429400f4013817240e42588013004644ec01486cf0dda0e1c22683c7001e0f8405e40298026008c81c8acd000a02e402384b1000e18842448029014a00f43c485dd0b4a221c444889910ea21a44569229010a33649f784bf257a343400f847b056a263c07b804e807b40e405c8047000e004c0118489005202940608787021900a681c8007159a00140958ff70052007c371869702fd004e05c804720722b34002800b0b9e00f437186fb0de61be4376801f000e187c8e5915b0bba1e1c3c0912700261424083906504c2274c08b403d807a44ec3c5805d1b0900f63fb870b0db61b3c56690390ea6007c39e872b0172011c00380050c422e440058cd91136229c8e6922900da0a3c6af80af007a33f42889397008100261c38008807b024c04a803304720152014c007046a18fc00580b91fee04ac5c880470dc6007c34b80291fb6021447c80790472020a014c12b003e1a5c7fb86e31722001c31f86db0792033404292cd0c85009e42988ab115a21041154021904e2084450879d0676192200bc4b1090e1224023836b002d003e0108213049a003c04284110042009c10a8f6301861b6c38586e308221a4c1268005051e190c00dc01b000d009e36d870b0dc60934007808508221a4c0108193000a0f245b4828f0c86101c0034021801e0f2412686db0116000c6c180210352019c03f80850872009c05d81d703964ae475440279eaa002c01d82af13de373c13d826f1a623c7c02f82da8043002c045800300760e0c0078d830792093436d82af00e6046c70b807f004238a421c84cd005210244f7827b00790086005811b00e601b46c18003000a021421285cb00a601ec02880ab004e00fc0108565024a37ec101818b07e601c405a88490ca1003e1e48a2d001e224c1e486db01020e442fd820f1a6e0a5c195893d003643da040c00b0db6000c01d80c5018e27bc95c84110d261c2c37686db0e161b8c147800f049a001400386430836338c87c8081004a1d6a063c00f0016000c01d80c5044609f487c92a4818b0b94873400f912637749e28391106a003a061c27d21cd003e9e28ddd07220c2c7f5833c800b003c0024013801e004a060c00f021501f6007807c8007003c001403f801e00fa05fc00f04a102de00781ea8167003c2b040b1801e02da00fc00f003d02be00793768157003c23040a5801e10a2051c00f03cd026e0078952812f003c4904095801e2eda049c00f168902360078bd2810f003c5bb4083801e2b9a03cc00f165d01de0078bd880df003c4c34069801e2a9a030c00f14e501660078b2080af003c58c4053801e2cea028c00f1705013e0078aea8093003c57e4045801e2eb2021c00f15bd01060078b6c8073003c5d84037801e2b6a01ac00f153d00ce0078af0805f003c569402d801e2a1a015c00f1531009e0078ab0804339e491e40198dae0062003cacd001e0084565800b042200140038239160e0f240168aff0172009c001806d008e2f24075818f173e267c3394007801e0014005821100422b2c01580b90892011c5d38301004e2f240c7802f001e00ac05c804700422b2c0138bc9031e002c1088449174e0c04002800300da03ac35e9023000e42ac6808b9f104202cc5c883d7206220b46128045013e14442f1944504bd009e0078449174e02e4023800500422b2c0058211077e0f847498c250a223bc400186bd10425114013402b801e0014005821100422b2c6208053005a00ac5e4804901ae30945d387db01f2000a015c00f00423104002800b04222b2c181802b008e063c0178031801e000c036872c805f003c1c88f5b0086007c1e992cb24aa0e7a015cf5b001e00840028053005e062c9da8c250a02310400f802b05461e1c4d08bee8057003c005821100422b2c00280530606172428e801f010e422c44a802f03164ed42e193cf006214042ee8c25031a00b45838c4113ba052403786970afe3d4c04a802b0356183a018c00f005e002c108802115960014029851d0b920c0c0168b0707a60e6c82d801f010e422c40788ed035e1a5c015402f801e002c1088021159600140298303188200bc1e9800f0a3a1724002905b003e021c84587e904c6000c1c88042805f003c005821100420014029851d0b920c0c1cf88412116021c7ad801e805b003c005821100422b2c002805318820f240408a11184a2e9c18087db00064efca1c83d307ce0f840568bc9005a0e7c422888b038a1794023402d8316063c6f58046804f007c01680d8800f)) (q (ReplayFast.packedGroup 5 0x7c013841b0baa3c840198cc32366011a013c6d91ac22b340028f5b003e1a5c3a394490c8a1424452882b0d7a000c1c8911101d21f2c11a828300ca26d465e80328043004c00c8acd000a3d6c00f80010472009c9d786972596228c452886b10560c9c074802103fa010401a8747138a14244de91110089008600283bd012e00840154027959a0014009800b1eb6007c03686972681006601180270032000c0358acd000a08e40188f87007100c611c90b9104e2084456883d006100660138f5b003e4ebc01e8019000900f601182390d2e4b2c44d883d114e00c401c808f006900c6181822a804f0004007800b1eb6007c021804f159a0014013806d275e188c0598800804f013c21283030002002c013804f00024ebc311821b00c1009e02780b713f23e12010c00504721d1c18186250042011c0138825113222ac3e585e901d23592013c23905220c0c4078841116223b46f38b43270a4d1c66780b503220f54856402184720c0c28e85c9211621044588b431076333a003c00f000d004e18183010081001e0188007004209cc13b82790d263d6c00f8acd000a187c0058faf04b2004c04d805700b200bc0578747060a009c3aa8093065a111c3368ee91e5a3cd468888a9047608dc03587d7113a23143d3841d0a2a0222013c45f014e14240134013959a00c40038013004209dc349800b000a3d6c7d78259003e000401d8003275e00f401f80a70a12012c11c91c91136511402083bd0055012e284861f0086012401b8303118e1d1c68990db1c9e013c04186e308361e2420b902e807f3d6c00f861f00021ca439e8755003a00fc02480330546111c041866d11522274978841b0ff500fe30f82392392226c427866d088e02c411f8094807b004c7ad826d0df61c2a018cf5b1f5e27d4393863b08bd004e010827304ee09e45668f5b1f5e0004005877b0d9e1b6c36c8013000a01e411e80af0a06108c3e1910d1e7500867ad801f159a0014005870f0d9e1b6c36c8007004201e402b8059005e0c1401883d3270a210444c8cd880633d6c070899080431c3c009c0130db21b3c3bd8acd000a002c7ad801f000200c402281fd008200f43a38020807b00040fe8f5b003e50e44da82a30129008618080050472001c30f800300da05ac8678cf3006a109c010803880632b3400286cf000e1dec7ad801f0d2e071a009c6d90db61dec3bc800b159a00147ad801f0002010c02480830026028ca1c89b5054600ca009cf5b003e00dc3a3830300162b3412c803d07a60fec5ff8003006200cc04f8013105d00c6000804900163e244da8047041200c403040138606001430f8823118a) (q (ReplayFast.packedGroup 4 0x7439590eb00221e043c186b7076e0ba40d040098e1e004c18b86d71eb6005c39880090e1a35e400c8f5b00160a1c04e93ad26d6189a009d0eb003622e400b8f5b08be207c0008011159a1c3c3bc877b20020ed40098855015a1c343c3892f0b7a094c669810500c6418c313401b80361b5c853401b804a3d6c387870d0db21be48868453044d006606492d6802f000487580110eae0fa46fb92b121c201d2009c1a11f66038c80e80a0800b1ab40024009814e117a003d039000b006c0058f5b003e00043578625001e001c11e805700b200bc0578305000a008c02980090bba004c02385f51326024c285904e80273d6c00f87470c4a002c286810f25221224016804d00f10016007800b000e00bc02c8057060a1abc0578001047a3d6c00f8625159a00140098755001217d40238017091601e200bc00b00b23d6c00f8625009a268401686e3017e4872009c00b001e2b34002800700b2015c18286af015e000411e8f5b003e18940498cc30546111c2bf804700f2172420986d91e7e3f043854007801e008401b80010092004c00c8acd000a001c7ad801f0016005c02693af0bae020c00182a3007600cc3aa82fa802f00040248043159a00147ad801f0c4a1abc030802701060a8c7248489002e00cc0239155117d009e00080491eb6) (ReplayFast.packedGroup 2 0x103900060024000800f055a3c9400240038006001c00680010006001c477802912120f841df80df00b6008c00a91f48007002400586ad070600ec6ff80028013002413280068013104438780090002007439487790a8a1c343bd80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32371 : (runProg 6 (evenMask 217) (s32371,get4 s32371 0) p32371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h36 h64 h69 h79 h84 h96 h104 h108 h120 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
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
  have good : Claims4 f s32371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4780,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1659,Z5770,Z1659,Z1659⟩,⟨Z2461,Z7085,Z2461,Z2461⟩⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,⟨(R u84 Z1016 84),Z4946,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1838 36),(R Z6330 u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2656,(R Z7288 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2035 36),Z6800,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2866 127),(R Z7548 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4531,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1424,Z5469,Z1424,Z1424⟩,⟨Z2248,Z6920,Z2248,Z2248⟩,⟨(R u127 Z3254 127),Z7769,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4807,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1723 36),Z5807,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),(R Z7133 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z5002,Z1058,Z1058⟩,⟨Z1905,(R Z6638 u108 108),Z1905,Z1905⟩,⟨(R u120 Z2697 120),(R Z7346 u88 88),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z492,Z4113,Z492,Z492⟩,⟨(R (R Z1310 u30 30) u58 58),Z5338,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R Z7613 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4594,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5497,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,⟨Z3328,(R Z7838 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z4864,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z5848,Z1763,Z1763⟩,⟨Z2563,(R Z7198 u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z343 7),Z3830,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨(R (R Z1950 u46 46) u54 54),Z6733,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2761,Z7413,Z2761,Z2761⟩⟩,⟨⟨(R Z545 u79 79),Z4275,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1355,Z5385,Z1355,Z1355⟩,⟨Z2180,(R Z6870 u108 108),Z2180,Z2180⟩,⟨(R u57 Z3021 57),(R Z7673 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z682,Z4654,Z682,Z682⟩,⟨(R u126 Z1533 126),Z5570,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2345 u125 125),Z6995,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3663,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4892,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1822 36),Z6038,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2620,(R (R Z7244 u88 88) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z6760 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),(R (R Z7479 u104 104) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z561,Z4346,Z561,Z561⟩,⟨Z1386,Z5420,Z1386,Z1386⟩,⟨Z2226,Z6893,Z2226,Z2226⟩,⟨(R u64 Z3088 64),Z7734,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z703,Z4715,Z703,Z703⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5733,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2405,(R (R Z7027 u104 104) u108 108),Z2405,Z2405⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z798 96),Z4789,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1689 65),Z5779,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z7107 u88 88),Z2472,Z2472⟩⟩,⟨⟨Z289,Z3738,Z289,Z289⟩,⟨(R u84 Z1020 84),Z4952,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1879,(R Z6478 u108 108),Z1879,Z1879⟩,⟨Z2660,Z7310,Z2660,Z2660⟩⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,⟨(R u121 Z1265 121),Z5313,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),(R Z7578 u88 88),(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),Z4546,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1428 84),Z5476,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2252,Z6926,Z2252,Z2252⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7798 u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u65 Z849 65),Z4820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z5818,Z1732,Z1732⟩,⟨(R u57 Z2524 57),(R Z7148 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3786,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),Z5014,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1920 u69 69),Z6713,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7373 u108 108),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z509,Z4194,Z509,Z509⟩,⟨(R (R Z1314 u30 30) u58 58),Z5366,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R Z7628 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,Z4614,Z652,Z652⟩,⟨Z1478,Z5532,Z1478,Z1478⟩,⟨(R (R Z2319 u46 46) u61 61),Z6976,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,(R Z7849 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4871,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5864,Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z7208,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z3839,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1119,Z5049,Z1119,Z1119⟩,⟨Z1959,Z6741,Z1959,Z1959⟩,⟨(R Z2769 u125 125),Z7428,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z549,Z4287,Z549,Z549⟩,⟨Z1363,Z5391,Z1363,Z1363⟩,⟨Z2187,(R Z6878 u108 108),Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z7677,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z686,Z4665,Z686,Z686⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5582,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2380 126),(R Z7005 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4921,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1826 36),Z6114,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2634,(R Z7261 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z440,Z3892,Z440,Z440⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6772,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),Z7505,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨Z2235,(R Z6897 u108 108),Z2235,Z2235⟩,⟨(R Z3095 u58 58),(R Z7744 u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z713 7),Z4741,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),Z5741,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2428,Z7043,Z2428,Z2428⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,Z4794,Z802,Z802⟩,⟨(R u65 Z1698 65),Z5790,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z7116,Z2484,Z2484⟩⟩,⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨Z1895,Z6542,Z1895,Z1895⟩,⟨Z2665,Z7325,Z2665,Z2665⟩⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,⟨(R u121 Z1274 121),Z5320,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z7591,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4562,Z615,Z615⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5484,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u36 Z2256 36),Z6939,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7808 u104 104) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4852,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5828,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z7158 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3805,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5019,Z1077,Z1077⟩,⟨Z1924,(R Z6720 u88 88),Z1924,Z1924⟩,⟨Z2735,(R Z7383 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z519,Z4226,Z519,Z519⟩,⟨Z1337,Z5373,Z1337,Z1337⟩,⟨Z2138,(R Z6859 u108 108),Z2138,Z2138⟩,⟨(R u121 Z2963 121),(R (R Z7639 u88 88) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z663,Z4627,Z663,Z663⟩,⟨Z1487,Z5549,Z1487,Z1487⟩,⟨Z2325,Z6980,Z2325,Z2325⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4877,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1813 u100 100),(R Z5986 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2598,(R Z7223 u108 108),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u88 88),Z5202,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z1971 u104 104),Z6747,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2803 126),(R Z7449 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z553,Z4299,Z553,Z553⟩,⟨Z1370,Z5398,Z1370,Z1370⟩,⟨Z2196,Z6885,Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R (R Z7693 u88 88) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z691,Z4679,Z691,Z691⟩,⟨(R u126 Z1546 126),Z5713,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z7014,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩⟩,⟨⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R u84 Z999 84),Z4933,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1830 36),Z6138,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2642,(R Z7268 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z6783,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2855 120),Z7509,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z573,Z4386,Z573,Z573⟩,⟨Z1394,Z5457,Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z6903,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7752,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4747,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1635 96),Z5754,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u127 Z2433 127),(R Z7049 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4802,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5798,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7126 u88 88),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3763,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,Z4964,Z1046,Z1046⟩,⟨Z1899,Z6602,Z1899,Z1899⟩,⟨(R u36 Z2674 36),Z7336,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z6832 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z7595,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4575,Z632,Z632⟩,⟨Z1447,Z5490,Z1447,Z1447⟩,⟨(R u36 Z2260 36),(R Z6955 u108 108),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3319,(R Z7825 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z4859,Z882,Z882⟩,⟨(R Z1759 u100 100),Z5839,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),Z7181,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3818,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5030,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,(R Z6726 u104 104),Z1937,Z1937⟩,⟨(R (R Z2744 u54 54) u61 61),Z7399,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z540 u79 79),Z4246,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,Z5378,Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6865 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7661,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4643,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z5564,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R (R Z6988 u88 88) u108 108),Z2336,Z2336⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z4885,Z917,Z917⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨Z2611,Z7232,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5218,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z6754,Z1975,Z1975⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7464 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨Z1379,Z5406,Z1379,Z1379⟩,⟨Z2209,Z6889,Z2209,Z2209⟩,⟨(R u121 Z3058 121),(R (R Z7714 u88 88) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z699,Z4702,Z699,Z699⟩,⟨(R Z1574 u32 32),Z5723,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2394 126),(R Z7022 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3433⟩⟩,⟨⟨⟨Z268,Z3713,Z268,Z268⟩,⟨(R u84 Z1006 84),Z4942,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1834 36),(R Z6218 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2649,Z7275,Z2649,Z2649⟩⟩,⟨⟨Z467,Z3986,Z467,Z467⟩,⟨(R (R Z1205 u20 20) u56 56),Z5293,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),Z6791,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7527 u108 108),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z580,Z4403,Z580,Z580⟩,⟨Z1410,Z5464,Z1410,Z1410⟩,⟨(R u36 Z2244 36),Z6909,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z3207 126),(R Z7761 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z771,Z4774,Z771,Z771⟩,⟨(R (R u96 Z1655 96) u128 128),Z5761,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u127 Z2444 127),(R Z7077 u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),Z4782,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7089,Z2463,Z2463⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨(R (R u84 Z1017 84) u88 88),Z4947,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u36 Z1839 36),(R Z6386 u108 108),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2657,Z7297,Z2657,Z2657⟩⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,⟨(R u57 Z1242 57),Z5303,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2041 36),(R Z6802 u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2868 127),(R (R Z7557 u104 104) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z595 u108 108),Z4535,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5471,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2249,Z6922,Z2249,Z2249⟩,⟨(R u127 Z3255 127),(R Z7777 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4809,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1724 36),Z5809,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2515 57),(R Z7141 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3782,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,Z5005,Z1067,Z1067⟩,⟨Z1908,(R (R Z6674 u104 104) u108 108),Z1908,Z1908⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7355,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z493,Z4114,Z493,Z493⟩,⟨(R (R Z1311 u30 30) u58 58),Z5363,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z6843 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),(R Z7614 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4599,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5499,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,Z6972,Z2313,Z2313⟩,⟨Z3337,(R (R Z7843 u104 104) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),Z4866,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),Z5853,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2576,Z7203,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z344 7),Z3833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z1955,Z6738,Z1955,Z1955⟩,⟨Z2764,Z7416,Z2764,Z2764⟩⟩,⟨⟨Z546,Z4283,Z546,Z546⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R (R Z6874 u104 104) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3022 57),(R Z7674 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,Z4655,Z683,Z683⟩,⟨(R u126 Z1535 126),Z5572,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),(R Z6996 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3670,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,Z4894,Z943,Z943⟩,⟨(R u36 Z1823 36),Z6054,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2623,(R Z7246 u88 88),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z7484 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z562,Z4347,Z562,Z562⟩,⟨Z1387,Z5421,Z1387,Z1387⟩,⟨Z2228,Z6894,Z2228,Z2228⟩,⟨(R u64 Z3089 64),Z7741,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z704,Z4734,Z704,Z704⟩,⟨(R u96 Z1584 96),Z5734,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2412,(R Z7029 u104 104),Z2412,Z2412⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z4790,Z799,Z799⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z7108,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,⟨(R (R u84 Z1021 84) u88 88),Z4955,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1883,(R Z6510 u88 88),Z1883,Z1883⟩,⟨Z2661,Z7313,Z2661,Z2661⟩⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,⟨(R u121 Z1268 121),Z5316,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z6814 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),Z7588,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z599,Z4547,Z599,Z599⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5477,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u36 Z2253 36),Z6931,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7799 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4824,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5821,Z1743,Z1743⟩,⟨(R u121 Z2535 121),(R Z7153 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),Z5015,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1921 u69 69),Z6714,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u84 Z2707 84),Z7377,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z514,Z4199,Z514,Z514⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z6852 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R Z7633 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z653,Z4615,Z653,Z653⟩,⟨Z1481,Z5535,Z1481,Z1481⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6977 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4872,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1802,Z5958,Z1802,Z1802⟩,⟨(R (R Z2586 u54 54) u58 58),Z7213,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),Z3840,(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨Z1121,Z5052,Z1121,Z1121⟩,⟨Z1960,(R Z6743 u104 104),Z1960,Z1960⟩,⟨(R Z2770 u125 125),Z7432,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z550,Z4291,Z550,Z550⟩,⟨Z1364,Z5393,Z1364,Z1364⟩,⟨(R Z2188 u108 108),(R Z6879 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7683 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z687,Z4666,Z687,Z687⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5708,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2382 126),Z7010,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4927,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1827 36),Z6122,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2635,Z7263,Z2635,Z2635⟩⟩,⟨⟨Z452,Z3895,Z452,Z452⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z6773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2852 120),Z7506,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z566,Z4363,Z566,Z566⟩,⟨Z1391,Z5427,Z1391,Z1391⟩,⟨(R Z2236 u108 108),Z6898,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7749 u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4744,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),Z5743,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2429,Z7044,Z2429,Z2429⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z803 96),Z4795,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7118 u88 88),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),Z3756,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨Z1896,(R Z6550 u104 104),Z1896,Z1896⟩,⟨Z2666,Z7326,Z2666,Z2666⟩⟩,⟨⟨Z485,Z4043,Z485,Z485⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z6823,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2940 57),(R Z7592 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,Z4563,Z620,Z620⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5486,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u36 Z2257 36),Z6947,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7810 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z4853,Z859,Z859⟩,⟨Z1756,Z5830,Z1756,Z1756⟩,⟨(R u121 Z2544 121),(R Z7159 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3806,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5022,Z1079,Z1079⟩,⟨Z1925,Z6723,Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z7387,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z523,Z4227,Z523,Z523⟩,⟨Z1338,Z5375,Z1338,Z1338⟩,⟨Z2145,Z6861,Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7641 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4631,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,Z5552,Z1490,Z1490⟩,⟨Z2330,(R Z6982 u88 88),Z2330,Z2330⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4881,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2602,(R Z7227 u88 88),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u88 88),Z5206,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z1972 u104 104),Z6749,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2806 126),Z7454,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z554,Z4305,Z554,Z554⟩,⟨Z1372,Z5399,Z1372,Z1372⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7698 u88 88),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z692,Z4686,Z692,Z692⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z7016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩⟩,⟨⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R u84 Z1000 84),Z4935,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1831 36),Z6142,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2644,Z7270,Z2644,Z2644⟩⟩,⟨⟨Z461,Z3974,Z461,Z461⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7510,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z574,Z4391,Z574,Z574⟩,⟨Z1397,Z5459,Z1397,Z1397⟩,⟨(R Z2240 u108 108),Z6905,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7754 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4749,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1638 96),Z5755,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u127 Z2435 127),Z7058,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4803,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7128,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3775,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,Z4972,Z1049,Z1049⟩,⟨Z1900,(R Z6610 u104 104),Z1900,Z1900⟩,⟨(R u36 Z2680 36),Z7337,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,⟨Z1282,Z5329,Z1282,Z1282⟩,⟨(R u121 Z2112 121),(R (R Z6835 u88 88) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z7596,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4582,Z635,Z635⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨Z2261,Z6957,Z2261,Z2261⟩,⟨Z3321,(R Z7827 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4861,Z883,Z883⟩,⟨(R Z1760 u100 100),Z5841,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z7186,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5034,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6727 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),Z7404,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z541 u79 79),Z4247,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1346,Z5380,Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7662 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z679,Z4649,Z679,Z679⟩,⟨(R Z1498 u125 125),Z5566,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,(R Z6990 u88 88),Z2339,Z2339⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4887,Z935,Z935⟩,⟨(R u36 Z1819 36),(R Z6010 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2612,(R Z7234 u108 108),Z2612,Z2612⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u104 104),Z6755,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7469 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z558,Z4330,Z558,Z558⟩,⟨Z1381,Z5408,Z1381,Z1381⟩,⟨Z2210,(R Z6890 u88 88),Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R Z7721 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z700,Z4703,Z700,Z700⟩,⟨(R (R Z1577 u32 32) u63 63),Z5727,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2396,(R Z7023 u108 108),Z2396,Z2396⟩,Z3437⟩⟩,⟨⟨⟨Z269,Z3715,Z269,Z269⟩,⟨(R u84 Z1010 84),Z4943,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1835 36),Z6246,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2651,(R Z7279 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,⟨(R (R Z1206 u32 32) u56 56),Z5294,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2022 71),Z6794,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7532,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z583,Z4407,Z583,Z583⟩,⟨(R (R Z1415 u20 20) u32 32),Z5466,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2245,Z6910,Z2245,Z2245⟩,⟨(R u126 Z3208 126),(R Z7763 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z779 u32 32),Z4775,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5766,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R Z2449 u79 79),(R Z7078 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z796 96),Z4784,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2464 64),Z7093,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z287,Z3735,Z287,Z287⟩,⟨(R (R u84 Z1018 84) u88 88),Z4948,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u36 Z1844 36),Z6410,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2658,Z7300,Z2658,Z2658⟩⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2048 36),Z6804,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u120 Z2905 120),Z7568,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z596 u108 108),Z4539,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1426 96),Z5474,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u36 Z2250 36),Z6924,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3256 127),(R Z7778 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4811,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1726 36),Z5812,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2518 57),Z7146,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3783,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),Z5006,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1914,(R Z6690 u108 108),Z1914,Z1914⟩,⟨(R u84 Z2701 84),(R Z7366 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z499,Z4115,Z499,Z499⟩,⟨(R Z1312 u58 58),Z5364,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2123 121),(R Z6844 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z7615,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4603,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1475,Z5501,Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),Z6974,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,(R (R Z7844 u104 104) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),Z4869,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7204 u88 88),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1109,Z5043,Z1109,Z1109⟩,⟨Z1956,Z6739,Z1956,Z1956⟩,⟨(R Z2766 u125 125),Z7424,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z547,Z4285,Z547,Z547⟩,⟨Z1361,Z5388,Z1361,Z1361⟩,⟨(R Z2185 u108 108),(R Z6875 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3032 57),Z7675,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z684,Z4658,Z684,Z684⟩,⟨(R u126 Z1536 126),Z5575,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2347 u125 125),(R Z6997 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3671,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),Z4896,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1824 36),(R Z6086 u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2626,(R Z7252 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6763,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),Z7491,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z563,Z4350,Z563,Z563⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨Z2232,Z6895,Z2232,Z2232⟩,⟨(R u64 Z3090 64),Z7742,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4735,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5736,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2426 u63 63),(R Z7032 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z800 96),Z4792,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u65 Z1694 65),Z5784,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),Z7112,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3741,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4956,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1885,(R (R Z6518 u88 88) u108 108),Z1885,Z1885⟩,⟨Z2662,Z7314,Z2662,Z2662⟩⟩,⟨⟨Z482,Z4030,Z482,Z482⟩,⟨(R u121 Z1270 121),Z5317,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),Z7589,(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z602,Z4554,Z602,Z602⟩,⟨(R u96 Z1432 96),Z5479,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2254,Z6934,Z2254,Z2254⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7801,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4849,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z5823,Z1744,Z1744⟩,⟨(R u121 Z2538 121),(R Z7154 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3801,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1075 u69 69),Z5016,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1922 u69 69),Z6717,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7378 u104 104),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z515,Z4211,Z515,Z515⟩,⟨Z1326,Z5369,Z1326,Z1326⟩,⟨Z2131,Z6856,Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R Z7636 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,Z4622,Z654,Z654⟩,⟨Z1484,Z5540,Z1484,Z1484⟩,⟨(R Z2321 u61 61),(R Z6978 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3611,Z88,Z88⟩,⟨(R u84 Z903 84),Z4874,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨Z2589,Z7217,Z2589,Z2589⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R Z1123 u88 88),Z5198,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1968,(R Z6744 u108 108),Z1968,Z1968⟩,⟨(R Z2771 u125 125),(R Z7437 u88 88),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z551,Z4295,Z551,Z551⟩,⟨Z1365,Z5395,Z1365,Z1365⟩,⟨Z2189,(R Z6880 u108 108),Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z7690 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,Z4667,Z689,Z689⟩,⟨(R u126 Z1544 126),Z5710,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),(R Z7011 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3679,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4930,Z969,Z969⟩,⟨(R u36 Z1828 36),(R Z6126 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2637,Z7265,Z2637,Z2637⟩⟩,⟨⟨Z453,Z3915,Z453,Z453⟩,⟨(R u71 Z1169 71),Z5278,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z6774 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7507 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z569,Z4382,Z569,Z569⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6899,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7750 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4745,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z5745,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2430 127),Z7046,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z804 96),Z4797,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1701 65),Z5796,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7122 u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z3760,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1041,Z4961,Z1041,Z1041⟩,⟨Z1897,(R Z6554 u108 108),Z1897,Z1897⟩,⟨Z2668,Z7333,Z2668,Z2668⟩⟩,⟨⟨Z486,Z4062,Z486,Z486⟩,⟨(R u121 Z1277 121),Z5322,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),(R Z6825 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),(R Z7593 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,Z4567,Z625,Z625⟩,⟨(R u96 Z1439 96),Z5488,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2258,Z6951,Z2258,Z2258⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R Z7813 u108 108),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4855,Z864,Z864⟩,⟨Z1757,Z5833,Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R (R Z7163 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3808,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5025,Z1082,Z1082⟩,⟨Z1928,Z6724,Z1928,Z1928⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7388 u104 104) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z529,Z4238,Z529,Z529⟩,⟨Z1339,Z5376,Z1339,Z1339⟩,⟨Z2151,Z6863,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7645,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4635,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5554,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,(R Z6985 u88 88),Z2332,Z2332⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z4883,Z910,Z910⟩,⟨(R Z1815 u100 100),Z5998,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2607,Z7228,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u88 88),Z5211,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z1973 u104 104),Z6751,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2807 126),Z7461,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨Z1373,Z5401,Z1373,Z1373⟩,⟨Z2206,Z6887,Z2206,Z2206⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7708 u88 88) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z693,Z4687,Z693,Z693⟩,⟨Z1564,Z5720,Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R Z7017 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩⟩,⟨⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u84 Z1004 84),Z4937,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1832 36),(R Z6150 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2645,(R Z7273 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z462,Z3982,Z462,Z462⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z6788 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),(R (R Z7518 u88 88) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z575,Z4399,Z575,Z575⟩,⟨Z1398,Z5460,Z1398,Z1398⟩,⟨Z2241,(R Z6906 u88 88),Z2241,Z2241⟩,⟨(R u126 Z3205 126),(R Z7755 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4768,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1644 96),Z5756,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 Z2439 127),Z7072,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4804,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1715 36),Z5802,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2507,Z7129,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3776,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1051,Z4973,Z1051,Z1051⟩,⟨Z1902,(R Z6614 u108 108),Z1902,Z1902⟩,⟨(R u120 Z2693 120),(R Z7338 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z490,Z4099,Z490,Z490⟩,⟨Z1288,Z5333,Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z6837 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7605,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z644,Z4583,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5494,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u36 Z2262 36),Z6961,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3323,(R Z7828 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4862,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),Z5843,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,Z7192,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z341 7),Z3824,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5036,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6730,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,Z7405,Z2757,Z2757⟩⟩,⟨⟨Z543,Z4254,Z543,Z543⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z6867,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3018,(R Z7668 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z680,Z4650,Z680,Z680⟩,⟨(R Z1499 u125 125),Z5567,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),Z6993,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z4889,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1820 36),(R Z6014 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2613,Z7236,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5228,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,⟨(R u126 Z2815 126),(R Z7470 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z559,Z4334,Z559,Z559⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2212,Z6891,Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R (R (R Z7723 u88 88) u104 104) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z701,Z4713,Z701,Z701⟩,⟨(R u96 Z1580 96),Z5730,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2401,Z7025,Z2401,Z2401⟩,Z3443⟩⟩,⟨⟨⟨Z270,Z3716,Z270,Z270⟩,⟨(R u84 Z1011 84),Z4944,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1836 36),Z6270,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2652,(R (R Z7283 u104 104) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z470,Z3994,Z470,Z470⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5296,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u71 Z2023 71),(R Z6795 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2862 127),Z7533,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z584,Z4414,Z584,Z584⟩,⟨(R (R Z1419 u20 20) u32 32),Z5467,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2246,(R Z6913 u108 108),Z2246,Z2246⟩,⟨(R u126 Z3209 126),(R Z7764 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z780,Z4777,Z780,Z780⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5768,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2454,Z7083,Z2454,Z2454⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,Z4788,Z797,Z797⟩,⟨Z1680,Z5777,Z1680,Z1680⟩,⟨(R u64 Z2471 64),Z7097,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z288,Z3737,Z288,Z288⟩,⟨(R (R u84 Z1019 84) u88 88),Z4950,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1871,(R Z6434 u108 108),Z1871,Z1871⟩,⟨Z2659,Z7308,Z2659,Z2659⟩⟩,⟨⟨Z479,Z4022,Z479,Z479⟩,⟨(R u57 Z1250 57),Z5308,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2054 u56 56),Z6808,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2925 u104 104) 120) u128 128),Z7571,(R (R u120 (R Z2925 u104 104) 120) u128 128),(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z597 u108 108),Z4545,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u96 Z1427 96),Z5475,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u36 Z2251 36),Z6925,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3257 127),(R (R Z7787 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z4819,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5817,Z1729,Z1729⟩,⟨(R u57 Z2521 57),(R Z7147 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3784,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),Z5010,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1919 u69 69),(R Z6698 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u120 Z2703 120),Z7370,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z503,Z4191,Z503,Z503⟩,⟨(R (R Z1313 u30 30) u58 58),Z5365,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R (R Z7623 u104 104) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4607,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨(R (R Z2318 u46 46) u61 61),Z6975,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R (R Z7845 u104 104) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4870,Z897,Z897⟩,⟨(R u36 Z1773 36),Z5858,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7205,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3837,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R Z2767 u125 125),Z7427,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z548,Z4286,Z548,Z548⟩,⟨Z1362,Z5390,Z1362,Z1362⟩,⟨(R Z2186 u108 108),(R Z6876 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3033 57),Z7676,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z685,Z4659,Z685,Z685⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5579,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2377 126),Z7002,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3674,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z948 84),Z4899,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1825 36),Z6106,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2632,(R Z7253 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z436,Z3890,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z6767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7502,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z564,Z4354,Z564,Z564⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨Z2233,(R Z6896 u104 104),Z2233,Z2233⟩,⟨Z3091,(R Z7743 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z710 7),Z4736,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5738,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R Z2427 u63 63),Z7038,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z801 96),Z4793,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1695 65),Z5789,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2476 u46 46),(R Z7114 u108 108),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R Z295 u69 69),Z3750,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z4957,Z1023,Z1023⟩,⟨Z1893,Z6538,Z1893,Z1893⟩,⟨Z2664,Z7322,Z2664,Z2664⟩⟩,⟨⟨Z483,Z4041,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),(R Z6818 u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),Z7590,(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z609,Z4558,Z609,Z609⟩,⟨(R u84 Z1434 84),Z5481,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2255,Z6936,Z2255,Z2255⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7804 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4850,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z7156,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,Z3803,Z334,Z334⟩,⟨Z1076,Z5017,Z1076,Z1076⟩,⟨(R Z1923 u69 69),Z6719,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2719,(R Z7379 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨Z1336,Z5371,Z1336,Z1336⟩,⟨Z2136,(R Z6858 u104 104),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z7637 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,Z4623,Z657,Z657⟩,⟨Z1485,Z5544,Z1485,Z1485⟩,⟨Z2323,Z6979,Z2323,Z2323⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4876,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨Z2590,Z7220,Z2590,Z2590⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u88 88),Z5201,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1969,Z6746,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7442 u88 88),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z552,Z4298,Z552,Z552⟩,⟨Z1366,Z5397,Z1366,Z1366⟩,⟨Z2194,Z6884,Z2194,Z2194⟩,⟨(R u121 Z3047 121),(R (R Z7692 u88 88) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z690,Z4675,Z690,Z690⟩,⟨(R u126 Z1545 126),Z5712,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),(R Z7012 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3696,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z4931,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1829 36),Z6130,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2640,(R Z7267 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z456,Z3939,Z456,Z456⟩,⟨(R u71 Z1171 71),Z5280,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z6775 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2854 120),(R Z7508 u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z571,Z4383,Z571,Z571⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z6900,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z7751,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),Z4746,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1633 96),Z5748,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2432,(R Z7048 u104 104),Z2432,Z2432⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u79 79),Z4799,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1703 65),Z5797,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7124 u88 88) u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z3762,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z4962,Z1044,Z1044⟩,⟨Z1898,Z6578,Z1898,Z1898⟩,⟨(R u36 Z2669 36),Z7335,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z487,Z4082,Z487,Z487⟩,⟨(R u121 Z1279 121),Z5323,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z6827,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2945 57),Z7594,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,Z4571,Z631,Z631⟩,⟨(R u84 Z1440 84),Z5489,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u36 Z2259 36),Z6953,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3317,(R (R Z7823 u104 104) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z871,Z4857,Z871,Z871⟩,⟨Z1758,Z5838,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z7168 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3809,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z5027,Z1088,Z1088⟩,⟨Z1931,Z6725,Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7393 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z535,Z4239,Z535,Z535⟩,⟨Z1340,Z5377,Z1340,Z1340⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6864 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7648 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4642,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),Z5557,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,(R (R Z6987 u88 88) u104 104),Z2334,Z2334⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z4884,Z915,Z915⟩,⟨(R Z1816 u100 100),Z6002,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2608,Z7231,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨(R Z1974 u104 104),Z6752,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7463 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z556,Z4307,Z556,Z556⟩,⟨Z1378,Z5403,Z1378,Z1378⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7713 u88 88) u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z696,Z4695,Z696,Z696⟩,⟨Z1565,Z5721,Z1565,Z1565⟩,⟨(R u126 Z2393 126),(R Z7018 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩⟩,⟨⟨⟨Z267,Z3712,Z267,Z267⟩,⟨(R u84 Z1005 84),Z4941,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u36 Z1833 36),(R Z6154 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2647,(R Z7274 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z464,Z3983,Z464,Z464⟩,⟨(R (R Z1203 u20 20) u32 32),Z5292,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2019 71),(R Z6789 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),(R Z7520 u88 88),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z577,Z4402,Z577,Z577⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨Z2243,Z6907,Z2243,Z2243⟩,⟨(R u126 Z3206 126),(R (R Z7759 u104 104) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z758,Z4769,Z758,Z758⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5759,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u127 Z2441 127),Z7075,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4806,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5805,Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z7132 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4977,Z1054,Z1054⟩,⟨Z1903,(R Z6634 u104 104),Z1903,Z1903⟩,⟨(R u84 Z2696 84),(R Z7339 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z491,Z4103,Z491,Z491⟩,⟨Z1302,Z5334,Z1302,Z1302⟩,⟨(R u121 Z2117 121),Z6840,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z7608 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4590,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5495,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6963,Z2295,Z2295⟩,⟨Z3326,(R Z7829 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4863,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z5845,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z7195,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z342 7),Z3825,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5037,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6731,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,Z7409,Z2758,Z2758⟩⟩,⟨⟨(R Z544 u79 79),Z4271,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨Z2171,Z6868,Z2171,Z2171⟩,⟨(R u57 Z3020 57),(R Z7669 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z681,Z4651,Z681,Z681⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5568,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2344 u125 125),Z6994,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3661,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z940 u20 20),Z4890,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1821 36),Z6030,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2619,(R Z7241 u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z6759 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7472,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z560,Z4342,Z560,Z560⟩,⟨Z1385,Z5413,Z1385,Z1385⟩,⟨Z2213,Z6892,Z2213,Z2213⟩,⟨Z3071,(R (R Z7727 u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z702,Z4714,Z702,Z702⟩,⟨(R u96 Z1581 96),Z5732,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z7026,Z2402,Z2402⟩,Z3445⟩⟩,⟨⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R u84 Z1012 84),Z4945,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1837 36),Z6322,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2655,(R Z7285 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z472,Z4006,Z472,Z472⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨(R Z2024 u104 104),Z6799,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2865 127),(R Z7547 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z593,Z4415,Z593,Z593⟩,⟨(R u96 Z1421 96),Z5468,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u36 Z2247 36),Z6919,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7765 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z781 u32 32),Z4778,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5769,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2459,(R Z7084 u88 88),Z2459,Z2459⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32371 ok32371)
