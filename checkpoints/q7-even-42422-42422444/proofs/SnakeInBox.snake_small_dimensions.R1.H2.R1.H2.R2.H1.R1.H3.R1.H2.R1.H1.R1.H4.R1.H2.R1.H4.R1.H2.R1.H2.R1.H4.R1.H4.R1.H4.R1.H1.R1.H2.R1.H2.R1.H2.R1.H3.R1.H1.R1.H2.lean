import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 53328528793629) (lf 15033171996) (lf 53328528793629) (lf 53328528793629)) (node (lf 42336231399437) (lf 1144046255204073544) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 7674566191972782178324) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10268778629) (lf 128652189450268) (lf 10268778629) (lf 10268778629)) (node (lf 15637717129) (lf 1035940071326973996) (lf 15637717129) (lf 15637717129)) (node (lf 5704933443) (lf 9150639028225121796196) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 7453367393773962166294) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 116557561364552) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368537) (lf 7674521149379438624776) (lf 14564368537) (lf 14564368537)) (node (lf 3260687) (lf 7969759141945038684196) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 112160387203096) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412161093) (lf 8634085132875273601078) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 5682272791614206427148) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 127556637278278) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 1008894837821472912) (lf 1144030862041055260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 7453277320681902964756) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1080987063388209196) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 909804098797781004) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 7674566195271317061658) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1035944471856726100) (lf 12013756563) (lf 12013756563)) (node (lf 20938948662) (lf 126458467762266) (lf 20938948662) (lf 20938948662)) (node (lf 122610245066907) (lf 7305649318299359805448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7674755353052736733222) (lf 3293467) (lf 3293467))) (node (node (lf 972865490711134344) (lf 8486322012608304431128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8412670172895966150788) (lf 1026932871938015290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520133) (lf 6272613637970259607564) (lf 59930162520133) (lf 59930162520133)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 83572212203544) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404707) (lf 15033172012) (lf 55528357404707) (lf 55528357404707)) (node (lf 14966972619) (lf 9371972926716181774420) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662171728) (lf 1044953870738587668) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 14967054487) (lf 909831586185822270) (lf 14967054487) (lf 14967054487)) (node (lf 69826438225983) (lf 7453340374375221149722) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 1053967666459263076) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292335) (lf 128658296356966) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357382577569822) (lf 7969876220142187741192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 127554758230058) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 8265060162915189489688) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 1053954470104891464) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 7453340366678639755276) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987))) (node (node (node (lf 73735) (lf 1080947482513244184) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 112155286781996) (lf 12282290339) (lf 12282290339)) (node (lf 101553901350691461298454544) (lf 8855464095949909688410) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007715) (lf 6272631657866327261206) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 954863185889493046) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 16107044922) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568218308758) (lf 5903624711100845686792) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3350935) (lf 7453250305681208459296) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 83567715778584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6644359235) (lf 1080963973643829302) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 5534689831825006821388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227961) (lf 909831585716060222) (lf 3227961) (lf 3227961))) (node (node (lf 4228112411) (lf 9150593950447406153752) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1035951066443415624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108012517094375590) (lf 7674521155976508391444) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424613)))) (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 53328528744465) (lf 16107044892) (lf 53328528744465) (lf 53328528744465)) (node (lf 12249124497688531386380) (lf 8855392030659290234956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15772434602) (lf 720657311621971988) (lf 15772434602) (lf 15772434602))) (node (node (lf 106507) (lf 360459) (lf 106507) (lf 106507)) (node (lf 127555161342088) (lf 1144026463994478636) (lf 127555161342088) (lf 127555161342088)) (node (lf 1745107) (lf 9150639029324633423974) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 7674755344256643710998) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 128652189450312) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 136353133035596) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 6272586614173472079880) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 1044931881579446308) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 125354526933016) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926090784102505085681668) (lf 8486529194683838267446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 6493929530858903093260) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 8191327257303536304202) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1144039658134208540) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 9150639015030982262860) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 7305793440084505690132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918813498284261508) (lf 13691347020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 1144039658134208556) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 765696606900404250) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712122600) (lf 7969732114849716273178) (lf 16712122600) (lf 16712122600))) (node (node (lf 46731190509587) (lf 1144030862913814612) (lf 46731190509587) (lf 46731190509587)) (node (lf 32439015923739) (lf 139652607492186) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489179290) (lf 7453232278088559411208) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490077) (lf 909818391576526886) (lf 3490077) (lf 3490077))) (node (node (lf 32437539397651) (lf 9371765728147973521432) (lf 32437539397651) (lf 32437539397651)) (node (lf 56629748359235) (lf 1117009263874179130) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076771388835266596) (lf 7969714092754625363980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 83571943997464) (lf 4630814725) (lf 4630814725)) (node (lf 1315106069256880132) (lf 16107044908) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412365) (lf 9371981933915436531796) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 6125012669280108625942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302667) (lf 16107266160) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 936857582399258694) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544365527102) (lf 7453376403172240179226) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84022336846697872777953286) (lf 1053968765970890854) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325151) (lf 131957099724906) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195679) (lf 7674737322161552801800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 7674755358550294872112) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 9150503878454858579992) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 1008922871206674504) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012120989734) (lf 7969903243938975268876) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3162463))) (node (node (node (lf 1122439) (lf 9328492572) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 112155286896684) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353741) (lf 9150639022727563657306) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 7674593214670058078230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473609) (lf 1026920779927552054) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 14227767368) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 7231790284410349322248) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 1044942876427452448) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 10200907800) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 8486421108292781178934) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 6124985642184786214924) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 7674755369545411149892) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 9150638986443679940632) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 1144037459110920264) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803303) (lf 6125012668180596998164) (lf 136905372803303) (lf 136905372803303)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 10625756950164884619280) (lf 1080963973643681820) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713566560397) (lf 9150566957436944203852) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 7453232284685629177876) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155211) (lf 125353654517804) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1117009263874179116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 9150666053121420951658) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 1044949472826228758) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 1026932874555457612) (lf 5570256915) (lf 5570256915)) (node (lf 855784546461073558) (lf 125358553464916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454554264) (lf 7453178234893030866952) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227927) (lf 7674755351953225105444) (lf 3227927) (lf 3227927))) (node (node (lf 119307280507017) (lf 136349643374616) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377247941) (lf 9371981917422762115126) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1044917586317459468) (lf 15369789603) (lf 15369789603)) (node (lf 3375433) (lf 127557308366928) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1117024657037197340) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 8191237155624174780436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 14630871130) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1117021358502264876) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 765699905435287584) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040507) (lf 7305676349792728727578) (lf 1040507) (lf 1040507))) (node (node (lf 83418980732527781374738436) (lf 1053962168901124186) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 7453250292487068925960) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7453340383171314171946) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 954846689523990552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 1080987063388209210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1044925282898968588) (lf 128108474179749) (lf 128108474179749)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1008889885857349639) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 918834384642424876) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 9150666041026793046100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16174940336) (lf 7453178242589612261398) (lf 16174940336) (lf 16174940336))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 589882) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 127557845344344) (lf 14966907031) (lf 14966907031)) (node (lf 17114579134) (lf 1044946174559731738) (lf 17114579134) (lf 17114579134))) (node (node (lf 10256632915856606773254) (lf 1080992562758418538) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819243169) (lf 139654083887216) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862863) (lf 7969903241739952013320) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 909823889134665776) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 8855392002071987912728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852041) (lf 1117009263874179144) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608413863) (lf 7969930265536739541004) (lf 128108608413863) (lf 128108608413863)) (lf 3375457))) (node (node (node (lf 1122313) (lf 100064886702108) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 125351037042732) (lf 11879637157) (lf 11879637157)) (node (lf 1080987069898670284) (lf 8855464099248444571744) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859795) (lf 7969759134248457289750) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1144014370239397942) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 15435874376) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7969660047360073564168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 8191264183819008819232) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 954846689523761176) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 8486457137089800208438) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 7231790286609372577804) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 127556503060548) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 136347495268380) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 1053968763756265544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145189) (lf 7453178241490100633620) (lf 16175145189) (lf 16175145189)) (lf 3441003)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 136347495497756) (lf 15100813471) (lf 15100813471)) (node (lf 936861435992506508) (lf 9150593979034708475980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194661) (lf 7453250299084138692628) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 139647305891884) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 1053962166686400556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 909801899371872264) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 6272613645666841002010) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 1144026464867303500) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 136353669906516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844703002698) (lf 7453205256490795139080) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162395) (lf 7453340380972290916390) (lf 3162395) (lf 3162395))) (node (node (lf 119307817394313) (lf 7527091320773662916632) (lf 119307817394313) (lf 119307817394313)) (node (lf 1026937276964839618) (lf 119852807815226) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 7231817308207136849932) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 589868) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 7969903248337021779988) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385055) (lf 15033524320) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 12214288438) (lf 7449485359) (lf 7449485359)) (node (lf 14564352199) (lf 936839990213214246) (lf 14564352199) (lf 14564352199)) (node (lf 1007725) (lf 7453277323980437848090) (lf 1007725) (lf 1007725))) (node (node (lf 83572884127876) (lf 1053965467436007520) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732412989545260630046) (lf 128658162139236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451407) (lf 7969849198544423469064) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 7969903260431649685546) (lf 3227941) (lf 3227941))) (node (node (lf 86871821664394) (lf 1080947480969412632) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503777987) (lf 1144050653250650170) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 1044928581433901068) (lf 125909249589412) (lf 125909249589412)) (lf 3227993))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 1053942375476805676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007735) (lf 6272613643467817746454) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 17046790270) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 15033172026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999917878626533526) (lf 7231754255613330292744) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227907) (lf 972862189290061850) (lf 3227907) (lf 3227907))) (node (node (lf 10671562903) (lf 1144046256076603504) (lf 10671562903) (lf 10671562903)) (node (lf 4765294659) (lf 1080963973643714614) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 1044949471886704648) (lf 17114587343) (lf 17114587343)) (node (lf 3309873) (lf 7674755366246876266558) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 8486484142194890063896) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 1053962166686400584) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185963174) (lf 5903633724897170210836) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 119856096296988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 954875276826345516) (lf 15637815463) (lf 15637815463)) (node (lf 1080987069898670224) (lf 9371999954911015813216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 991349) (lf 1044931880639922198) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 131950724382778) (lf 14026940557) (lf 14026940557)) (node (lf 4228309031) (lf 17046683720) (lf 4228309031) (lf 4228309031)) (node (lf 12691792317210304249880) (lf 5903633718300100444168) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293453) (lf 1044949473497317408) (lf 3293453) (lf 3293453))) (node (node (lf 1677893641) (lf 1116976278525018136) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 123709958062240) (lf 7969660049559096819724) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277119) (lf 7969930297422576746566) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 589852) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 1080992560946430024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 6272613642368306118676) (lf 1925227) (lf 1925227)) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 18143888220177) (lf 15301640220) (lf 18143888220177) (lf 18143888220177)) (node (lf 59928551710733) (lf 1144050653250650184) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609002) (lf 7969714097152671875092) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10268844169) (lf 131950724382748) (lf 10268844169) (lf 10268844169)) (node (lf 15637815433) (lf 1053954470104891436) (lf 15637815433) (lf 15637815433)) (node (lf 5704933395) (lf 9150666049822886068324) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 7674728322658879438870) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 119856096297032) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 126457528238156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1044928583044513828) (lf 3293455) (lf 3293455))) (node (node (lf 5972959257) (lf 116558433779736) (lf 5972959257) (lf 5972959257)) (node (lf 55530505183301) (lf 8855446061760190873654) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7969930299621600002122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1035947767908483100) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 7969786154746709934100) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 1138746) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416811) (lf 1053967664244621356) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308434414017740820) (lf 936825696159399948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147481) (lf 7969714100451206758426) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161240211) (lf 1053958870366240852) (lf 14161240211) (lf 14161240211)) (node (lf 171531867439128) (lf 128657491050586) (lf 171531867439128) (lf 171531867439128)) (node (lf 122610245001371) (lf 7453223270889304653832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7969903258232626429990) (lf 3375389) (lf 3375389))) (node (node (lf 972865490711117960) (lf 8633895965198249279512) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276964839556) (lf 1053954470104891450) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 55531981545509) (lf 7231844329804901122060) (lf 55531981545509) (lf 55531981545509)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 15301640236) (lf 55528357404677) (lf 55528357404677)) (node (lf 14966972615) (lf 8634112170965712289876) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171696) (lf 972858890755178516) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 16577667271) (lf 909831586588475454) (lf 16577667271) (lf 16577667271)) (node (lf 14093884496544902529118) (lf 7674701303260138422298) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558434312324) (lf 1080989264223535204) (lf 116558434312324) (lf 116558434312324)) (node (lf 12819292319) (lf 131956831289446) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 1044942874816839688) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 7453340386469849055280) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 8412634115505134338072) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 1080976068271767624) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 7453367388276404027404) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755))) (node (node (node (lf 188423) (lf 1116976279532273688) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 125351036928044) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573325) (lf 9371972930014716657754) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007699) (lf 6493992586751244533782) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 981884783653765174) (lf 3288473613) (lf 3288473613)) (node (lf 1450129) (lf 16643981370) (lf 1450129) (lf 1450129)) (node (lf 1777753) (lf 6124985639985762959368) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7453277327278972731424) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 954846689523630104) (lf 1253401) (lf 1253401)) (node (lf 97322144410151951708749891) (lf 1116992771199664182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277113) (lf 7674737355146901635140) (lf 3277113) (lf 3277113))) (node (node (lf 6375596059) (lf 8486529178191163850776) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 1053965465221333064) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404901) (lf 7969669061156398088212) (lf 132506789404901) (lf 132506789404901)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 10625473221738958618640) (lf 16643981340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12249124496039062568972) (lf 9150539935839179931724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772237994) (lf 6272631656766815633428) (lf 15772237994) (lf 15772237994))) (node (node (lf 221195) (lf 1138732) (lf 221195) (lf 221195)) (node (lf 127555161325704) (lf 1026937269984591916) (lf 127555161325704) (lf 127555161325704)) (node (lf 14698586323) (lf 9371999958209550696550) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 7969903249436533407766) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 139647037456456) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493337) (lf 6493947543058389352456) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 7453340379872779288612) (lf 3227925) (lf 3227925))) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289283) (lf 8634103147273783115830) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1044953874765119568) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 1117019159478976540) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 9371999943915899535436) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 7453367392674450538516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112159850864778) (lf 14228185172) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926672416781) (lf 1053968763756265516) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 909811794976522266) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712122584) (lf 7453232287984164061210) (lf 16712122584) (lf 16712122584))) (node (node (lf 46731190542357) (lf 1008926172627337306) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 125359358771296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410617757850) (lf 7674593206973476683784) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 7453277332776530870314) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 1026904284635545624) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151028807) (lf 1026940568519524410) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382180388) (lf 1044923083875680268) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 83572212432920) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 16643981356) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434573) (lf 8855491114249139077204) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175136976) (lf 6272586621870053474326) (lf 16175136976) (lf 16175136976))) (node (node (lf 1433739) (lf 16643981319) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 972891876573773904) (lf 14967005335) (lf 14967005335)) (node (lf 17114775774) (lf 7674755346455666966554) (lf 17114775774) (lf 17114775774))) (node (node (lf 10256524826167014998022) (lf 1080990363735162982) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1144019320927797406) (lf 136355146301546) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321423) (lf 7969885227341442498568) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 7969903263730184568880) (lf 3244331) (lf 3244331))) (node (node (lf 10477894764999764770828) (lf 8265096191712208519192) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933703852101) (lf 1026937269984591944) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643271) (lf 8191264172823892541452) (lf 128108608643271) (lf 128108608643271)) (lf 3277151))) (node (node (node (lf 1237127) (lf 1105948) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 116553870278700) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 9371999951612480929882) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 1044926383081701398) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 1053942377691824182) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 14630469704) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 7305577260705321746440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7453376406470775062560) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 819738698689380376) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 8855355989767643299894) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 6272559594774731063308) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440955) (lf 7969930296323065118788) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 9372062965723380514840) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 1035953265466703944) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145191) (lf 6272586620770541846548) (lf 16175145191) (lf 16175145191)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 10625756950164750401552) (lf 1144014369366392860) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 747678909386244116) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 128652189450284) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 1144030862041055276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 9372026982006338224234) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 936831193247776790) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1035940073810214988) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 126458065109076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 7969687068957837836296) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7969903257133114802212) (lf 3277079) (lf 3277079))) (node (node (lf 88520954912905) (lf 139648178307096) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 8855491097756464660534) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (lf 3408201))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1144050653250650140) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8634058127770183745620) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324303) (lf 7453376399873705295892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 15033171975) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1117024657037197356) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 909815093511405600) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007723) (lf 7453250302382673575962) (lf 1007723) (lf 1007723))) (node (node (lf 10182981044251920580612) (lf 1144034161448697946) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 7969759126551875895304) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7453367404769078444074) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1008889885857742872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736542807803314182) (lf 1080989262411497530) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127558718603460) (lf 7453232280287582666764) (lf 127558718603460) (lf 127558718603460)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 1008889888475185176) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 954863182198259756) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750395977) (lf 9372026969911710318676) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506722107568) (lf 7969687076654419230742) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 13690830906) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 5460866824533992112136) (lf 16577716375) (lf 16577716375)) (node (lf 3162371) (lf 909811794506760218) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 1117021359777448042) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450145) (lf 139654620758136) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 8191264170624869285896) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 1044953872617635888) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 9150539907251877609496) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12101460469257547055112) (lf 1144030862041055304) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 127008828350631) (lf 1044949472155140108) (lf 127008828350631) (lf 127008828350631)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 9328721948) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 128649974579244) (lf 11208532105) (lf 11208532105)) (node (lf 1008921229322190992) (lf 9150612004428334268512) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 1044928582104989718) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 9328721978) (lf 9731940489) (lf 9731940489)) (node (lf 100067571941522) (lf 15704342600) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287234073) (lf 8191020976244990836744) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 1044946174962384928) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 1008889885857513496) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 8855392018564662329398) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7305577262904345001996) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162431) (lf 7674755370644922777670) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 139646432804892) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 1080990361923141704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 7674539170375017906196) (lf 16712016101) (lf 16712016101)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 1026932871938015260) (lf 10805780625) (lf 10805780625)) (node (lf 114362968260748) (lf 9371954907919625748556) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194637) (lf 7969759133148945661972) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654538793098) (lf 1080983764853276716) (lf 128654538793098) (lf 128654538793098)) (node (lf 46734814781461) (lf 909801899774525448) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 7010483408616565243930) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 1044923083607244808) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195163) (lf 1044939578295173158) (lf 3195163) (lf 3195163))) (node (node (lf 720660063086346376) (lf 7822239225953552613400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954875284410613892) (lf 131948912115770) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 1138695) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 13690830892) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 8191264177221939052564) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 12214403126) (lf 3154468903) (lf 3154468903)) (node (lf 14564352151) (lf 909820591069544490) (lf 14564352151) (lf 14564352151)) (node (lf 208915397509228) (lf 7969786158045244817434) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 954846693886673028) (lf 1144037459983581280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719070832476190) (lf 131956697071716) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451359) (lf 7305793433487435923464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 8191264189316566958122) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 1116976278525247512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503843527) (lf 981896874993221704) (lf 15503843527) (lf 15503843527)) (node (lf 127558718357668) (lf 7453277316283856453644) (lf 127558718357668) (lf 127558718357668)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 1035911486239457304) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1080963973643681836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553310987325458780586000) (lf 9371954915616207143002) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7453205264187376533526) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 100064618414134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369155862660497424) (lf 15301640250) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568621060246) (lf 7453115184498247565320) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3252619) (lf 127553684488218) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 1144050654123114616) (lf 12282175639) (lf 12282175639)) (node (lf 5033730115) (lf 954863182198407222) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 936823496666382344) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 7969903271426765963326) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 8412724187497681911832) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 1080983764853276744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044962122311188646) (lf 6272568606372032331796) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 123154631229468) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 981896874993221676) (lf 15637733513) (lf 15637733513)) (node (lf 1080987069898653840) (lf 9150666047623862812768) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958565) (lf 7453340372176197894166) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 136348770959418) (lf 10805715081) (lf 10805715081)) (node (lf 4228309015) (lf 116561923440716) (lf 4228309015) (lf 4228309015)) (node (lf 12691900407449987481624) (lf 7231799291609604079624) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162383) (lf 1044953871543894048) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 100065759117336) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715075) (lf 9371927874227233570870) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709957996704) (lf 8191020978444014092300) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 1044949476047454278) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 13690830876) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 1117021358502264904) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 7010483405318030360596) (lf 61030211084331) (lf 61030211084331)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 15435874332) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 8191075026037589147668) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 684626317392527492) (lf 136348770959388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96768164659336) (lf 1080976068271767596) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107586627) (lf 9372026978707803340900) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 7453376400973216923670) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 123154631229512) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 128656551526476) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 1044917586049024008) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 7453277329477995986980) (lf 3326223) (lf 3326223))) (node (node (lf 5972893705) (lf 119856968712216) (lf 5972893705) (lf 5972893705)) (node (lf 55531042054213) (lf 9150593966940080570422) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 6124994649384040972300) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 1044949476315889738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1026943867054456860) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 7453340371076686266388) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112709673787525) (lf 1105992) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 1080989262411497516) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486509076) (lf 936825696562053132) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988264583256) (lf 7305649328194964455450) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 1117009263874179079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20938948632) (lf 131956025983066) (lf 20938948632) (lf 20938948632)) (node (lf 122060489244874) (lf 738665113061720072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391773) (lf 8191264187117543702566) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 8855256894083166552088) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1080976068271767610) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 7453205258689818394636) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 10201686040) (lf 4630618117) (lf 4630618117)) (node (lf 1315075282931302404) (lf 15435874348) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 5903651740395191353366) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 15704612970) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 14564253847) (lf 127556100464702) (lf 14564253847) (lf 14564253847)) (node (lf 14093884496544902529086) (lf 7969849208440028119066) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 136354877866086) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195727) (lf 882780301137838088) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 7453367408067613327408) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 8486421091800106762264) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852103) (lf 1117004865827602504) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208364209366475784230) (lf 7453376395475658784780) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3490139))) (node (node (node (lf 319495) (lf 1143997877296545816) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 131948912001068) (lf 12282355879) (lf 12282355879)) (node (lf 132505178595533) (lf 9150621008329054142554) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 7453223278585886048278) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1008906381418037302) (lf 5435957261) (lf 5435957261)) (node (lf 1974449) (lf 17046683706) (lf 1974449) (lf 1974449)) (node (lf 53332287332425) (lf 6272559592575707807752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 7453340377673756033056) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1026904284635299864) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 5903624713299868942348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309881) (lf 7969885260326791331908) (lf 3309881) (lf 3309881))) (node (node (lf 4228112407) (lf 8634103130781108699160) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 1080987063388209224) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835916005) (lf 675621315348185108) (lf 136904835916005) (lf 136904835916005)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 17046683676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124497688531337228) (lf 9371900864724097204300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 129207784521898) (lf 6493992585651732906004) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 352267) (lf 9328721964) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1053958868151468076) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 9150666050922397696102) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 1044946174291296278) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 139647305891912) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 119860995244116) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762026649) (lf 7010456377123196321800) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 7453367401470543560740) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929289) (lf 128653061865496) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 8855464076158700388406) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 7453160222693544607756) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 972891876104011856) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1080992560946429980) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 7674728321559367811092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112159649513604) (lf 14228217940) (lf 112159649513604) (lf 112159649513604)) (node (lf 11068532859376786292772) (lf 1080990361923141676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118761551708356) (lf 909811795379175450) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905708339416) (lf 7969741122048971030554) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46731190509573) (lf 1026940571136852058) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 7969741112153366380552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 7969786166841337839658) (lf 3178785) (lf 3178785))) (node (node (lf 32437673615379) (lf 1116976278525132824) (lf 32437673615379) (lf 32437673615379)) (node (lf 56630151012419) (lf 1117012562409111610) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474425509) (lf 7453223273088327909388) (lf 128108474425509) (lf 128108474425509)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 954846692946640920) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 17046683692) (lf 15369281669) (lf 15369281669)) (node (lf 53331750412361) (lf 9150639019429028773972) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175136944) (lf 6493947550754970746902) (lf 16175136944) (lf 16175136944))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 127557308473424) (lf 14161600663) (lf 14161600663)) (node (lf 17114775742) (lf 7969903251635556663322) (lf 17114775742) (lf 17114775742))) (node (node (lf 10256632912558071889926) (lf 1117019160754192486) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564849) (lf 139653681234026) (lf 1564849) (lf 1564849)) (node (lf 17114603743) (lf 1044943974328483848) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 8191264192615101841456) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 8412670144302153367576) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120437257) (lf 1053958868151468104) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643239) (lf 1044946173620207628) (lf 128108608643239) (lf 128108608643239)) (lf 3318163))) (node (node (node (lf 1368199) (lf 229387) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 119852807815212) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 9372063002007264231514) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 6494019608349008805910) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1080963975456096310) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 15033172040) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 7453151213295266594824) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 7674755349754201849888) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 83567715909656) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 9371864823832450269238) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 6493920523659648335884) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473723) (lf 1044949475913236548) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 360476) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 1117018059967332424) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 7010456383720266088468) (lf 16712016103) (lf 16712016103)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 10805829785) (lf 123151745351708) (lf 10805829785) (lf 10805829785)) (node (lf 114362968260804) (lf 8486511192379956658252) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315742797) (lf 6494019607249497178132) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 131950724382764) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 1026940568519524396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 9372063010803357253738) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 1044953870872805398) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1053954472319729740) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 128657088397396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909905947) (lf 1044919785072312328) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 7453250308979743342630) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394325) (lf 819738698957897752) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311429) (lf 9371999931821271629878) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (lf 3457353))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 12214255660) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 7674737328758622568468) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647185) (lf 15033491552) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1144046255204073516) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 909815093914058784) (lf 118761551593620) (lf 118761551593620)) (node (lf 1007707) (lf 7969759136447480545306) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235091) (lf 1026943869671735392) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576148511) (lf 139653010145376) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034719) (lf 7453277314084833198088) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293473) (lf 7453376411968333201450) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897477251082) (lf 1026904284635660312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736546106405347334) (lf 1144039658134208570) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127558718603428) (lf 7453250294686092181516) (lf 127558718603428) (lf 127558718603428)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 1008889885857349643) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 1008906378532012076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843418185) (lf 9372062998708729348180) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 1044919786011836438) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (node (lf 62125695688749) (lf 14227767354) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577519767) (lf 6051162634893771505672) (lf 16577519767) (lf 16577519767)) (node (lf 3187075) (lf 936833392271032346) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 1144042957541720170) (lf 10268893331) (lf 10268893331)) (node (lf 12752126112) (lf 981884780365168694) (lf 12752126112) (lf 12752126112)) (node (lf 17114587355) (lf 909801898902110216) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 7453367415764194721854) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 9371900836136794882072) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039078920) (lf 1026940568519524424) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805189808295) (lf 1044953870201716748) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 9739988966106397196292) (lf 112159514787868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 131948912115756) (lf 15637733541) (lf 15637733541)) (node (lf 1080978823360118928) (lf 9371972933313251541088) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 7453277321781414592534) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 125353654517818) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 16107044936) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 666607519023661064) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 909815093041643552) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 1026904284635430936) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 7453151215494289850380) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 7969903275824812474438) (lf 3211583) (lf 3211583))) (node (node (lf 12819095707) (lf 12214255644) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 1117019159478976584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712081641) (lf 7969687075554907602964) (lf 16712081641) (lf 16712081641)) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 1117004865827602460) (lf 15100813465) (lf 15100813465)) (node (lf 112713499443340) (lf 8634103159368411021388) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194605) (lf 765693307895758868) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 12214255627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128654337392778) (lf 1117012562409111596) (lf 128654337392778) (lf 128654337392778)) (node (lf 48933972254741) (lf 882782501033508876) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7231844337501482516506) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 1026937272601968724) (lf 12013723795) (lf 12013723795)) (node (lf 8120623129) (lf 123159932829786) (lf 8120623129) (lf 8120623129)) (node (lf 12765696388194831515674) (lf 6125057697579801018376) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244315) (lf 7453367402570055188518) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134356) (lf 8264961083723387158552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026932878448541828) (lf 136347495497786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 7674539165976971395084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 83572212072472) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 14227767340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 8855464092651374805076) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 7969930269934786052116) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 14967054535) (lf 909820591472197674) (lf 14967054535) (lf 14967054535)) (node (lf 2089087) (lf 7231979445490303877146) (lf 2089087) (lf 2089087))) (node (node (lf 116558434312338) (lf 1035953267681312868) (lf 116558434312338) (lf 116558434312338)) (node (lf 11732696719070564040734) (lf 136354743648356) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913153249393756454942) (lf 7453367386077380771848) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 1044946175633473578) (lf 3211559) (lf 3211559))) (node (node (lf 119857371897994) (lf 1143997876692123672) (lf 119857371897994) (lf 119857371897994)) (node (lf 1035941177349128326) (lf 1026932871938015304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 1035911486507892760) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1116992771199516716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901283135817486237712) (lf 8486529214475047567450) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 100064886849590) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 15435874362) (lf 1450159) (lf 1450159)) (node (lf 1108004269683425430) (lf 7674476113383164837896) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293443) (lf 7453223284083444187168) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 83565836730392) (lf 12282159251) (lf 12282159251)) (node (lf 5570601027) (lf 1008906378532159542) (lf 5570601027) (lf 5570601027)) (node (lf 9371954918371161129118) (lf 1044953869933281288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178809) (lf 8191264200311683235902) (lf 3178809) (lf 3178809))) (node (node (lf 6375612447) (lf 8486511163792654336024) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 1117012562409111624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 7231799298206673846292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461))) (node (node (node (lf 9740205143287027277830) (lf 125353654517788) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 1008918473160097836) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1044939577221431318) (lf 958549) (lf 958549))) (node (node (lf 11879456905) (lf 112155286896647) (lf 11879456905) (lf 11879456905)) (node (lf 3691307031) (lf 119860458373196) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 7305586267904576503816) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 7453232293481722200100) (lf 3211535) (lf 3211535))) (node (node (lf 5972893717) (lf 10201022488) (lf 5972893717) (lf 5972893717)) (node (lf 46734412128323) (lf 8412724203990356328502) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 1044916486805815308) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 936857581526843462) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 14227767324) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1144042956669141064) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 7231844334202947633172) (lf 61030076604459) (lf 61030076604459)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (node (lf 53328528777233) (lf 15704342556) (lf 53328528777233) (lf 53328528777233)) (node (lf 12249124497688531386436) (lf 8634031101774372962380) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15772434634) (lf 1044923084412551188) (lf 15772434634) (lf 15772434634))) (node (node (lf 1138699) (lf 139647305891868) (lf 1138699) (lf 1138699)) (node (lf 127555161342116) (lf 1117004865827602476) (lf 127555161342116) (lf 127555161342116)) (node (lf 6107586579) (lf 8855491124144743727206) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 126452897726536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 131955086458956) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 6051225685288554807304) (lf 16711884953) (lf 16711884953)) (node (lf 3178773) (lf 7969786163542802956324) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 123155503644696) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042086981) (lf 9371954895824997842998) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 6272568601973985820684) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 936859780550099018) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 1080989262411497500) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 8855491109851092566092) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 7969849205141493235732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 79174300680324) (lf 1138760) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403964941) (lf 1117018059967332396) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530389) (lf 693636813839089686) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708339416) (lf 7453223280784909303834) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 7231871349203642138632) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440925) (lf 1044946175365038118) (lf 3440925) (lf 3440925))) (node (node (lf 32437673631771) (lf 9150404799263056248856) (lf 32437673631771) (lf 32437673631771)) (node (lf 43435608825923) (lf 1053958868151468090) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134604257418382426148) (lf 7674566187574735667212) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 819738704393715736) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 15704342572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523156041) (lf 9150621005030519259220) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792527724592) (lf 6051225692985136201750) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 16577667223) (lf 936856482887630916) (lf 16577667223) (lf 16577667223)) (node (lf 14093884496544902398014) (lf 7453367395972985421850) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650343447) (lf 1144039659006836836) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 139653412798566) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 7453376393276635529224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7453376415266868084784) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 1144026463994478664) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400238163494748198) (lf 7674755338759085572108) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291))) (node (node (node (lf 581639) (lf 1143997877564981272) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 136347495383084) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353743) (lf 8855491117547673960538) (lf 132506252353743) (lf 132506252353743)) (node (lf 679987) (lf 7453232285785140805654) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1026920779659116598) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 13690830920) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 7010429355525432049672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7453367399271520305184) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 1116976278524887064) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 8412634131997808754742) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 1044943978355015748) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 8855464059666025971736) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 1117015860944044104) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 5903651739295679725588) (lf 15638257893) (lf 15638257893)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 1008906378532012060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082885) (lf 8412697194487219961932) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7453223277486374420500) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 119856096297004) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1080980466318344236) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 9372063008604333998182) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 7969930271034297679894) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 954875280517398604) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 7305604282303086018568) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211543) (lf 7453376408669798318116) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394327) (lf 131951596797976) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377182403) (lf 8855473083357955145782) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 999913473868283984) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 1117021358502264860) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 9372026965513663807564) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 7969876226739257507860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 14630838362) (lf 139275) (lf 139275)) (node (lf 11068532857727317475340) (lf 1080992560946429996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708308) (lf 747685506925772832) (lf 118761551708308) (lf 118761551708308)) (node (lf 16712007896) (lf 747682207921127450) (lf 16712007896) (lf 16712007896))) (node (node (lf 10182728842672787832836) (lf 1035947770391609434) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 128657893703776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1044931881982099498) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 918817891968155672) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 1144034160575987770) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 125909316706469) (lf 7969732107153134878732) (lf 125909316706469) (lf 125909316706469)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 981868290979348504) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 100060390408236) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434569) (lf 9371999948313946046548) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506722107568) (lf 7305604289999667413014) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (node (lf 16577716423) (lf 114357464580176) (lf 16577716423) (lf 16577716423)) (node (lf 140204243140798) (lf 8191264180520473935898) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256632915856673923078) (lf 1144040758518464614) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564833) (lf 136355548954736) (lf 1564833) (lf 1564833)) (node (lf 15101321375) (lf 7674755336560062316552) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 1044946176036126768) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 8634031073187070640152) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933166948361) (lf 1080980466318344264) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805324288199) (lf 909804097925365772) (lf 135805324288199) (lf 135805324288199)) (lf 3342687))) (node (node (node (lf 1630343) (lf 1138716) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 123151745351724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353681) (lf 8486529217773582450784) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 7453250300183650320406) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 15301640264) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 7674512142180183867400) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7969903254934091546656) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 918817891967926296) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7010429357724455305228) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506491) (lf 1044953873959813188) (lf 3506491) (lf 3506491))) (node (node (lf 12819112095) (lf 125351036813340) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 1144039658134208584) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803301) (lf 7231817312605183361044) (lf 136905372803301) (lf 136905372803301)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 131948912115740) (lf 123705863954585) (lf 123705863954585)) (node (lf 936861435992506508) (lf 8855446073854818779212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742765) (lf 7231889370199221420052) (lf 7315742765) (lf 7315742765))) (node (node (lf 1663115) (lf 136348770959404) (lf 1663115) (lf 1663115)) (node (lf 95668988559498) (lf 1035947767908483116) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 9372063014101892137072) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 6125039693076896153626) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 131955623329876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 7010483398720960593928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7453277330577507614758) (lf 3326231) (lf 3326231))) (node (node (lf 119307280490633) (lf 819738699897421848) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182341) (lf 9372026953419035902006) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 7010456379322219577356) (lf 15504007331) (lf 15504007331)) (lf 3195211))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 475180) (lf 15235080355) (lf 15235080355)) (node (lf 100949364644900102929465414) (lf 8634085149367948017748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 7674755343157132083220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 15033171979) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1144050653250650156) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 127554087198752) (lf 14967054547) (lf 14967054547)) (node (lf 1007675) (lf 7305703371390492999706) (lf 1007675) (lf 1007675))) (node (node (lf 117108257235077) (lf 1035951068926492768) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 7453340364479616499720) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 7674755355251759988778) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 1053925882802536472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106338197510) (lf 1117021358502264890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1044961022799544484) (lf 7969759128750899150860) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 1008889888743620632) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1026920777309929516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 8412724223781565628506) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 6125039690877872898070) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 17046683659) (lf 1695903) (lf 1695903)) (node (lf 1369121227842879504) (lf 14630469690) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568621060294) (lf 6493884492663606050824) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3195139) (lf 1044953871141240858) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 1117024658312331376) (lf 100615985504407) (lf 100615985504407)) (node (lf 1597507) (lf 1008906378532044854) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 7969930263337716285448) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 7453376422963449479230) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 8412697165899917639704) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 1035947767908483144) (lf 1663051) (lf 1663051)) (node (lf 1108013067185963206) (lf 5682272796012252938260) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3473761))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364508) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 136347495497772) (lf 11879637129) (lf 11879637129)) (node (lf 8855446076609906966672) (lf 9150639026026098540640) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 135255098540210) (lf 7969786155846221561878) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 128652189450298) (lf 11879456909) (lf 11879456909)) (node (lf 3691405351) (lf 16643981384) (lf 3691405351) (lf 3691405351)) (node (lf 66526426767385) (lf 5682272789415183171592) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 7969930276531855818784) (lf 3260685) (lf 3260685))) (node (node (lf 2214797333) (lf 1080947480969183256) (lf 2214797333) (lf 2214797333)) (node (lf 8338874188302428700867) (lf 9371900852629469298742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 7674512144379207122956) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244351) (lf 8191264204709729747014) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 475164) (lf 14966579355) (lf 14966579355)) (node (lf 8634058123378647646346) (lf 1144040757645852744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 693635713857699860) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1117009263874179100) (lf 15100813457) (lf 15100813457)) (node (lf 114362968211596) (lf 8855464088253328293964) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315693645) (lf 7231916391796985692180) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 12214951990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1026943867054456876) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623812) (lf 909804098395127820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023607) (lf 7453205266386399789082) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 14161207443) (lf 14161207443)) (node (lf 20938407960) (lf 125358956118106) (lf 20938407960) (lf 20938407960)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083))) (node (node (lf 972861642219094152) (lf 8412535036313332006936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276495052932) (lf 139646433034298) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7969687071156861091852) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 83571943768088) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 14630469676) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 1044949472692011028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 16577716441) (lf 127554758287402) (lf 16577716441) (lf 16577716441)) (node (lf 69826975227999) (lf 7305766421785276301338) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954846693886673028) (lf 1035953267949748324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357932668928030) (lf 7674728314962298044424) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227943) (lf 909820590599782442) (lf 3227943) (lf 3227943))) (node (node (lf 119857170497674) (lf 7822338305145354944536) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120453701) (lf 1035940071326974024) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 1044931879968833548) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 1053925885017407512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 1144014369366392876) (lf 11745419427) (lf 11745419427)) (node (lf 101553901350691461298487312) (lf 8634103167064992415834) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 1044923084546768918) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 15704342586) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568620961942) (lf 5534689829625983565832) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3318163) (lf 7453232291282698944544) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 10200776728) (lf 12282224791) (lf 12282224791)) (node (lf 5033746499) (lf 1035927976699035702) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 972852293685411848) (lf 1843297) (lf 1843297)) (node (lf 3211577) (lf 1044946176975650878) (lf 3211577) (lf 3211577))) (node (node (lf 2080595991) (lf 8855446045267516456984) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 1026943867054456904) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108013067185733798) (lf 7453160227091591118868) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3391845))) (node (node (node (lf 9731907717) (lf 126453166161948) (lf 9731907717) (lf 9731907717)) (node (lf 15637815461) (lf 1026932871938015276) (lf 15637815461) (lf 15637815461)) (node (lf 6107603027) (lf 9372063005305799114848) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7305793441184017317910) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 112159514787912) (lf 14026940553) (lf 14026940553)) (node (lf 7986405415) (lf 123158993305676) (lf 7986405415) (lf 7986405415)) (node (lf 16711885013) (lf 7453160220494521352200) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 7453250307880231714852) (lf 3244303) (lf 3244303))) (node (node (lf 2214797321) (lf 10201137176) (lf 2214797321) (lf 2214797321)) (node (lf 55531042021443) (lf 8486511180285328752694) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709555343520) (lf 666609718046916620) (lf 123709555343520) (lf 123709555343520)) (node (lf 3547567) (lf 1044953874094030918) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 14630469660) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1117024657037197384) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 7453205263087864905748) (lf 58830516477995) (lf 58830516477995)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p32173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7dc88f512d83da036a895c033074127ce15289f2a0a7414c14a512980a23eba887c065221d449e07d9058a24b03c421380bc8e031c0405e5123820a448621d80daa23f041488ec43d01b540f6035903ca2371e1437346e180c2023c37090f2a23312ac09d5117a19e084288ac35f21d541a683480bca2270aec81847878f0e1e5e4108796a223025416380da87eb025c1fa510f85f20972886c061017a1bec40f86e700f2001c81a506b8d8215023c4c0bd20d6052a37fc0bd0df61bfc40f88110dce1e2403b8009075d442e185834a87f3025c1fc510980da0b2406d510780fa429c108510183c2022c880510585f240c2881c301208944060878301214543fe14a8011036143f63128bfca1f700e405050f98abe14fa87bd0a50e9543ce211806106be43ca87ac06121e70f1c1d850efa1de02f2878c7a708b943be37f90a500f11b76030803d044e1b7414a47058e0a02f2876c06102d2052a875c5fd07c143a685287aaa1cf1bec05e5035a06a095a872c16f2089202e413880b0cd1438e030803d00e943861938338a1bf42943ab50dd82d2039c15a904580c241e43e6874304aa00440039044a0f30184377871520f141a6834825a8ef31fdc3bc50db8aca436605e904ba096084286bc7cd0e9d1e3e3be878e8dfb1bf405e50d5a14e082a869c10f0291434641a8769904e1da2867d06d0e6143363fb874ca1970a44864c09d218f1d3c3e686f8a18b1a042998ff4a187024407b9090a18308742bf46df8dbe1eb285fc98d162a04ac50346dd8e9e005c3e686dca17b1aec40a882710491b9637287b4a17711ec2b547bf904e1efa40bc819102d1c0e38180bc8f5f209c3d74fe18e8e3f8416b50b988d2194285bc1f5069542d602580f300d241fa859c2ed066e0cb2858c0f520c520c64198831202142be0799064a057030c064902aa0a702f48298748a15b207c3a350ab845216fc12e50a990221cfa853c731214b2044375509d80ca4272851c063017a41ac0a8476790661d9a850c0d70695427e3a4907505b1427601d8074a13720843794fa78cd21aec7d388088d8f425c36350998cf2404484bc6bb1f4e20c284acf990fb9424e07c909180aa029a847c08d00ca08a484082910e7a42364108748a0d341a439f508b80ca4202844c3831fa14196048804b014d1b863c786df817a1b8438246d58e761d0c36a86df0dce1e3483250878dfe02f2832d06500f142164088788a1071d0c3e6878ca10308a412b507f82c6021283ec35f076d41ee0b790609fb701347ed46db80c603a40b780bd0df61bfc36a86db0dce1c4483cc075000a052283bc09d05ae1bcc83ac8210ea941ce04b90718872036a837d06b0179419e83380bca0db2044388506b8e2241a640886fea0cf1c047eb81488eb31b7c3ac506580120ec2831c09120551c3640f870ca0c301d4816c0bd205a1b9a82fc7f70e3d41767f182d6a083410439d505b83be052282cc0690109415e40f873aa0ab208438d4785903e1e12829c8210df9414604682b301da4132827c06504aa082c39d881f0e59413610580bd209740b439641bd812606f2824c11302c1411e38987f70e8141160a4807520871c34820c81f0dcd1c264108708a0670254819503f809640f60c680849f9b025c7e6503b8dbe1d0a81cc2d1062d40de41a87ef904e1fba81ac743017a1b7c3815033859e0a6a0e0c093038140c611482548383046c0e0502f817a1d4c816c81f0df540ae02980a69007190c371c6e3100540a634086c51f373e6c3525027888a1052812c09303813fd627884591fe9408e27f86aaa04308d411b8676a03f11642b446e58dca207280ec0830341406e102856aa033056c18b501786f2107a80ac6830d49404e0d581cca0231a04804500f8d261aaa806c2310069402e34486c6a0131ac4363480d901a19a2803c46d0ca11c9e39387b190321ec2802c68d0d99400e34786a88f7b20cc3de50018bd21a9a170c2e905c2036a7ffc02f006216727fec2cf052d3fee16682988f070e4420a43898712005c3c1881f0da53fe61f584149fef1ac43618641106220cc3fe4ff58d4a3fce2b4847b902e20643ea447188e2031c23d4ff1803a00c41cd4fef845a0a5a7f6c4d1099204927f5c11702713ee61b68fb89fd3025c21f836d07f13f9e0c38fe5822604e27f1c73b1fc3207c3a94773903e1dca7efc0c701ae08827eec06f0d360ef27edc06901f6064c0424fd98f163f5e3fb87128b970ef42e585cf0ced3f5606680d300693f4e30c8fd18cf616ac7e7c6bb0fc220644144231845e08c433b44d98d361364037843f07793f3622083f89f9719ac33884da9f93108c22f4fc781f607b40c682209f8b03ec034819901091f2640f87c89f87061c089813a9f831a343554fbf8ae63ef621e84789f771a3c3554fb9812e10fc1f844df89be19b426c4fb789b6136434d8fb49f5b025c1b38fac9f6b10ec7d9c06f06ca0ef27d8c1f10ae610f42ae4faf80d203fc0424fad881e10e41f84fab899612dc0ce4fa98d6a0f6430a85190d761ef47d3c83310453e9611982969f4720543efc8270fbd0ab635a8623055a3e8635d8751100a20aa7cfc6750cda09a418b4f9d8d6a0f6428e4f9b90263e6641988308377048c0dd4f97891a123c01a4f9584660b341374f938c36101a352c6790d49306622a84591831) (ReplayFast.packedGroup 6 0x1e9641586ba8f0320a435d4669901e19a236cc8090cd110de3d2843686c71e041b140178db2005a36bc6d7002d1b4e36980168e27039c0308712a0030c9c0f082bd067105d603081d701d205d401d81c30e253ff603291129ff7043c031905a9fdf075c8ac4feb8d22408a7dfc0951ff53e9604a8ffc9f2b01647f54747812a3fba39fc1031f7d0fc604b83f0815b024405643f3812e0fca1fbc09707ed09be036826e852f025414b4299812a0a6214dc09505351cee04a8fa4853b025414e43bd80de0ef20b0c06b02c102a604880a88157024405541bb812606ea0dcc093037106fe04981be8e431a3c800471f80a23f1238cc06d1f291c4602580f320b1021638880850e3e3c62375c0ed03ae08a404582b500ca04340ba81c300764274373881f0da61c6439d8747002e1bac8ac471f86aa3cc41148ec101163d0c15a90491c4a1c7c6e080e3054201040e390ca8e3f3b048248e251e6208a40458f43056a024407a80bd1a6e03a48a88163213a1b9c40f874705220a7c8488f0a8df704c42408fa68dd706cc84090310522162424283290d160a8c7d340bd81ea01ac81f40858e22021439f915f056e02f43758eab1b363acc74f8089054208a4148872121a51bae0f086eb00ca1bec6988db51dc203a401c81c502fe1c4e86a80748df7022c15b8327219d1bce6e484c51b891bae04582b71e2a34a476f8db3064e03a40e2803905421c4a05ec71f1d6636d469890491c3205e40e38f151a6203a403281e1011600ec15b909d0dce1ba4375881f1042204437d86f30eae02f404f82db07f6108431e844b22823cda38fc2b7011a1c7c7558d111b3608a407482a11fc11c7e0469049056e0784193871f219f08a48678294a2c333b40e38cda8e3f02346d98e11054204340e382930e3e06c2824c1ed00d6061c824473f8e7e457e75c8f1722bb43847955159811604340e181b08e7f0214388873f1a6245641aa51078ace0f44883515b8b3200d28accf1501d2019415b809101ea45440b181871c320be484e86e7103e1cec12a822521223bfa3a8c8050ea11cfe39f8354a2af13c4191509383b603a41148065011a0adc0488175213a1b9c375881f10221bec3a387310eae02f4148821105b60a7c2288ea721263b2a8a9c1750386441638d820a8e7f023415b80850e22454c114915102c6061c39f88110e960a541938d111be24554820806522094556074909ca2a703d415b80850e2234a4755806101d20c9c8a88163030e384401d80750dce207c3a3833ea2a307b48a4c06b02c203d48a4514d81ea029a8a4c01d014f0244053514580d607b40c68160a1c30b043a4c08b04520c9c14a874910421dd40f082f921c10216388808506a94496084811320ca43fe87f81c5038635d287fcda5038e37fa3a7c08d064e0a543a787cd0df24194002809ca1a70adc86450cf8e96204439fc73f00ca0adc88250c981da0b5a7f0cfe1052141fe17c9138a0eb0a8414f8daca0cb02340f08327228a06c23a1c0fb20c91c6e04687330e5e1fdc410874d0e3643fa390d0750e91021603581ed031a058400e80848e274324149408580d6063407d80848e231c443908f191e863b047988e7b056a077c11487131dca03b48578dc1038a0bf40b5904e8e2708a408781df01160ad403287131b820a84148874b10221cfc17e90308e270ad403282fd20621d043fb87130292059c8588e248e431c8475c8f171e5639d404581e1064e0b04114830122911c8615b90af0e42434c7598e6f1b6a0784087830101c61d0c77f907f1dc207140b581e12096433c105507f809e01a407d907f0602412c38987f70e8245323a1c065044a09543a187cd0e2a0542869c2b7011a08a489290d31ca14496114808d00ca0adc1809151060208a40468065056e0c9c8928294a2a3366c1508291224b44943a54721856e3c547558e671b6602340f08327021e0a84149874f0f9a1c840d881c5038e3b7c8a7cfdb1c21453603282b704aa44fe11291359dfe0a0479e512590221cfc81850d3864e0a543a588110e7e019415b91372061412e0f080650602434a388c711227e3b02822c0330062093c3c181409e4b44942b2904a8e3b008c01883bc8e2344d48228f171e2a34a47558e67226e059219fc08d01220a5411390911df9059608781e101d20184193808d056e05940db833f1e4a1c440b48edf01ea1c72388c1e100c20adc869871110221ddc870471d82c605c48a38f22867f428c0a885390e2a1dec19f416580c21c74408871121a605a40b28edf229742c47085045a26a44dc82250e58aea11e2822c2c121ca344475c8e5101d2079486e90451d3e05948588df0a1cb0b0404581e121ca0c9c1149149852a1d24410877521c143968728f2aa28f07c42b88220a1cb0b040f090e4a28b1c7c14a51438aba4336248852a8e3f433438f5141820611d289ad135227e078489b91411e2e3c546948e67056e03a40b790e120f21dee3e6877aa283078416091411a6a39d46dd816f01be41128a0c2c103c244e4872ce6f1a6203a48725139858201940f090e1227240c289fcf191e8634dc73d82b501d205bc89ec1df22770bf482251398e7e20443bb513785f20bec73351359d563b046888eb91ca20b0418080e902de0794822479b8efa1e6a899c81f0e3144c604480e30552010c04e512f8126)) (q (ReplayFast.packedGroup 6 0x3c8e20980a89e3f0f441e38f231e4e3c7c822c4ab0b6240fe1b2839ea05b089c01e829121ee01d27e1c2931dbe03b48578f439b66071415082b3011a40fc0038fe09ccf010c113809d218e0a423aac08d053e40b2149c0851e8636cc07182a105660a4c70881c7008240fa149cdb301c63f6c69480390526058c0c380751cce1b9c0ef810f0e1a052a149d0451dfa01640f7803900c2038c15082b3011a0b5c81f87570eaa1d4c852909b211a01d403c80a1052606140b781a71e46399c3bf8fc3088e13f479081030441411607182a1011a40b61138fe086d30dac1b486769f2b01d48218ffa9e873d0c8348efc9e8705ec8a545718d2e1534365417b85660a7c0238165844e0a4412287390e950216042816502f63ae42b88f2a9023425c36145719e8608a415e832705ea423c14a4539838e0c620bdc17b06a9113e41183a78fb215a2123c2b501c6010c154903e82f702140b290771d660e9c6da831101c63cc40f0808b197632f415a806505ea424c698803902f61cf481d9057048e426c37787030ea63bfc03c807508420b6c31a8185089e027c79c8f3707f615c4081847282f73cc46da83111a620ad417a825504b600441128eff0c6a14e407181e101160ad4032817902f640b48aa4635838e14e670c81871f29091e01c80e320761bbc03c90570ea61cf439b909b056a0894154824710220b6430f838308aa101c225c7a1104505ee01c80e3056a40fc15581e102f61b9c37486ef22661dcc84d875903660cf404f82db0d0e18d429c844b1fed05ee03c8075208a05ec79c509381f6063482ed05d1dfe42460279058a0bb038c15a82250552417412a507782ca0ad41d3808505ea08a483b8d9b0542423c148507784520ad483b908f8e9642a412a5081a1523ff283bc29505220c9c1508dc0874f05941d38f4322ba3ae2661c1691ff50e9e8578165010a0bd46618eb31e6234c40f080e9074e3b8440f81751cde3864029907702c6062c79c905b1e6e41f607c80a6a0ef05fc17a82b520fa09541129076a0fb03a481d86ef21c641de7ca8efe874f0c4479881e101160bd48588e19021a0e9c112906b9dfe41a602a914c8ae315c42ba8f3b084e3cda822c3ab20d10e9e8588e19007603a415a806504aa1cf481d86ef0e0641140bd80790dae3ce41d39069898a3cd2822c0e900ea00dc8a64cc382ca0ad4857808505ea08a482290691a6e33046618ec11dca207c3758ffd1cf6389439e908d05220a7c785815b1f2941a611482b505ea3ff439e87412076423439987630dde0a541488327053e344474f8ea701d2424c40f81db1be239447ca8163031601f410891571d993e567ca90658d3e0c4a822c2f520ca34dc7fe903b0dde42c48228e24a0cb0bd411482b51ffa1cf481d908d0dde0a541938d11216237c4822c17922a91dd68348294863304348114311862219bc18c4339a1060ec20b2c08505ea3aac78c8f151e2e0c9c15e81651b660a84149874d0ef240020b2ceab1e32078478a82bd064e3c5c04282f5012242bc69480e902ca399c035906b1dbe0ce483287751c2242340298113052a088c11380351dfa0cfc05680f9208941ae75581e1064e03d415e833f20d31d343bc83389e4b03c4792506583ae454a827c0ed209d416e03091069fc30acc7f0474f857a1d3a822c021208940fe0449076a06b019481a503180ca41a2363c6b10d8d172e03785caa053013482c46dd811a1b72370c42b0dc11b5603386d489b3136426d5023857a4192805c2b705b53e4e04790ea9067023c88a482f886a41aa416c2c1220120ae03390aa905310b483e48278d624262412c06f224520860ec90ec903f076486e4819884a43d2408c08921f5203e15d908e901b1adc85948058d6240a23fdc6b1201501e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8c071acc30146018d66180228cc6b50a3116a633d85a88363022c0d8425580ca0952050c08901410a4604682908367022c0d941b7811606da1d9c06707650ec603383b0813b022404e43dd811e0f721d7c067075d0ede03383b6876b019c1da41b5811606d212cc06504b10976032825c84af019412b425b80ca096a0a8c06302a1052e031814a829b018c0a6414f80c6053a0a4c06302910f6e04783da87bf023c1ef409f8112027a051c08901451fe622b8f92894b19f425244a38cfa128a250c67d09410a56046829487c3023c1f046c38d621b0a195c6b70655147635a851c8a371ad428d432f8d6e0cba196c6b70659127e33e849e8d8b1ac436246c98d621b22149c08d052516ae33d85aa8b4b19ec2d245a78cf6169a3fbc81910191fa640c87e88eb720643ad47e190321f823edc827101d1e76413879c8e4b209c39240179022005a3dcc8110f711d8640887608e73204439c470b90221c2a3bfc81f21cd1b4e40f86d28ee31dfc3b8472b8efe1caa3ecc7db0fb11f163ed87c48f6b1f6c3da47a18fb61e82394c7db0e510d8e40283628fe720143f947eb900a1faa3cfc8050f3d1e5640287948fc720143f146d990661b623f6c8330fd91f9e41987e68efb1df43fd47cf8efa1f3a3d6c77d0f591f363e687f88ecb1f343b247cb8fee1f2a3ddc7f70f751d8e3fb87628e671fdc39946d790421b5a39bc8210e6d1aee41786ba904720b435d480f904a1aea404c8230d75) (ReplayFast.packedGroup 6 0x394476790af1a220a8c05380f91d9618ac10080ad1fca0fec0c58ecd07a201f4874845a8c57044c315818b1d9a159c1e88213214e01f2315c16109820bd47668ffd0ace1d043998212854708a4076808d1fc20a8c15a83311be245543739057215a3ff414a82f7065a1d9c6568cab1011173e0c49058886f03b43aa8ea700aa02348578d11086e37c483180f91d9638cc82d8ed100ea01f4766803f078e3b1c8228ec8886f03b415a806522aa1b9c37686ef0efe1ccc3ac80a704220b6c07c84511d9505ee0ba8d9b1d3e1d0c68886f920d23a9a0bac08d05260ad4032808502f603b40eb8175086e058c0c1816b02ee37246c68d7503f2044c0b084c105ea13146e58ffd1966371221bc22901da02348698ca1193e075c15a806521ce3c9466d86eb1aea01647428fe50316372482d8dc7086e00fc6e185cf00fa1b9c37790571c761dfa2e7c059079237346e285b11f6a40fc2e784a9205910de07681d720b608a40468fe105460ad403280750dce1ba437686ef20ae42b43bf87330eb2422c14a821105b606a42b1862b0dae1f6c1d684369e4b439c11480ed21a6075c0ff804f1d0a43fc745c1891fc93a1607682b500ca414410587310e6a42a471dc75921160b6c3158dce82eb05ec1498085215e42ac0bf809103ae03b437c817500a6426483180c1018e03e471d905b1c663c9403a807d007e0f1c7428e8b098213147bb4e8b9f1213447ba4e859cca3a047428e8d208a3a2a71dce89022638ec7c1818b1fc938ee37c8f1101da38ec03a807d007e0f247b48f851ee616c41b28fdd207e00d425482309c7703b404682b500ca1b9c37790570efe1d6484582db0c563e1a71cc3d10ace01f4853820c9c6703b404682b500ca424a0bac6f903ae03b404682b500ca05d47078055014e03e471b905b1c723c9471d90931c653c9604682b500ca3c92855c1d701da023415a80652156058c0c1816b02ee354467f8ced222b07e4089816109820bd42628d531ffa32cc6a350ab81da1d54691805503ae426467f91150386029c67680f91a9e3f940c58d510ace0844855863f1aa944668758ffca22b03b415a806520a2082c398873521521d6484582db0c563552889c2fd1ff5399e1528e6685273aac1498f14a20f03e401b803f1e463d12880c43b08e543ee3b388089c67037403e83c7097a38ca87bc033073943763bf87050dce1e3c86e46fb8df61bba87ac17b1d3d43c61e8807ca1bb01e400483aea1ab10a47a850cb8efe43c2855c2b30e6a1bee3ac82da830f18342c6859b049d05ee1498229056602140bd80e9030e1bec6d282a100720a443a590a5196a01d2379c07500fa00e48738dc707a20f1c3794f43875a109c777cdc509a2372a37dc34f0109061e0bd80e905260acc04281870df632d604681791bfe058c032818502de3bbc72d81f90226058426082f5098a3bc47fe8eeb03c632ce81d909c8df7061c0bd80e9052608a415980850df23b7402a86fb2132396c0fc81131966031407c8eed196a062c77783d100fa1b9c37790570eb2095484582f50b7a0d2c34b82db0d5618f47798f430bed32d607c8eed022601540b082f51ffa40ec377807500fa00fc1e88ee722323bba659c6f91dba015405346fb830e05ec37c8edd00aa32d465980e9052608a403282b3011a37fc086915500761b9c3749057215a1b4c384825521160a4414a85890d160a8c19486fb034e029c3bf80f91e273bb42148ef4830f05ec1498085030e42c40bc8f12a05b08c41274f1381d21d548348e0e893b429403c4187a05a41a437c90991cca063c0c38f131c1e04348aa803b0dd21c248a680571e1a1274099502da0d21be40f78229056642c48658e0f22aa1b9c82b825505ea452237cc0e905660a7c816417b852608a404686f9215605ec6d282a101c63f820bdc16321aa03740718cdb212236b40bd8fdb1ae94356114808d21aa437466d50d582c603ec84890d4a1bb0a847f050ab8df2058c85587111a314206840874aa1571be485990b1215542ce07a907582c63f0a37cc2930df2037407190b31b4a336c83a804f207a439a83ac0e304520acc83a8dad05221d2c854825505ea439c0bd90491ae9433e34b86caa1974264732817b1bbd1be614982290566021485990dd1b4a346415082910e96435c85486f904aa0bd486790cb2132396c0fc90ed82260582867cda521fe433c6ff50dd84520acc86e8cdb05420a443a590d720da42a437c825505ea43b48248cff03be043c0a550ed99b645848678ceca1bb3f6c86e50eb8e821d8c18f50dd81f643540279059031a439c15090dca1cf42646c650dd84520acc14890d70df242646ef8d8d0082071c04e50d58452434e04687551fc20a846d650cf80820272859c2932166014c8588d1901e64164865c189218d42ce85990af1a31427e159909f0521431e84c8e5aa16742bc855cced02f641a4691509d88621c0a84cc2fd1ffa411c7fd508f811a3f827e1c04b20b13d0e0538141015a03e43c14f1f8b620e7a298c7bd0a621462149c2931dbe03b47e18d291e86018407681d7056602340bf87551dfa015483b8e11211e00fc78e80a701f23c8478f807d21271b9c37686ef0efe1ccc3ac821108a20b6a847c06101da0acc04680750dce1bb4377877f0e661d64053821105b603e42288f20a0ef075c0e1803b0e25))) (q (q (ReplayFast.packedGroup 6 0x9243a64743a1c23894026819321323f9473d4713a26e3ff2385c74d19da09263bc82488dbb0be47fe444780d644b205ec0bd01090cfe0f081d71dc902f615d8229017a3704149c32703c20be43ba40bda15e41fc69b4085808a3aac78a80bd1a5202146d982930dba3b7c0eb833f01be00e4030808b04161cc43978733214a426c7938077013e111c38082bf1e51111e1fd8421088e3c84082864908e91b76022835105250cfe0e283511dbd0a4e05e8d29010a36cc06f8f151d563c6415e8327067e0dec1498ede86f70d4c022433f810a3aac6d98045038a0d4c76f4249a0020bd48249136810b011405e8d291d56092476f833f06f600f4042437b83ae1c4a0d8c327057a44cc85681b100220a5219fc0f70386418c70841b1864e07840d84249808a02f478a8eab026634a48618efd007a03dc15e8327067e1d2c852807b22960cfc3a58739007a089c08686dd04920dec05380571e391c1e15e8327052504ce1a88f18817b3aac78a80bd1dbe42bc6d98045026603840e281d700860a9404e86f70e66082a334c2cb03fa447a17fc5930c190a4e0eb910482f70d641d740bd808a0d4405e4165808205920bac0fd1f8502f678a8eab008a3c648578db3017a04ce13e8efc817b089c29c914e810b430c77e404582663c5c75c8f2b00ca0aec0458085008a34d40bf818502de05e47718f4b1cea388485890491b760bd426080df1ffa3d34262903b03c642747a340459e2e02f406e81631e560aec85a8044817b3c5c79582bb216a36ec05e82ff1dc502f678b82bb02f6058c893408582663ae47958f17010a02f469a90991cea0d3c77181d702ea0bdc6dd417581ce075c04582bb00ca05d47a3870b0efe1b9c03a807d220e0f1c7a4417581ce075c04582bb00ca0a4c7a4910700ea3d4437381750efd0a4e07381d701160aec03290d50efe1b9c03e83d1098a3d2a05ec133017a3b8c78b8f2b04523ae40458065213239d433480dd01c203bc6dd8f49009641640c48e21021a070c3a18f470526011c097870701521b4c20983591e891d0e75c8ee31c42070c0868f2b011610ec149822905760194023812f0e0e415c369908b06ae1cde2de83bc8cd33c5c75c90991cea3b8c0eb808b0cd206240c88e211e96070c15d80650e6e3d1c3a1877f0e5a083426885631e991d0e7a88175886a05d239bc2bb00ca4134385c4331ea119a678b8eb91dc60aec3888dbb05ff071473382939e0a0a047a740bd81f604cc7958f1705763ae484c8e75031a0a4c05e80459b7603947a491291e8a011482c804f1e0a05961528164852704cc7958f171d72426473a818d01f60aec05e8dbb20b205ee026804f1c423c140e38e6682eb13447a640bd82663cac78b8eb9213202f473a412f808e04ba099c0850526019415a81751d66022c099817b1a6203a40bf818502de05e47708f391cde386485890491b6a0bd41878307098200e425d84c51e7619dc79a81e308621c0c3bf8f3d20761b9c12a8079044a0f0c77f8f3300b216b425582a386d20e7a0bdc1631d66022c15a806502f63b8407681d702ee060c0b58e191e7239bc08981f902c2130426282f51e763cd421882a30e0505ee8598db501f6058c0bd8e6f20ba03ec0b182f5228a091e00e905882f7059c7ed8e1882670a4c0ba8eb3010a05ec77081d7026634c41238db505ef00e40e28712848f019415a808b01da075c89e8e6f048e3cdc315907c848f416c79c84c11e76109c86d41339dc23acc09981c5048e44d2100d0fb065504ce15a8201222639bc0eb813305ee062470c81c3227e413a17bc7111b6904ce6da82b50402444c73781d701da022c65d8cbd06620bdc38881891c3204340e1820b0e621cbc39a90a920aa1d647f782d705b60cac30e876d0ea23cfc1578047026508060eb80ed0e1a1cb410581c5030f42bc6da417b852605d475982b5030e037407180e91b6a34c4025820102f63fec38a82a3a07644fc12a4187810a07bc14981751d660ad41518d31227a39bc3348db5007201d4373878520ae1cdc05d81e31e76061c0c78f391a620ad42688f3507920bfc12b801507610bfe17f8f3e830f34c401c80750dce415c3c282b5227a39bc0c3801d02c2130426882f51e723cd412a83c9002a0eba0c3cd31007201d43739057056a44f4737870b04aa088c1128eff1a62093c14485f10b621cfc0c38f331e6e0f344db473780ca0ad40458d31007201d4373877f227a39bc39b8f3b086a3cfa39bc4d11e6a10cc79f470b9a6200e403a86e90e120bd40b09049021238640e3812e8cd305d41498eb305461c2a17fc5bf09a23cd2099c2f705fe1cdc3848065044a092412b86d70266160c1bf85bf09020d8e1b186688e1734c4315914c8df31634306462b8116019401b805300aa015c03a8e191dfe3ccc374810d044a1c2439b86d702660dfc12442a382ea3acc3a18db50c560a8a375d083076918ae01b804d009e386477f810d038e0aa404e812f0e161bd2151c1750e8636d41498eb3224e06340c98e6f0546386221bd04704b50a8e02081c7021a0bf47fd870f0e1204ba100c04b01f60bf40bdd03d1cdd05d6149822902ea0a84071908e82eb05d46cd817b02c6080487a817f0e223442100c16301ea42c46f881791f8634420bdc29302ea366c042817b01da1d547538055086e075405d81d903ba) (ReplayFast.packedGroup 6 0x37483180bd0352021402280170596024407580e7045202bc05980dd00ca0d446ff8eed021a00ec86381f9104a3bd477585bf21161cf436b83591dce015c791407b86d20e6a00bc0bd035203ac0738085045202bc059806506f63b946ff8eed064e043401d82950e964294854801706ae01ec84583a90b7a3bac156c43b077906a605e8085008a06a468882ad1d8242bc6cd80e10e9d0ab617c9118835301141a681a88527122425641b39b4a059476e40e581ca03840778dc681cb36940728eec835302f404282f703520a4c15641a98352021411480bd016606cc02980dd052642642e78e7a852708a4059829285ef06a40228085045202f405981b301660a0c7af8229064e0a543a590a90e263ff417a9048855b37040708ee4841b37fc0708d74835302141148045017a02cc0d4820d215e09f4153c7491c4a37040b28f0a841b34dc18c8cec835308341148293035108360da8743215e41fc6e041b5845206ce1498d36835338940e18ee4817b02f40228085035206cc75981b51b6a0d44770820b83ae0bda0daceb301ee18ac05341b3835202f47598cbb010a01141698f310582078417c913d041639bc77f81b505820be41058eff03c232ec169810d007601d437386e92266426c8618db5038e06ca0dace19036a36d401c80750dce1ba4899905721360954008820d036702740d982ad013d08360e28ee10c6a41220dac2c105f206d4105c22521c6410412a41a9808a0d3405e8d31008a02f40428f31035209f477f41b5a1863bfa0d4c2f905820894097d0eb04a902f60428045017a04bc0d481b51b3600e46568cab06620aec11480750dce415c8568ffd052a0a44176832d054e43ea0dac1a9036a0d8c07b809105960aec82b8ffd21160d4417e8e9f1ca2077419f8ecf08863b4c2df8ec8836b03dc04882cb06c60aec046806520ae1dfc7fe842105fa0cfc72841a98352078c0eb82bb04160d440da8da51de200e403a86e720ae422c77a85bf09a23baa105c1a906a203dc04881e303ae02ec16582bb036a3bc4035833f0cd2110c77a8eed1dd616fc1e386d5211506a610682bb011a01941a883a1020a0df40d480391b4a371c82d8dc909821bcc6e586e7084e1dfa0d4c22905761bf414a808d00ca01d437386ed20ae1dfc399908b1e260bdc1058dc703523d0c36943a185760b2c046806507421b9c82b877f1ffa422c21082f50b7a0df40fc833f005205841d6803f007200ec6e18da51aea062c6e4905b1b8e3ed46e284331b9d0eb6165822905761bf414883a10dce415c7fe82f5052a0df40fc8065011a1dfc210833f005205843768733075a0bdc1528edd04fe3bca1d6c2bb20ae422c032808d0efe08a46d29077041608446ba81a903161b4c6e483ad0ac63bba1bec2bb21ce0bdc1be43a180ea0e8401c827f1b990e868718075007236b2106c3510596024407b82bb00ca023410686e70efe108419f870d06fa0e8483b870a874303dc831437da27a396a19fc06b03f2036a106c0f7041904be05e812f008a021419f8ec11b3600e403a86e720ae1b721b1c6e721c6430c753433f9d8203dc17c8ffd20761bbc106c075006e029a0d6c6970a9a1b3a097c0bd010a0aec0468065008a04bc07b8101020a0cfc0d68dc11dca3d6401c81c5213238e403a8e7b1eb61b9c260877f084e3d720d6c33f057608a419386fd0529069e37887ad08c104c60fd8160825f02f404282bb045202340328045193e08340f0833f025e370401c80750dce1ba482b90ad21361c247fe829505220bd40d381ad054a412404f86d31e1638941fd8357026212641be8f5500ba0e842d88f5e825f078419f82bb045242c4712810d007601d437386e9215a1c2414a81a7025e41a4785420d808a021405e8c9f057608a404680650b121bf414a86b7064e0ca46608dc1007201d437386e90dda415c3bf909b0e121ccc7fe908b08420bd434583631c4a412477281c5013e08341fd855f08923d6423b86491ebd0d8e89983628dfb0aec04680650e96423485290a90dfa01d403e908b084200fc01c83ab0b7a370c7d98dc48b13011404280bd193e16246508ee520ee418c7124ca1857608a4046806521623894086803b00ea1b9c82b877f0da6422c1d68f571ec2134421a8f5c8b130aec114808d00ca0c9c14a874b211a430c85290a90dfa438c03a807d2116108401f83ab0b7a3c347d98f0e86c704340e386d30366027c0988589075a12141be8362993f0aec1148ca11cf60c9c14a874b214a438c03a8e650072327a650c2bb2279327e8618d8c817b01141a680bc8eeb42bc6cd475185fa05223a7c3511d3d1d3631e86368e3716342d9470ba226377a0dac1d703be396a05ec085008a02f476081b51a211c1e0268e8a8a633f5c0a741b5857608a48578d9b04fa3a9c152829105f2420205ec085057608a40468065008a02f4385833f0ea21c1c64c8c9b1a6e346419390230e9e1c6c14a8111054e08343a6908d20be1bf4404853103691c1e15d8e670eea0aec733827d0e0e3b723a8c099057608a40e290ff1a323b940268327052a1d2c836904b1cb644940c481388e170aec11487430ea234dc19385390e160a523a8c2bb1cce1d443bac27d1e151d4615d8229064e408c14a81090e9642a4389914505ea3ff23a1c099057608a40e387431a6e4584124c327052a)) (q (ReplayFast.packedGroup 6 0x2372769c8b909e2229a767c02900360502394cec711621ca444f48e9812e025430b862111d223aa394c8a310de06ac82488a3024e0d5476786790d6e033405f80970122222c17288230d761ca43b881d1101a026c46c88a9035a3b4623c841a9d9f0d54445861d05ca2322765c52f066e209a764c5330a353b1e04b8093219923a637c88e89d83238427388e48dcb1b942504d9d8392070c6ce4eb9812e024420d4eb38dba127a753c6b50fb53a2e2a685789bdb19e435288150fbe1f6c33085a69b2f37b40e48d969b53071c6d446ab8d22141c3554e8582b6122425684db09ba110c7d942018c2e0a3c1004e7b847208ec33b4e6f811a0acc381478788560d7c1db878707c1399e217835f0b7e0eda72dc5bf076938ee08787889c73023c216877e9c670b040f4908682e305c40a74e258ac214fa710c6870d89386608081ef01b53846324843b08e9383e16387469bff186469b48319062204a6e2c06b1b89377e34286a49b9f0ffc1fe8d709b9b0f647b44dcb8dc6206a054c0a9075d37266bc81711ac1371603784de9b87040c07a8d769b830ad415c8e129b771f644114db3812a0b3c06d4dad8c123fa2085c10b021e358a3c4c0630f110a461598227053e0a426d2c63f05b5344621f8d109aab0764837814e8f871f1441c87c30fe6189c300865b0d85354e23a857a9a8f3e643614d378b06169a69ac5c30fce1f72698c7d9107134a62488526828704540dc413d8286007409e4d19891612b2688c36d07790e8e2d287e10fe10e661cc8021074533fe3d286e30c8d33b61b3839a998317bc3574cbd8d221aaa65dc4e30e8532d6299856a9967122c2574cad87d602ca655c7af0fbe1694332849e9943122c2594c9f8b1a326e1f586069933122c3dbc39109651dd634f84e08e9f1a7c18a474b85ca19323a4c48909610abe7d082ae8e871224257471388d21c2e17286528e130fac29546fd8a5e4042379c3910b711bae234857e8dd3128436ec7b5104518d62c686068c570fac29245cf8e52208a2c4c7d30ad114e634f815b0a02136a290c0c3037114762c880348a2b1edc39581d088ef16442c780348893122c29243ad83ea06e21d4c37908290e863f987a486fb04840dc437b8ece1c8a1b8c2cf0e8d0d8e2f8833f8b1a16d2194c8090ece0cba18cd0bd0d490c3e40b87f0854f11fc28e4249859e42da106c0650f1a421481d9087001a095a104c08f085e1dfa0ddc09101ea036a0dac3f507f20d9c20f41b38762446c03c41a983e2040c88e418780c620a47ec815082eb164c30340a9a23601da025c04b015105962a984910a4904360f9811b0371039629081ba817b1a5c36640b585f60522059c4910a861492042c1610982068a039c1eb0371011614f8227213d005e022801700e60214698835302fe3b82057c0d908e902160b180fd06a63b840bb90291c3101ce00b8163008a021405e80dd016a02cc03980e701d6037c0578e9f1dda369404881b502de438472d8ee502260b2c19f81f91dea10ec0b08eeb05ea16fc3758ffc815f02bc6cd90b102f237c2057c1752162438405740b3817a037400b816302ca02cc6888e9f01c23f0c6cd40b382ca02f405a80b1010a0aec114801702c6011405980e5021a326464d8d19030e038410482cb030605ac66d8d5119fe0244035811303f219a40b088251aaa354c17a8307061e12ec6a38ffd0cee16fc39e87410e8a1604407908d0f961df414a853d0a7e18dc19485150d7e18747d3410d817a037400b81632051039615d81a904fa03740b190590096083408680e1036502ce0b280bd002e058c02280e5016634640778d4e81cb039406e81631f8606a20b2c16504923f6c68842498492059604282bb008a0a9c6888df104fa0592153c04506a2011404282bb030e09f41538085215e061a124c085008a0d447ed8186817b005c05e837b049205fc74f424986f602f404280170492005c04280bd06f605fc8708ee485ef166c8ad4249857605fc65a41b582f205fc6ff417586a20aec3a481791c4902f604282bb00ca023400b8163017a05d46888d1903ae06a40c3818302d6354488a8cfe835334640bb8cec82eb011407e8085002e058c81481751d3e05dc6f8417584fa03f415d907521fe04347338e0f02ee3b72086cd7502ee369205ec085057608a400b8045017a04340ba8d1106a2061a0bac1751be2059c0be8e511d9a15d47e340bd808a021415d8229017a04367ed810d1a21061e15d81b4821b0d441248d36817b0114042822900ca005c0b1810d030e3444676817d1aa204048a38d5306a2078c21380bd1a6d061e0228085057609f40c38df102cb3a9c0b28774830f011400b808502eb09f40ba835105760a9a0bac10120e9043608082bb1a9e38dc13e8f1102fa05947c18dc70e3e012c0864085802e0214694837b02fe3b7a099c37106de19da097c78f075d0216022801702c603f48148084817b023415e832720a502ce07e9028810b005c708808502ee3b7a042c045002e09f477e8e111d56089c0428db30a7204ca042c16302e9005e0228085017a02cc00b81871a62039c06f8ee11b6a41ac1a882251e620be40974187802e02f41bd8ee101c2061a086c4150151005e05e80450352039c00b83531d3d005e05e81a901be039c0598085008a005c6d28749015f0d446e04017817a) (ReplayFast.packedGroup 6 0x21c417e88f091cb0bb4355828f0a5e032405f80290036088409d883b10f621dc299867d110e1b3c198812c911f032405f80290036223c7f586ab044204ec4ac48e388aa1902470c5830cf63e9a44fc097012614a2449c8931b1e0ff46c5489387fe100474147c7819600ac13787c7200521c6722817f19ed1f1e065802b0bda09ba243c097012200b400d8893019a02fc04b80910bde3b4220bc39f082d0cd60ca88ef066a121c76388e2890f121c43846d39b7615aa243c8e5019202fc014801b012606ac7f586ab11c2211c110813b040a04ac6f34335832a23bc138c5031979065644f804111160654488886f11620bb433c86b70122024c0d583350d7623ac3b88ead065a0a8415282f905f6392472382711c990cd624c80970122188c31086d31d3210741c88940832b222c0ca804110de121c147861705da19e404880290036025409688eb066a0bec6c381c5038e39646ed821d02750cd61768617051e23ac0d58679025a0cdc49d83351255121e0ca88b91116010443786790d6e025c04880950126121c49186f91b262474487862101361aec3b88ead0356246c4a185291d9624a2243c88b008221bc33c86b7012e024404983031d7a2454311809b0d761dc47568487128614a44aa87c70db13af634286791b2e08043ed88150d4a13ac4844ead85da360417d832c9d373e643624d93812e025437c8091005a006c44948e99b020bf46c948678f6a127a0cac19510dd1d6e04b80950c2e188444086f910f90cce31186d2832b222c33c86b700820ccc0ca88e911c21aec488872b11c606ac76e875b0abe032405f8093108e088410281cd02ce39123adc091012a024c2808d9f1d6a0a841528ebb1d520d4c13e81a0832b0ccc0ca88ac8db314bc41341958082222c19986790d6e065431086bb0ee20bb448886d9065a06ac45846d98082222c19986d9066e0cc4488831d0abe010406680c9012e025405e855d10ce14047e5860c8db319e435b81950c421aec3b882ed0d0a1b64488875b090e2034196895512030cc405e475b8c420bb4147812d11d60cc40d580bd0eb51b6635b86211012025c0498923051e161447586d9035611f4295891a832b157c33c80c9017e024404a8e991d36248c0ca84f112013a6e48888c505da157c33c80c9017e024404a8617051e065447584f10356240a4a0c91d1282244430b828f125a06ac4754e99812e025437c88be8667222c020833309ce3a620cac6b70c2e43ec0ca4e998cf21adc44f88bf0d0a188418c4e97902a1a926f5c3310d990cce27386790d6e0ccc35d8771113e02542af8679019202fc0488deb032b0bb4147812d065e0bec6c38e71038a071c72c8ddb032a08826f5c097012a1be44624333812e025437c833291270e7c20e4891812e025430f861511221be44494de989fa1d0a6e6c7cd0e0536860e48e449b2f025c0488469083532a62c285a692b321e4498828f1075250e04b80930a8e14a241dc0951076250c0e281c71bf1250e41d8091012a35ac0e18da0890f121c44046d3812e025430b86210da524ce23f84a09223025c0498910923321bc422812b11592446245852a921b122428084ae80830104064802902c21aac468476380ea1bb43b1832491e302440498e971bd207246c948ed8f4a1b8c32048eb8d6e0254049832f195243ea3b6c7f30ed9200e40187a491bb1e943f185a49077024404a80931b2a3a640e48dea8f8f23ac19b89548eb724cc19b88e287430e843014729a12e1b12369c9150df22442243c1ab126112162828e8a866b025c04984910aaa14b2199c88b0c2e2312181c097012a182a100c20112a2187444942018c22185c44a412d8d6e080206fc0df0c32184c4a840df928218444a1404190de228c01480c902c2010406f84c7031e131428085050982032c09686cb0695081e196876b102e1a92096c0cd017e1b3c1aa812d05ca11e2096c0970122106c1728679012e02543058207025a22e2103c8e511ba23c486288ec825b00b400d839b035604b4480890d11fe242423f85331f5104b604b8093025a0cdc494895912aa246422c83811b9904b67618ebd077e3afa06fcec71161010676380411161021e10e8e8a8083032401480870e86228c0b080cb008208742bc8e8b0a5e0d2c06f886f0356081c0488093035604b449483371b2e3a6a096c1ab08fe13ac28d87c70ee2203448640df90e223840d5820709d62372020c0c90052021c3a188a302c2058c04880930606451443781ab008223847608df51b3e344c09680df063e01d43b286ee808321bc45c868505da06ac3a18041065a1dac40b88ad09ce1a92020c029228a03243a1816102c60ccc19a804109ce22b2020c0970122024c6fa8ecd1b3e344c020806101be01d437382091db10c0e043874311460c0c4388ec10356081a181c0c900521d0c1818160840f024404982071be90c0e0d1830306620d5445c886f012606ac17c88ad09ce09dc7564303917221bc17681ab065a1dac3d888ad0122024c23f84e70942081e75181c91b3d021e06480291d8e19e445186b702c2058c0a280cb0122021c04a802b012641240c4872906620d2c34b8e8b11623b3c24482f30cee1604769889f05da1a1441d886f117206ac1968ea31a26367c75a876b040e00e403a875b0fee1b9c1818485090e08a43694edd89e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1404742418783ce061a7b0c0ff20511b8607586e09e3b111478e4f0b80863c2a3e1c6270f8523c630988f09cb710cc72d4e11820a384270cc2cb1c31021e2828086816b079405a4f5f81da402a7aec42f1f2520ce2158832905f07a4417482b857e20aa414c06710510f6e21183da90a737a44294ead83f23ab23adc6110eb53b7e27f8ede9123188c44840e583ee039239dc2cd0e753d6e2f583bc9eb30e742564f578b7e06ca7aac4570ad13d463e390489e9f17b48014f4d8bca1d8a72cc3451cb11bfe37f8003001e02a27a5c2fd1e893d2630c85a49e8f19d418b46d581f202aa0d9c1b30da93d1611282549b4308a46d04ea38aaa34a26d4c0590281259e546861d1895258e4b1896109d6259a6cfcd9f1b523a8a678cdd91a06059c6784cdf9bb205cc0bec17d19bd3c761e38f1c97ef2fc487e8bf697e318a43138bf081e708941608254809703cc0254f438916149a79fc1f702853cf62cb80349e771a047cd86c287b70d6c1fe83da9e7308cc7df4f3785820be48184f3582fe039c03a4f338b320fa43034f31845609ba69ac5831bfe18a469a4f2b80ae029a6f1ccf102de378a794c05120b13c9e3ac82d69e4b187c2d24ec18b7e3b02788c06b1e220f0c1e38e829e4711fc24f4f21844a3b3a6ddcdbb0ad93c7e0ec80ed0f11367e0e481c31b3d214e035806f09be034c0678cb310a6157278ecf67079a3dea78cc5b31e2f19c42594f158a223c4e24484b29e2301ac0348cfb077e3402787cdcb0c813c3601180190282142c09c4f0b8552028222fc6df08bd170631485c09e0b03a415a877f0f121b9c00280749dff08a481a4efd8576422a742c69f1d093bd600983b69de31a343534d4f82da07641084d2f854a34ba66ecd4f08023372777c58b0b693bb6338866b09b93bae2c185a49dcf0b0488145df8d363a4a2edc5df0cd6176a71dcd6503b235826a2c02700323c7a693c5252049239e24487b691bf1a04361486586020b046aa485b8d2a239a42cc1df1c75214e34b8e928367005400381b28ec71a34354403b997a13fc41c803b00460064355813e807700ec46f8cbd10ca009c00c87631dc60e7c2f7850710a51d8e46f8cbd0a0e212201dc8df10ca216401d80eb0d421d8a42cc8a511be2194037806d00d2009c00c86ab109a214c2f485ef10b60e7c42c83851a76349c2df8d4491bf008c00c81631fd604fc46f8cf89dc701bc7718ee5878e0f347144ee380de01a4770cceb077e33a267cc06b00d233e2430c6e70f0a0eba429c85308b2218276fc6911d2701bc035848909b9219665e806b00d221940b184ff11be3a4c67ccdd919f205dc76ec16b19bd33e60358dd900d2338667c816719c13a4e0118019027537660bf817902de3762734c25d208e054246fc0cf01820882432ce691072237c271850710a6219434385690fa23e6436186290bea2182734c83909c6141c42d85e90bca3fac76e4d479a8e1f421d3c3a7201120e634886a8874f0e9c41c4d2b8d261aa2473c06f00da177a435c86b1085237e7f5850709c61a3435480d3018201b40358069004e00642fa85f308f20e7c76e8ed91cd234046958d3f05fa236c46f838511cd39a6037806d00d605bc7348e871d060f0c74988da9dbb2124430885310b221342c4c8790b113a4e037806b00d2009c00c82fd1a023a1c74985bf0be60e7c74183c30bda241a76cc06d00d60d141884ed38dda1e2c1e383af001201da767c2b520693b360b7913a8dab1b5412b4ecb86b20f041d74ec3844a3b061618256893b12743d54ebd9faa0ef2756c2d122153a661b383f09cb31a643664e4583be043c0a84de780c6079c3814dd789260dd433b4dcd8a463ee26d0c2bb04b9364e02d839c9b1f07940a84d8b87c60592676cdcd0c6d25661cb80590b7124c610f893092ab0d140d64943821a136a4a0c7a50fe6180249dc76f0f8a146a0dac1b5083524c6235857a92572624501812b162121ae435812b115524a640a87df0b49248e34a86ca9237188c20349158912243e34f86769147187c45148f1870a23be2c285a491d7056c34f88e491d31a641a286ce91cb12442928d1109c1228e1c185a4911f07bc6d947c38c2214cc3e186650cba180481b86c28f8714cc30887c30a3121ee34086a490f3186427283851955126e332849b0b5121de1f5841c90eb160c30f85a5080e21c63d087e490d316d42d9805d19d9213e311809b10831e943cf840c8f8f1a7c26b43a38c32189c2c283a30c01146629985188897112c3fc475b8c4a161c300452982fe06142b6448780ae02b217fc097012a0bfa0cac7e11001005e451801704e206544684017832a005c46844178d2a1b3219ac3370259005e7f580170d6e033405f833510f61a4465e86a909c6105c2438472882f21dc33e88690eb6113c4398097012200b400d845908a6220c43a85ef082d0cd63e383350082032405f802900363b1c3558221027621c40d58303111d005e04b80930a5e14a419a8041019202fc04b802d0052006c04a8841002e24ac43c89311fd61aac37c891b044204ec4278903073e24b4102812b070a37f200bc7c7012e024c04a8017019202fc014801b0a2e3fac3558221027621bc438c093012223a447882fd1b42375a420c6910bf2223c7f587c7019202fc014801b0126239443481ab0d56088409d884120b2) (ReplayFast.packedGroup 6 0x13dc574497192e213ac277896c92e329ac27b8970936f273c27584ef136d273e5e684f7139d3a0e23f91be9cff1a6c2ec4cfb9d0633ec1e38e7ea3f7161445151f98d021a145cb51f7849e0a1a8fac5850c0147ce1449091050d47c635886b3189d47be1c391eea37f46fc40451ef870a2f12861c625218511ae235846301b545b68b68ac4a16b471485a519d8d6646728f6c69b0cee3cf62ca8f3ca3d7165c13185dca3d30e2c25946678cce146a8f3c31d131d47962798af6a3c714bc3654ca98c2632a28f0c3bb0bc1406634f9018a3bf189c8614ab18c42184c55851dd8d0a226a8c3c9230c9a19a432550e78ab21b2a861c6210cf61f6c40490e70ffe1fb4321829f230d3e8e861918699531a947d18ca8a3b70e1c1c28bc2a3b30e0c5764e9b9d361ff2356c4ff0d59475e3f08dfea3ab14bc363458989ca16228e9c7e10fa947461c28c0c9a8f351c2b551878b0a180a892c6b3230d319e35a86b318cd162622c8588a09f21e4827440787b2101a551d1251545473e33d90e6a39b136c26e84430ab9472e22a8406a39313cc5e851c789da2bb2813c3d7204d471622083f4a387124c33b51c18ffa19028dfc7bd0a3546f622083f29b9746446e59014a34711142978568980f162c2db47b38f3e1eca546cc070c4618545464c07980e185c53c512da25a468c5234f9d88fe3e728ddc01f00660e6a8dcc65d1d6531ae3598c6a9d9311fc7644f899f1226ea547c4e709d613bc4d9496792ce184430b8a8e98671ad43598c32a2b3187418c4b718d0a1a0c5b84fb78b22092c2dc4f8989d213b45f34c3b987613c45e94b85970a13945b14cf1a0923eda66fccdf15ee2ccc2728b1899bf337c7c4915899bf2bb42758b0e96df2dbc2758b5c93c3337c67849bb93c226ec27289d29da3024404b80bf019a3b428dbc6810d0a1a0c5c851b589ea13c44bf51b388ae116457351b1930e13dc57651af8cf21f6a8d6cac3063a261a8d5c5870c4a180a8d4c6b50d662c8a8d3c685063146961698354a347188c58251a1891243528cfc455108142d67f483f5216a1382863d0c70839467640487bd1f39466e1c8919986ce0fca787c62711bd1f0e1ec87c29237114c48d4a839506185430b861115092a6e787887a95332a64633861715352a66308861d1531309e61386170c222aca8cbc6810c523fda8cac69d04d2162c2f385d8a327122427f84aca32318a4320518f8c4e180432d86c498d71ac435a8c6aa31b13c47f0518b8be61ab28b3c6b522cd102622b809b0811309e648861d15612abe2f9876295072a0c6138623155d2a0e30d861d1505462616f8284a30f3f3c47751858d3a165c33b518381ee19428bec6710cda45f2850c0d92141460622985688b4f13c42d3917f9f461a928bec26b0bc10c6633c8318a2eb122c8ba50b1a162107a8bdc58b0bc616ca8bcc4f115cd45de34d8676a2eb12b4659917386ce364a3f8c2f90fe21fa42e151718916017402c84b29fe73fcc43d516f8c421f6a433c8670fc945b618e8988a2d70e1c7e8516989ca0e1424f516788fe3aca8b2c12b1325442e88587e4a2c71a4c18951618fce204a8afc6130c2e290a8aec683158d456e2738b2c8a3b16ec2da83950a3945662788ae8a2af17c432951558d3a0c5a759c67d1d65454e34f815b09b545461728650a29f11a42bd514b8d2644ca8a4c67d09d63f828a0c4690aed44fe34686caa27b17d43b1513b80aa02b289bc21d0af144d60d28526a26717d435451258c264492896c6170c2a28ea60ec09b08152a8e55186210c3e2a0a551caa30c463072892c6170c2a29fa891c09b10461e84205511b8be216ca88cc6150c26308288acfa310f5442e3da84a4a20f11142bb51058eea1f1c0ad85109c1337dc70481c51afd43f60d28d28a1eb10e4328487588a621d236ec6dd094943ae1b6843f07e543a634086c6a1cf1acc2c2861321c33f3c2d349418d6616143098940a1b7103c21c84ad091a122c1fc4f519ea2137a86ac6970ced434e21c8576861f1d6c1879014a1a31a1456250cb93260c7456750c787f210e420f50c5840a36ea23dc56b08f61a92861c7f10fc223ba85bc6790cf62cf285ac0d702c142ce0188021027d31763178c5ca15740545a3509f88b21902849c027212542762498034a1331fb43fe509381a60fe21bac37507f1422e34d84d6a10311142bd507786ea0d9c2d9507589ce13ac5f4506f89ce13ac5f1506b89d62bd2831c629100941760f981c0a0b7040c23c50538b06186446e44a388fe1b74251505188b236ea703c2051c0d413e3ff8640a007179480150458d0e18a43614c4ba08a312a826c45915e541163148c42a083189c3178bf2a07f0b047664c458c4e18bc622503d892a19da81bc49502ba1dd2811c05d073d402e63b853318d1312607890ca97f318946244bf197e22fe27f7cff515e53f9633c867d163138863148e209aab018c6aa4fe18d621f6c40a887a9fb319643ed4fc78c22320a7e1c4e509ce2fb27dfc1ff06a93ea634686ce9f4f43443624fa1992218646404f9b8d021a145674f938d6e1acc56f4f8989ca139c57b4f858d621acc5a64f7789ce13a44c84f759eea2ce43088b3a9eeb18643098b48810b07ec0424f7381d6416a2e0c6870b813b4e0758ed290eb0e0c43a4f6981e23692719c0651c6538962138e249d0b)) (q (ReplayFast.packedGroup 6 0x68a4f9c43923310b560ff82d48eab06e4071c01d01c51bde176832c89f707dc0dc441382ee07fc6ec8edc88070c2c1aa400183fe000407f82d589fa15fa0a2c2b9205e3da2087cd6d1ace1d546b540e380620e72051c03300620bcc1b4409f83b2445c0a4400183fe3ca428585790002043479f9290800307fc7948163021e142c2bf8579087a01a42af87430a9e062420980e303ae084439a87590002364413d8281050636146c183551b120ad46d982d7053e361a000c1ff1e52058c2af80e303ae084439a87590e5e426c39887b90e5a142c2bf85790a863eb43a181890a9e3a2c355810f088a12640e2840307f611a41c880a3028a027c85b800124b6282430e84fb0f4a1b8c30e86470c820b5410444fb9cca0a04746440382c610f4297806908ea18f41728355066236cc27d840313f513ee73b86f71ce1100e27d86790d46100c7368e7322620a0473044038dee39d473c840305021b1c4f98e628def0acc16d40e383fe3ca4285857f082615e42a18fad0e8606242a78e8b02c6043c21e852f00d2157c24c8e531ca2329c6c080e308ea18f417283551c9a0cc46d98e4b05660a8416d87570f7213ec3518a3b08061b1c52640e383fe3ca428587430312058c087857f082636042bc854f0d5610f42af83fb08d20e440718e4705023952071c06901c61bd437b90a90e66084405c8e5504f617dc72485bd1d57089412b44138826012a071c0e3008639340509111054a392a0a2c1c50086027a087c1ff03b2157c10887310e5a41b40a78f29028a142c2bf92910af210f417a929306aa005c79f911d05620b44087840f1f5a11d49379174821f018c0a5810f1d56082417e8eae9d570bf4755529385ea10f403482dd002e153c06d52918a160672947c20d07624a360078015206949c62c59270a517151c29350d38a8a434c292528982b60682895c05d2256093a943c42308b9177602e824e8b2b16541dc85dca50b19ec6f6865b0cb24382941c44107e14a0633a866f09b549fe1c284eb22fe16aa6ffcd3505f237fa93ec269062149ee3588728a4f30f9420e5277a1ea181a93ac215204f0d0c1aa47eb8fd620da187d027061d49ce2fa8838a4e3179c2da526f85ca17c43265095892a13726ffce21212a37fa936c05d1b6d431635b90c49853187c614507183d6024c0819070a1df0184877526b8ba23eca88ec0ff00d207f488e429b812a0b3406d423b85360a5c11d8606a4d3079c0a8526781fe15bc90552658b1a1822827c4590c32413a931c0e900f1112e30d844a867310cc1128338a1770f5c30350a7a14e01da6e2c3c31ed923063b4832a897f1a4446684bf0d361a7c45a806b00d2230493185011b8a14bc0d081ff114a13c485d9014a4c7226c930c31d108512fe34888b500d601a40118019097e233445584e724c2210c09f8de2a4c301ac2b5c0690046006493044bf8d22233425f86970d361a7c44d88b51182235427180cf00d601a40118019063a210c80a881d0fb205040cd81ff0ad614cc45781b91a5149860a0819ea4bf14bc418525d8ce619ac18b51f5804600640a046e58dca1a9269ac6871a693da615c8f688d4f1a443534f0b8c2647d2477c61311dd038e0718f0aa4b71ac45d7486580ca2192833c06320cd496617c80f2a4af16fc733908304b50ce62df83391d813b4e1e6803f00ed02a63a086ed00ea001c12b401382d23b4c1e38fd71042004c00280a890b3022c42c516f8cf645ba09dcff102751a9e28186a6a4ab248c20b85e30cd21932929c2e10ca149462f885b4a49f142c257472788fe04ac2508727202549361a4834701b541be2859136986f150c5e6d06f179a13c461b4831906221ea925c5330ff54926304873b0bc1491e04880970839491668882ad0829490e0ae924189ba2d8c26d5211a41a484244fc093012e03248a1889e82a7054c18b523f8cea1d3a482c66d0cde049242bc3910b65212e42b84f109ea212a42bc85709ee241291ec6730cd60c5291dc52f0af148e600c8027073548de2c688690c6948d634e85dc96eb05640d04b5b96b62dd2919c48b091e4092918c05b027d470e34f91c2a45f2c3c7918b1ca437150c694503d8d6e2b925d7c6b50d6e2eba796c38f091a12ca783c533147d3c0634d903c9b7b1cec73f4db7812e486a6d7cdaf1e5a36f41528f069b5f36bc14f82a91b6d36be6d782a11e0148b6906890ea45714bc6945229858e0a6a487c491121d489e1638608a44b0b1c14b5223851e0caa6f1cde302f2059c68152218342056c0fc834aa43f07cc08d8160a43b07d4812521b86ce00d284ed21314950dce1b983f096df01ac08f909c96b72dbc2788b5a96c7110c1de4b5d89c6137a327c2ad0c9d2d6e5ad8b5d09ce2d8a90cc69d241a19da90bc3651d79485618b811f0ced1b7633e86dca4272b8c1478b4aa4231a7c81e520d85de4832907c4c7097619da0aac155033548361788034a41710f42394bc9a41626c427a8bc8a41713bc27389b29e0b019478251c988a615b27c4c16109bd26ee7c489bb239230e283ac69f092a0bc433b4c3ba41641d461d4b8582b60c423e3c7c70d3e19d41894b75970a2dd2905cc0318aa139463f5209a36e1a92903c2f30ced1bfe03386fea40b057c3ba52038d2647fa900c117023219da8ffc2f1062547f62758b1a94d7189c7fb49cf9306) (ReplayFast.packedGroup 6 0xf1c7b54bc9877e0f0c6ab4a8f9376272e5e48a8f09ee13c44e54e0b92ea25be31189c28987187c4b744b9898612e433b44cf8992133c810494b9e620a2a489c9131c2a35ac1548e0a9227252c4898d6d01d2043a73ad20d0e9d39ce0af869f09b538de4b489ed025628f2706cdcf1c5937666ec8e37080235da6ecc40507fa35d224ec0eb093a37626fcc1d9029d15462a886ca9be310d43bf4ddb80b605026ecc3fd250d36d68b28a0c9b3f157444f80da9b37489c3264b9f8d621adc5cf4d098cf61f6a670c61f14d1104e6ec841319c1192e1e383bf1a8500ee77883031a1244fc325852f0ade00ea6cac6152339347e244917699af08741aa49218d6e1acc47b48b188ae15b244ac47f0256128241dc883112a20ea454c28f012e024404a8093013636d46ca83d9035623da437c8b110de22a446283d9124103866cf80e09243025c048809321fe335c74f81c91b35217642e84ef1241335e04b8091012643fc6f84cd585fe037a448c391248d0cce19988911475254629788e8913f033444f483d812a20f4672494b854a0a8470649418cf625024a4c66f0ce6175a49bc269051124be04d840c907b025441d8df91bb605a441e49139226335414f8cd692270a841528d1e8f87252c49b8949129e24bc3e1891291f3032404b80932285225644a8951051e23e2738c03300620bca736c3911e2e1bca732c6b30c2a1f6a24bc031092e13ee29584fb0a49398e8bf88ee9cc3107c20d837907ae0e8a2a2c3e30a8a1492729c095012e1be2728c555219d393e33c880290e30bf404f45ab8c3e103443885aa9c9b260c275897e9c9713ac277897e9c8f1b9c03a4def8b06237210bc2170a9e15e26d1c613224931ce61f8fc318e536462758d909b332f7c7e18bca9b2313c461a4d8988da0e6216fc2df04ca0a226c3c3bb09bd051607881449b0b1a7418d4d83851e0cba6afc6890d620cdc3944d098c9634243264d51a0ee0fca6a7d201006934e62aa86ce9a67122c2578d2f8a563cfc2924cab99563a5a696c01f21ed349602980ac9a4703ec1104d21872212b268ed2110069178e2f192550c95344e34b855b0d9d343e34a85d899ef33dc8714d0d8912342e34f815b09b9342689f86692009237e29988de8a73122429c4d079bd213f4681c05b095921fe19b82ed065520de33e89828233164c3044115822a046429347bb8c521a1c7fb47b99df605dc720473988663d5a397c6b30c221cbc3f98601231e195c84b472f906e1e9432a86c4850f09a41434631a49a1b3a2efc5f50d5d0eae33e87da848b09140e381c31b4509166cc81c91d39084e44288871106465c43f420fa07639ba070cd791bea0714701409d9bde07146fe4039807a01da000c0e1000237a42558039013a07060b5817f0306340a04ec1ff01c200041228de900720272033c06707561dfa0d8c02f1f49027625581a112bd010e2c68042807307fc6f484ab0af215fc254824501c200042af81b104261cc43979085214a426c01c85431f59010e913911e807312ac2bf85790226016c01c813906aa07ec035815b00820b7488f4039895615e408984d100d612a402d834d0272134c68a81c1041e0d0416880a3006a08c4021803900e9010e02185df1a45010e02191311a5e02722efcd1d1a4a399c690420f9d1648820e0c15b002d06c60c181ff0afe15e408981fb02c6150c7d68e8b02621a7c26880e1011207040bf855f1a963544033835f0856344c0eb81b1041e1cc439690850efe0edc3188d5e8363157c0eb820f0e5a1dfc15881b11a6613e673d8296836306c415d8d391d5a34b21b5c4411d3109161228de885ab0dac1ce424585aa13e40708001038a177c0ff84ab0af20d34254805b0abe3cfc3dc84d1022604e40b18d0d1a16343c72387bb09a634546848d4f05ae091468342d78b621772122c2b305ae1d5c39c8043044e09126a7d02104620a1268ace7b1f4934360e280e1007234341e48eb700ea1bb437787330eb2084405c82d705420aa475883711d49343601c81c501c23aec03a86ed0dde1ccc3ac8211017236223dccf3f087a016c0e280e103fe06846868139005e045c7d28d1500721ee475d8eb505420acc03a8cf7a1be0b5a3dcc0311a1a33dc3dc85cb1ca933de08480e103b233dc6a74d159a1a07fc0d08d0b1c8e25a2686cd851a2605a472945df89f20b540e280e1000207fc2af83551bd2016c2558579087a3cfc138854f0bbe1eec68a81390052343416e88249a2b07fc0b181a109a234522efc4ab00b604143248475072217dc16e82790bbe036c0148017170a04e268ac0e11a1e3afc01c81db04221cc48528f349a1b3cfc0e2810902261ee40b581d901c2084467bc73120da052a3ddced7079234523dcccf71ca60f2472744f983fe37a4255857900b60384000855f1e7e13e40e281630272044c6c28d8289f3038400081ff1bd212ac2bc8f3f0abe12643dc8d870dda1eec27c81c51b211ee60708001038a07fc6f484ab0af23cfc2af84991a2634340ed82110e621ee427c4e4986623efa686cd0d069a342c51c8e4785420aa468483711a0d36460708d13007201dc37686ef0e661d6410880b903b63b141a68ebb1b130b5c15082a91d6a0dc47544d87807201da6c2c18102da33da6c1c0e11a26394c01c81d902d2429c1084d818186035c23a4ca78a16))) (q (q (ReplayFast.packedGroup 6 0x6346b2816b05f6203c38a8765063d203e0c68df91ac914c60c68d6502d6076429847f585f6089416082550e8242a47eb90870016052219ec27706a9091e17d8d60831b06346be419980a2449a0c6c24720ee35fc1408d67033235bc92c87411fae0a0c6b682f9031a358419e87f51af1063607d82811ace06646b7925921521d5c1418d6d1ed235dc21d87410f96063482c80211ced1fd66b7817303ca053a29acf451acd10de21b814e833314d40cc47779a2235d2316c3bd06ca35c219ec1e5056e1ddc66980e91d9a05bc6b490790ef61d6419e82db0e7635ac04686db0c5a35fa3bbc1e521be35ec40787770fe9203e83681e5029e058c0b5816f1aca334c86f80fb1af642446b3880f0eee42a40798d6919db09ec6be480f82de334c0f287f51ada09dc6b482c10e3d1fd615b871f867a1b046bf41998332091e6b98dc11afd066603480fb111e35ac1408d67050635b415d822504a207bc12382550e7a423414885f90e821f2c6bf85fd1aea025c688836d1fd2036c2f685e7044e066438f805119660e7a0cccfe90922144c68885bd06da35fc1288e191e2635844078d631d7635ec26c81e7033214442af853c8a6b41dc21f843b088610846bf902f05860a046b3822504a201946ba808f1af635dc078863f0fea35c46e7824704aa1cf43a290a90f2e1eb484383db0a6a3f223facd67044a094407d8f29031a091c6b082552076379a123c2f501f635a417e8d61228a063412346399d7e11d222fcd7f0c7e10a407885bd056203643fa8d6100c607946248d69059a174c6b58e6f0f9a18dc31c85fd0d8235d46bd8dad097a117a624c1e500c60c0461b9087214642a4008825c986f002c0068e6885b318fc07882b105a20b3c6b48d6b1de2359c77e8fe305b11fd61dc87f48e4302341148ece88bf0ee414682271afe16f404682b1018a13442a185231ac2358c03181df0c6635b422f920b237a35dc2fc863f01e233b222fc5bd0a46358c3198d6d03be042c65985131af2023415880c507f6117c6bb8fbd0e422a3c0b18f1f029635943879055036e0c9c1a78d6e8c670ac416482cb1ad235bc1148301101d117e0ef80630c7e03c4319845f09e62162407c25d208e3912319c63f1891089e6bf80c5085210cc21a842f1aee35cc6bd8d75097a35e408c84bd1fd21d0c2a185551f7a1c8461d8633186e2fec63b84e5189905c66b081e71af6077c6b185bd045235e40b88d6f059635b46bf869b01b2034406584dd0772089c75d8d750bfa203c6b38231006a04842e5c5cb1af905c615880c503ca0c0412e87411fae053c0b8816320b2334a113c28d023100e62de8d790562014402e8cd31ace372407583d100721b9c82b82271ad60b347558d68844f359c2de822704ce35a28cbc63d0c7e11e46bb518f83b2076c8bfcd61061635ba113c2270576095a8b2c16302d244c60b08d60a24b0acc14f8cf6a23f12f46bc51178bf20a627a5c2c3222e35f41408f4b1acd445e3a08fd705fa053a881c01104ad03f603480fd01b543fe1e383c91aee15bc6bc50f983b60adc3bf50f78372358a15ec08d057a421a115c06d21c601d46b38037045600fc01a83691ae13a2e0c28e8aa1bf066407d91469d5b076475650a78c7e35fa84dc30b1ad1425e15c8d7e8df735f41418d6d0df635fa841c1911af13bd62e88d7c9b8337046b082831ada420c0b19077057210cc2df82fd04b61d043a28fd70f1e3bd40a65083a1063ebc37d8d76a10703ec7948d71009e359c802907784f635a2802ce790b7e1e3481d8ec29b8335fc07d818d1e5235c48028d7705023ebc6b3801d050609ec8a28d6d1ad2370417a8e7921063d12802d005205f0a0c6b650059afe10cc07d818d1e5235c41ac8e97075e42143d581ed0c7e03c4230855f04413f0e07580789eb70d446b74e97878e0f141df8cd31af21c7c6b846fb9d2e1bec66942d9853e0b6277fc08d1dfd3ab62608d609c8f05fc7668d611c8e0be46b78f5b01163ab46b14f5b8efe40d437380071e693d5e046808f1ad635d421c8db29c8f096c81890570006391a78bc0151d813bc66be8edd0502334a76ec0f105863b161e3873893e7103c4f9480f853e203a75fc40f1ae13aee2918fe89d6f0ad481a8f210452359c1b88d6a9d6b07a40f08d7b0a46358a758cd611d5f13446bd4ead82360eb2754cd611b92440a752c73b1ad53a7e6b68e9d9afa1bee15c80f1078e1ce46b4863f04ea359c01e86fb00f13a5e15c863f01e209ec1408d691ace16fc76190a90eae0b6a033c1f900ce0584260801d1af20f141e48d771f5e334a033c08b03f201ac7468cd3032206346bc8d65078a075c6bb8d7d01fe0a0421e82831b66359c13d8d6d1ad60a7c6b482b501da432477e80670ea53a361e48e8b898235e23fac2c508520ef426884c50b7a35ec6bc86c103d218e471287cb0fe9386607d818d20b2006c00e8021228a07b42628d790e9213446bd84cd00de3a3474b80db077a3eec547855f1d161b046b783071c313a5e6b883bb087610646ec8d7707962efa70cc06f1c313a360f684c51af213446bd84cd00de10fc68880db1f762a3c2af8e8b0d8235bc1838e199c32172c8f94e8b8a7e07a41a08d6e9cf316fc1ac8433076d39de2688f5b1af611e421a86c103d243e270ac143095d350606d86cb087a19425e4cbc91a82) (ReplayFast.packedGroup 6 0x35fc0c68d65044a03b403480131d821d0485487330eae0acc16d8d6b232e36cc2af8d6f03b6084204fc18d013e00841b2836d1afa05ec7d7814b09a206720bdc2831ada425c0c68d6501da0db46ba808f06ca35c40188d770832376421184bd1af2159c1e5845b11fa1ea43d387970efe43e41ed81d71ade144c90e8d6282971074933409f96c6027c085cef51ad103ce6bb80ef885235fa04fc4d1013e35fa05bd03b1b41027e0c68d651ac207647a5401383aa052c6b480f31aee03ac077817b19a606346b280b71af607ec0fe81f71ac235bc6b1810b05820c04045801320ce113404f4013816e35ec0fd8d6102f6334c0c68d65002635cc0b6911e816f05ec66980f31aee03ac0098d73029635a40ea80d70186109c0f98163212241646b38021077a16f405b8f211d9d07ce0798d7702f6334c0c68d650aca109c075814b1ad201940ea82531ac207e40f98d6f1ac60b0404590d884a703cc6bb842702f6334c0c68d6501d6004c6b9814b1ad209640fa8d6f05820c0412985bd1a2235d40478d5484b3052c6b4817b19a60dbc15a8d6d04fa359c1128d6301e635dc0c68d650aca109c0098d7303aa0bf488987150e2e40ec3e782590b7a34446ba85170a790dbe6b1808b021603cc6bb842701d6052c6b481d505fa419a0bdc0ef01e635dc07580131ae6052c6b480d707a20f346bc8d711f6612f42de84c51af635fc6b08f1f1cd20b0c62488591ade07d46b140ef81e635dc07784271af6004c6b9911f029635a40798d7701de109c6bd81fd1ade07ec6b0830103e235940fb810b01d6159c0b6809e81df03cc6bb80eb01de35940bd8d6f03f235840b581fd1af615940fa810b029621c46b4417b81e635dc075817b016e03bc6b280131ae6052c6b4806503aa0b04380873304a635840fd8d7b0aca08442628eab1af1094e0a58d6901e635dc07582c1189102de0798d7701d6052c6b4808b016e358c0f981f51ac231246b741eb898a3582077c0f31aee03ac0a58d6903aa06340f681ef19a6358481f8d6e81d703ac07790c882f716f40bd8cd3031a35940098d7301e635dc0a58d6901ae030c1de8d1100420d941b78d75083241640478dcf02c605646b088651ade07d40fe8d630a5a35ec28b8bba82f716f40098d7303aa035c0bd83bd1a220d946ba8d71011e00fc877417b829635a416082531ade38648cc8dac8027052c6b480131ac207e46b782c101e635dc0f68d6501de05ec66983c7084a203c0d9417b829635a403280f31aee004c6b081ed1aca03bc21281f31ac6022c0ea81f91ade0b048439085018607ac0c8905900a235c41df817a83d703cc6bb80131ac207b46b281fb1af615946bc857d03d60f140ac89b283d735e40098eab1ac1004e0798d7703d635940778425085a35bc0fa8d63002605ac42c4013829635a415a8d6d01e635dc0f58d65084a03bc0098cd3029635a413e8d6705fa14c2216c0f31aee07ac6b2842501de004c3b28cd283d703cc6bb8425029635a40c681eb03de334c6b18d6f01d620b2079cd7d01e6334c0c68d65029635a41418d6d056a03b40798cd30502359c0c68d65029635a4216816b1ac207e40f981fb1be235bc6b18d7b2152022c78f8e32885b052c6b48df91af63c7c3a8808b0016358c0f981f51ac235bc21683010a6937e66fc81fb1ac137e60fb8d6303fa35bc0a58d690602412c29ad047029635a40798cd3050214d23a8c0f319a60a046b3814b1ad201940ea87010e063f5c81d8df10ea235826f8c14b1ad207e46b782f91e891d460798cd30502359c0a58d6900ca0754216810b03ea1fd46b7442d829635a40ea875081e7052c6b480f31ade07e40fa8e191ac2358c2168fd7222510b66be80f31ade07f46bd8e1903ea07bc6b280e71e3e358c045814b1ad201940ea86ed21c6359c380814b1ad20ad48ce40f39afa052c6b481d501ae030c16080f31ac207cc0fd81ed1ac635ec6b2808b01ce37e42168d6d0c9237c439682110abe11e26f8c14b1ad201940ea8f1f0efd10b66fc80f31ac207b46b280e703e6358c04581fb1af6075406b80c3085a08442af8479029635a4160806503aa18f47af8d7f1be21d4a216cdf901e635840f68d6501ce07cc6b1808b03f635ec0a58d69058201940ea872d0e661dfc05484310b7a10b46b94df99bf203ce734814b1ad20c0416081d501e63da46b280e71d9903ce38a903b029635a41808d7d03aa3b9c07980e91ace467613f8d6ca333410c03e4e1983de07e46b281691ac110b621687768297052c8cc8d65031a07b470c8cd2a333052c0ff919919a609dc0b58d6103f20d528ccc17f0297052c7f1514581ae030c23c50df81da03a4864cd65031a334a0a5cced21921c340a58d6f1fd2334c7528d66829707540fc81f502963582864c6e721be33b466942b385660a7c86450df9afa09e413a8d6d1ace03a48714fe984ea35f27f1cd6d1f9309e46be4fbd9ae23ed46b94f6983da07ac6b08ffb1ac536b60f781f903ea35946d68d609d4b03a415b8cf799ee0a7c7524f1f886a35fa778c16f19a5052e085814a9d9f40bc6be4ebb886635fa755c1ed03063592737c7cb0f1539a60bf8d6503da38660b78d609bf335840f68de782fe35926e0c433086a35cc25e8d7a9b5b330c6b144478202111a298c531101f16fc6bf4531844a096429887408ecb)) (q (ReplayFast.packedGroup 6 0x35e40b68cd304b205346e483d11ada1c547eb81e120761bb46b48077000e09720b6c18d013e05b46b24259848e35ec25e8d7900ce0aec0a687151fae372481d83d10dda080c0db8d68848f03ac01883bd0b7a12540338d61057604240f384272146022c61b8d631ad2048422d4203a1be3b4c6b8926b1af9078600980fd059209646bf41b7a4c6001c12a414d80ce358408484bd1b92053207ec0671ac2042401880fd05920b2c1638d691ade35ac1de85bd1b1e047e8238da081fb019c6b082bb021200c401180290026036c07e80dd0202334c6b2816903b2419c0458d630242048c2e5411b80ce091a074c45b0779039e13782f51c89019e6bf806701d235b416582c7059235bc6b58d6901ce1cf408d85bd05f2368208dc0e70e7a019c0748d6d059235a41658d6f058e35ac08d8d7305f220aa08dc06701b21c72073c11b1ac6019c0748d6d059635bc1638d6b064e0b246b4822901ce036415d81090062423482a8295036e17e42fe851307f235d2074c11f1ae603a46b4806701b200c413383bc823f042408d8d6300ce03a46b482d11ade0b346b5832701ce437c04582bb023e334c03084330e02417c0db85130ef20b4c19d81450d7a1b046bb83551f6235ea08fc06701d235a4168818d234903a686f80e91af610d407380650236358c04582bb210e4214381903b023e35cc2df8ec1002a0eda08fc06701b2047c08e80310b95075e88690ef0b7a00fc31640e981d210cc2e640e980ca437c07380670236358c04582bb0e0640ec0748d6f01ce046c6b1808b09a235cc2df8f3681d30b3c6b582291d821732073c0670236358c15d80b103c6075c0f08d7b1aca35bc0c682d11afe334c6b484d11ae63a3439c40678236358c0338d7301ce078c75740e78052008c00980e701b603a46b28dc31afe111c6b6842901ba14f46b7842d1ad2046c6b1808b04063ada074cd7f0a76046c6b181d7040635fc01480230026039c06d80dd085a35a4032808b057600bc38187cd01d23bfc296420380ce35cc07380310e6d03a608d8d6303ae039c0338d7300621af439b842d1ad2046c6b1808b057600a4011801301ce036c06e853d040635ba033c0e91aea35fc01480230026039c06d80dd0a7a35bc2168d6900ca046c6b1808b023e0aec01885bf08660f846b281d70e06019c81887cd0c1e0bd42fc863b0d7a0d2a074cd7f0052008c00980e701b603742168d6900ca046c6b1808b057600bc217835b0d7a03a46b985bf07c235940eb87031dfe1f34296cd6b222e18ea1f0c0dd031a370c1d8ce970e72334a074c35b0d7a35fc21780290046004c07380db01ba10b46b480650236358c045811d05763fb46bd81e301d10d6e009853d1ade05741a5406780ca022c8188703251e0bd481d8066840740c417a834a81d3145c38087cb0a81039e2168d6901ce0f846b5811b1ac6047c0748d73088610fc6bd852d1aea35fc0f185170bfa0d6c59140e981d235dc2168d6901ce0f846b58d7f0452108408d8d630576007476085bf0e8a3bfc3c781e3076235ec1af84411ae903a607383e11ad610842168d690236358c15d843b087a35cc6bf8d7b0b7e078c77f40e78a7a35bc216811b023e03ac6bb843d087214b41018cd301d2039c6b683511ac9080e6b180eb1aee10e46ba843d1af6145c21d8d7f031a35940768d6d04060a0c2ed4203831a35940768d6d1ad203ac6bb843b1ae616fc511820304fa27640f98d6687c310842168d690236358c15d83e103c6075c6bd8d65088610f40c68d7f1ae635dc66985bf1d2e06ca1f0c421085a35a4032811b1ac6022c15d801d0e06421c81d90851afe0f8421f84391ae635dc2df8f170763108406383b110320f14669908320b10f8608d8d63085a35a4017829906b735d46bf842101160aec03287050f36421c84287030f9a17e431a835b0a2e35ec221843d1ae635dc2df835f0c6e0ec422a83dc86b71084018801d07c20f7c1ad83fb073a35c2307c52707f117362688d728a7b046c6b1842d1ad2008c01480131afe14f406e80eb01b635dc21d843d087235cc6bd8d750a2e399c737882e8a7b35fc08d8d6303c210b46b4806501160aec29e853b0e061c04843903b0f9642142e68d730b7e0edc00a910e8b9b046c6b181e1006213442628d7b1af21b0471282ad1aed14f634d85bd1afe046c6b181e1085a35a408f811d057600bc33b8593053235ac77f853b823a046c21a84331af63fb46b945358e061dec800453199da334c25ccfc91d3d10b60ae842c88b7174c2ea8676885b047c08e802f085a09ba226c2751acd10b634d86770b9a35f215dc2bb1afd108e7f48d6685770ae46b68fc9057510660b78f9487b7008c01480ff22410aee6b482c11ade0aec0d88d6a8467133c6bd8235046e12e46bc823300660ef46bf8d6b057e0234075843f1aea183c2fe83db04f6334a1edc561085201841e88be30ae202cc5fb8bfd17b2118429d86de86df0bbc8be9184858b018c032909b1ac109662148433085e35dc6b98d75012e2092129c429058a421a0f9cd69044a35cc7608745215240ec3c78433058616fc0b18065031a35941db83b5001e07cc6bd814b1aee03ac1e287031d5a35e20f9c18d1aca077484380ed1d9d076e2de83b483ab203c0bdc2791ad1052e6be902f0502359c07f843d013e35cc84b827b1ad2) (q (ReplayFast.packedGroup 6 0x27e0c68d65013e07746bd84d10df635ca04fd02f02da425c0c680eb0df635cc1018163013e35ec213818d1aca058c108872d0f92027c6bd909705a6056c29f86bd04921dfc0329076849302340458d6b1ac609241aa42039aca03ac22284c509a235e46bd857d0306109c42a885121b105b60c68d650aca159c15d414f83ba3592073c1e703d245fa05dcfc9097a35e41e8844300c235b426884cf1ac2372410186e70de2429438687ad04a609bc07382f51ac6053c05d90a71afa05b49358d7084a703ac16882cd1ade35ac6bf81e5011a094a15ecd6d1f7e05fc8c781ff05ea437c038806706160c341828d61033641e43ac82bd107a08ac373870d1ff6042215ec2b308450aee6bc84c11af509768928d6a841b0ad486f806700264294854807d036e058c6e482f502c1078686f8187a14e11820a8cd71007e0f44853849d0eed05366b081e51d5104961e483cf1f79047e2c685b8823700f415c90df0e7201e46b486e700da42b400982b905221ce46b5829b1ad102de6b68d6519a635a405b8d61056a01840bf90df00ce004c0b080851af613142838f1f03ba35cc72386ff0b7a0f0c2fb8d71021716c414240b785fa207a058d0ad016e02c46b540b7885e0534047806721be02dc38c830b058a35843bf81df02130eb46b140b78f0a16f42e88d7306be0eda058c5fd029a0a442264077a04a358a033c0771ae63aec6bf80b1023635ec011810b1ac602dc6b6912f1aee01dc6b981251ad216fc08f80671ac20aec10681d91aca06341d840b780ee35cc0928d690b7e046c6bd80b1023e019c6b082bb004600a410681d91aca06340d48cd31dba35da058c1251ad201dc6b980671ac20aec0c380b11afe16fc6248d6f05960b3c6b68d6b05b23bf46bb87450f1e399c73c8d751f5a35c2058c0d9024a35a408d8d7b00ee35cc0338d61021202c407590df1aee35b40f082c702a235fc6b587150b7e02da0c3cd7f030e042c6b1811b1af6148c6ba8513024a35a403b8d7300ce358415d85bf18921e1c6b785fd059e35aa0c3c0d9023635ec0338d61021202c407590df1aee35b40f082c702a235fc6b5870f0f2e0972092c125059a35ac04682bb059235b486f80671ac20b446b781e50212061c1ed8d6484bb042c6b180771ae6144c29188331ae9061e0c68cd3024a0b246b690df00ce35841688d6f03ca0b346b5808d018a046c6bd82bb02121e240b191471b9104966bf812519da334c03b84b91ae5049608d8d7b023e019c6b080230052004c6bb81a9087a359406d81d901fe334c0b4811b1af6042c6b180771ae6019c6b082bb02121e2437f808f078635d46b885231f59047e01180290026037407580db087a35da08dc11f1ad204940858d630a5e046c0c382f5005e047c6b482d104de09746b5808d1afe16f40338d6103ce01dc6b980630576042401187890e0a14c43c78d77105235d40b590711ac909764918248830f047c6b4811b05a2019c6b081e700ee35cc0858d630246048415d8109005e49a438b878f024a428c046808f001e35ac6ba83b70b7a3ce41378605061a19da08dc11f1ad204946b780771ae604240338d61023649a438b878f20da047c6b481e70216358c0908063057600bc85182bd001e35ac1db82cd0b7a1d3c137411f84ba0d6c6b680771ae635fc2df811f00ce35840f382bb0212061c61b90a2823f019c6b08109058e0b2c6b58d6f0602047c93443e19eb635921adc35b1afd0f6e0b5878886b7437c0338d6103ce01dc6b982bb067716fc106425983ce3b32106c20d251a0eda085cd7f021635a40338d6103be01dc6b982bb0b7e10cc1ad83db1ada437c19d830104b235ba1edc35b00ee35cc0858d690b7e019c6b082c70c6635aa1adc0771ae6042c6b485bf00ce35841ad82fd030d0d6e0338d61021635a417e833b80ee35cc21980671ac2077c15d808b021635a42df9030830f01dc6b980671ac2042401180290026037407580db1aee10f421c8d7b030e35d2085c10b024b437c7f1410b8676019c6b0810b059a0b446b58d6f05f60492085c08b00ce35840ef82bb02160cec084802f04de0bd4851433b80ee3aec6b9410b834a0cec0338d6103be022c03b8d7300c60aec6bf810b19da10cc13a8cd30efe359c373816f21c50cee03b806721be35b413c810a829b09e46b6412580ce358404581df0576018c29a410b920a25242eb8671024901de0a680770215099e090812308b5097603382fd1ac1096616582cf1ada35ac86f8efe80ef019c6b082fd00ed091e6b78db31ad507860338d61004600a400981e0829b00c40a683bc83c319a40828d6f22120c046b4416d807e03ac24e845d1aea0fec6e6414d80ee0bd40338d61005e036413780fd85fa35a203bc077088635ec0338d610842079c21d8d7701d6042415d843f1aea023c8338163018e007482c8ef080ef019c6b082bb0062007400983bd0b7a01dc6bb80fd19a606341ed80ff1aca41640ec826702c610dc6b440fd81fa35b40188495077a019c6b08109029a12f46bd81e702a23f5c0b790df0b7a019c6b082bb015235a422d81211afe358c21a8858829b03f46b690df00620ef42de84951fba019c15d84db1b9205347eb80a9021503f603b8d7700620ef40118029002603f408288252222089a03bc031077a16f40338d61057603ac1238d7b097a) (ReplayFast.packedGroup 6 0x18f423a83fb07be144c0d7807682db02c46ba808f00f235cc21d80fd00de03ac0228d69056a437c009817b1dfe05b4123417b81d601146b482b521be02c46ba808f00c6334c03080fd0e0a1e6c6bf82090ea601e46b9843b03ae16f47da83bd024a35c41ab8d79007e13148308d6102d206346b2416d81fa03ac0228d69056a018c66990df00c2019c00990352062001c17a830120c205b46b0414d9ade046e0f281e91d6102c603c8d731a2216f46bf8d7d016235bc03c8d7301fa03ac86f80451ad20ad46248d61098a35e41b6843b00c6334c08780a90f9639da087c063030a334a058c0791ae610ec07e806f00c6334c07580451ad2437c0098db31ad634442de80b11dfa1c846b89057007e1b9c93183cf1af2131425e8d6103ce35ea07ec0791ae603bc6bb80fd1afe10bc3bb40fd802601e46b9806f1afe10bc6ba9073084203ac0228d69056a437c0318cd301fa043c0a68d6f1b66089a087cdc11afd03f603c8d7309a23c7c6bd407980f201146b4880f01d60ad40318cd321be019c00981b3079235e4087811b05ea03f46b081610982063c0a78d7a81fb046c02280fc828f0bd4033801302c6051c898411b82f635dc0318cd301d6437c0228d69056a203c6bf81b3078635c412d87450efa495c6ba843913e609242fc874c821f043c03cc42b086235d403c8d7a821f03ac0228d69056a437c05dc33b1afd01e60bd8d77087a018c6698079078643fc75f847280f303ac0228d69056a018c66990df0e7235fa022c06319a603ac6bf80bb1aee011474e8d72808b02ec6bb8045059a35ac15880d901d6018c6698d7d24d635c401f83cd00f102ee6be8045059a35ac6bf80eb017635cc2e88d11021e35d205dc045059a35ac04682d11ade35fc15880eb21be018c6698061086602ec08d8d7513e60d9c2078fad0bf249941ce8eb500ba1c0c6b390d70521046e02282cd1ad635fc075810fa1be0b4c2fe8275021d02ee02282cd1ad60ac4075806319a635c401f83c300f3437c0318cd304ea01e46b386ef053e3c9a058c11913e501160368013017635dc8398d75016201146b940b1817635dc03680130876036c0168d7d0ba20ab2022c0bb1aee01b40758013016235ec21e829b1ad635fc2fe80451afe35f421e80eb00c6334c23c90ff02361132022cd7d1ad6437c31e8045089902c605d8d7701d6018c6698067002602c41e48d7d1af235fc0c880e703ba079c6b28d61031e05820c8c2b906be10ac04790df00c6334c0309087210a0edc15c90df011e018c66980610e0a1e6c10487530dce09d46b390e31bce063615c857505b618f4312847107f60f72058c42b011e03ac86f806319a635f46bf82b9016243bc01e844c8163018c66980670026039c0f481e71ade358405881610dce058c03e40bb9afa02ec6b9817b81d60b4c0318cd31d3e35fa05dc0eb21be018c66985d104ea02ec6b38d7b007a109c6bf8233057218fc137819105ea039c6bc8d111aea023c36d81ea828b3f246b440eb82f635dc6b68145031a35f413f82791ace35a407586e720ae3b0c6bf40eb80c6334c01e80eb1f86438c1e8816f03d635e20bdcd6d1afa09e46b48d7d028a10ec6bf801300de44446b582bf031a08a40318cd3002609fc16e82571ace209482b803d01261b9c6b18f3520fe0f820a2c18d1afa018c6698d73028a05ec3248d7f1f9235a4161825304fe359c01e82250406095c0f990571aca1b9c79a425386be0d6431c8d748493103c23a4203867209fc6b341f380c6334c1e484790aea35e20bdc1451ae606340098d7703e635d40bd8d6b012a44448848d6900d635840318cd321e61e3c37883c701d6080c37082c11ade0d4467c807c840707640f283e082f707cc6ba8d731aee35f40bd818d00c6334c879878d20763bf20f9cd77028a004c04b91091ad235cc6bf82c300c6334c0758ec4828b06346b98d7d00c6334c13f82791ace35a401e8d7f1d861d1482b878f0dce07540a28d7683ab0f1c7e1418d831a07546b9418d9afa16f40c68d771c223ed4688841c831b018c6698d7d04fe359c01e8fc91ad203ac0c68421088610fc6bd8d751afe0b0c0b281f307a235e426282591ac107ce04780eb00c6334c033801321de078e0f18076831b018c6698d7d04fe359c01e8fc91ad216f40098fb31ae20f347e186e720ae49646b782cb031907560ea8d7c834f45946b2419187a215840d38fc2831b01bc06d802d077905b60b1816082970ae4843406380c635f20a2c4391cce35d204fc1451afd018e0c68d65013e358403181d9029635dc075828304f60a046b68d691ace05ac84b82fd1e8a1d04854903b1fae1ccc3ab814904220b6c00584510e05052e8178d7f013e35840c68d6501fe05ac0a58d7b086a0a046b381d900c601a400990df212e09ec6b482fd1e8a1fd48548d6f1eae421a04fc09f1aee0a046b38d7f02da35e40c884c5225235cc13d8d71200a35a20b6c09f1aee35fc07f816d1af610d410182811ace06346b280690026060c2b181f308760a0c6b682110e6a1cb43ac87c9056614fc6b586c11b6635ba0f9c18d1aca027c6bb816d1af6158c0c18d7f086a080c6b981f300a235c4765878b0e6640bc108d0df042107ce6bf82811ace03fc82c827b03e505b60c68d65029613040b64203831a35940ee8d7b1d5a052c0b6c1831af1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26076814a800b001479782a51e11001615482a11e05000e00682e30006425c6b64003801a000c00280ef1b8500160018063001635d46b28ebb1ae600246b08cd3002635a400286e70e1a415c68885bd22062082005c42f1afd00166b280131ad200246b0806319a605a4008800d020e002c0018ebb1ae6037403a800f000a35c47da85bd01523f5c4104013884600246b0806319a605a40088d6d001a037467b40118006003408280f28017000c17a800b1ad203bc0048d61001a018c6698d771b8604146b2881f1ad9002e006806319a603bc6bb8dc3020a0af46b24003801235840318cd302de000c0048d6103be358c00580670759000e00580031ad2004400680dd00c6334c030803920c10046033808b0211000e0318cd3001235840b7800b000600f43734003801a03740318cd300ea004c0018010807b1c340048d6100ce444c0844013801a00246b081d91aca370c0f38d7b01ba018c669807d1d2e0f4488f8d72802300446b680091ac2018c7828cd2802300246b0800d01ba018c66981011aca0764766400b801a03740318cd300c200246b08d6f03ca002c84390a920da004c6b48301008a00446c7401380c6334c0098039807a108a009c0091ac235bc0f2806319a6018400680dd001641ea007c06319a600fc009400b801e35bc0048d61001a03040318cd300ce02340478003001635ac6ba80391ace08b49368d7100261b9c386816f0169011618082548027003406e806319a6019c00980b100ea370c0d340399ade018c66980091ac205bc0318cd3001600246b081e5001a037417d8038801f003c6b740398292410c871400f801e022c6b18067002606e2007c0091ac207940318cd305ea003c36d8d6c801f003406e806319a601840048d6103ca421c83682f500ce004c0808d65198643da004c00d00c6334c00481011aca05fc0228d69001e415c01c82f51ffa35ac34f800d001204046b281051aee03140318cd3244a13e411184bb04aa35e405c8f72807300240a2801300ce058400680090202018c01c800f0f0a003400481051aee018c66983c71cb635fa022cfc9001100e60d184c51ae5003e373800d001204046b281051aee03740318cd3001e35e42628d73078e05fc03e400f87a2060403e4009801235cc2628d791ada00e46b482b500c6334c00680dd008a0f446bb8dc3001e35940928733030216f40544045801235cc2688d7b098a35e40318cd31ada00e46b4800d01ba083439887ab001e35dc2138561030d003e0048d7309a235ec2628d791ada018c669800d020635940c081dd0ac60842004cd6d007235a415a80090dce1e1482b800f101e095c00a83b2801f00243738d6d007235a415a806319a60f246bc880f0982003c6bd400980c6334c01c800d01ba019c009800902c2058c871807500fa359c01f83c7079235c46bb8dc31afa35e405b85b10a023622004c06319a635b401c8d69001a037417a80091af613046bc83c9021e01f2004c2b500c6334c0068431008a07746b28dc31d2e07540db8009025e1d12022c00d01ba02ea01ccd6d001a037405f806319a6018403380130072058434f830b061235bc15b80451ae601dc373822b1d1605fc6bd8d650862039c6e18e9721ba000c0ea40779ada00e46be87730026019c0b0830b1ade0adc17a82751ace01dc6bc84c11af6039c38f407780c6334c0c28ea4808b004c033803902c20c2434f800d018e133409980e880730034062815b007235cc26684d520423bd4137403982c6003406e806319a600e437390e3084500e63c2815b02c635b401c8d7b212e018c6698d6d001a0374062800f0b7a252c13a871904ba359a007c4310f0a003406e806319a601841da83b7078e003c6e1814f0efd00e600680c500c6019c26584d3010a40846e18e9704de10940ed400d801a01e46b98039088635ec0f380fd1ac100e603b8d7700f235cc037806319a603ac0228d6921be004c04f8d6f1b6635ac08d85bd1dfa415c3738039098a35e40c290f08073018c66980451ad201dc6bb801300f235cc037809f1ade36cc6b5811b0b7a3bf482b86e7016235c40068d6103be079c6b18d7b0126132425e80db007205c208dc00d00ee35dc03c8d7300c6334c07580fd1ac2079c6bd84bd1af23ecc0a840fd80ee35dc07e80791ae601146b480eb00c6334c26284d11af235ec1e88561041a1eac0f0409f801a01e408d8d72801b01dc6bb80fd00f235cc03780eb008a35a415a806319a6437c009809f1ad6051c6b8803f079a02c487786e7011e003482b8d7504aa10fc6d982f91add051e03c8d7306ca027c6b5809500ee35dc03c8d7300de03ac0098147077a36cc06d845f1add051e0318cd300c203ac86f80451ad20ad403c8d73087e35d42218d7b1c721d4c03b8d771b4a35fa04fc0771aee03f4075806319a60184046809e816300fc1e68fc280ef01e46b9843b00de018c66980eb008a35a486f801302da05346d98d6b00ee16f47da8d71007e02c43cc90a5215201d40a38ffc816301e46b9843b00ee16f41de8357016235d46bf801300de05b40a68db31ad617f407e80671eba0f7428983fb220205ec0f18d7a82f713442b98e3a80ef02c46ba8d7f00f235cc21d801300de05b40a68db31ad617f40228d69045203f407582b500ce3bf439e8745211a1e5c3be82950c6e) (ReplayFast.packedGroup 6 0x1f4c40a81cb0a5e23a45648ddf16961aac4c682050575072e09787d301322cbc15c8259169104be0978b151f260ae45a48255075504be7c982b9169204bc14d81cb0722464c5238b4b0c3a46ba14dc2b9169202645978af308b204045a687d3102a15a42b6852f040a23a44c68ac90d56377c5a5412f82022d347c9869701322cbc15c8b49160a115c097822b8fa6478c2b4412f81322cbc5a48b0508ae186c3ed8679169613fc2388cca82030ae45a486b1020208ac14d8b4b0d7e19e4097429b85722d2404c8b2f04562d2c3408fee84570ae45a481010c523d3c5a04101857204043558b4b0d0219e43588b49025f1a9440b829a8203026459782b91692263415e87d30fae1f443718f99057e2d2c0808b05025e1a1c3448b41159208ac5798f75213d04be3928099165e0814358812f0d862c8c2978d29034a072c0e681270256239c58a42bf8faa205c43d42bd81322cbc4c6820505722d2415dd04d0ad90ae615c926f16710ae612b927316960ae47c98a4722de205472c8ddf15910ae69398b4b169a1a047c283190c42291a15ac6830569095e12b8af2856b188418c42b38a660e9a12bc099165e13c427982571695080e314820285530c6435286611251040630d810084b3407c57942578d562632119c26b0479026604c82a883972ce47ba8d088133072c4c6809904ae08ca04cc09904b20ae47c286790a5e0ad42a18a0705662c8a15ac0990396263415a831d159211f42a1815d164611fc58a84af1a0e04e215ac09909c61304119c1cb131a0c7456482b9169a0264297823305762d220e5c1cb162a02642a18b2308fe0ae47c282b4839708740e542bb90623cec1988629062209a45a041cb8132142c0e582b9169a14bc12c8adf2512209c19b8ac883970ae45a686810cf2026429781cb1592096456f83370d8d072e15d8de90312142c11988c3118a020c0a7857f039611d215dc50b013210f42bf42b98a9a026215ac6790a5e096450382b395be0ac60d591be855f205c33c8f850f0102de33e80b681330264154c271169502662b8809904b626341198b49169a0aa412c8b4104ae372a154c25b131a15c45a68f850552095c11986811eea0c62156c0b507390aa618e91951591096e282913683970d0c1a0846a8133026410e90808133026458a844509fa15da04cc4450aee26342228571169a138c12d8b050af607fc2818b4b0d021a9440a87250f5e281c09584a11266129423e8b2306f2149c20f81a50132072a14dca47052b18743c0425b84662d2422a8af284b308cc5a482558c3a291a119c23304b2095489f8b4a84b3096412d41eb83d612b212cc29b131a143c12c8b051f0a2bcc14a86ae853709545a5829b0a12177a14dca0704aa2d2c0b18259160a2bcc58a813d02560e04276850319820a661cc8e2e852b17bc2f48b3916820a4633d85830c3e3f3c451425984b2096e12a8b4a84b308cc281914084ab0964579823309c613dc12a857884b315c45a68f850cf208cc43d881704b609648a08b0484bb0d4c328425b89c619e411986b110f6205440b87250f5e281c12c8b05229e07fc10e84fd131a2c540958933039a2c8c0d2921a84b30fec896878084af13dc5794255843a2632129c4fd0af1091e24680b523d108ce1198469160a091c58a844504e2291c2a68af307022d2c33c8f85109e281a124c379109d091e119856f0a861224256837904e22d2c1198469160a46a42228679140e213c52342338a96153c32888c3118a0b82042c0851ef108ae2f28d2a845308a4646862f192108a631386291911089e6478c970c4a3252112c69b09b9088e33d867d1795084608e82f2841b188c3ed42098b0641143f585c084073a6c32040798c5201e20c6c4ab031907ce08684d883d715dc678857883cf162c8bb413b80b612ac09d41e59f8213047d441e385a209ba0f0c5332035077e35b82ed1015076e2aa81d9892218aa0ebc561208907562fd88c0836f476c5e78383181100e624583eb1a5e12ca009c58d0072047c43b822d00aa004a0d9c6950aa106be80881a7906a1da43df8667065906560dc81bf03ee14920c8cd3f07fe34f20c7c8931d01063602d90b3073d061e0178033237614741cf418595de2b9c1c38ae883032814589812b131505f607a80aa82f71adc3ed417181f6223a0b6c6950d9d05a60ea842510c10116147804482a31e0433085a4829f0cf4188414d843640720a5c26506822e120a4c54b0afa10ec26f41478c061db419541458b9e404a099cdab08023ba2097c5331a8d0496311861f1529046e30c927e821f0fac305410989ce0c62080c4570c8103f66318c5d18bd03ce1c38f2481df0e4c25940e781d6039c3428e5916f103ae2b880e681d3197432c86e881cf1a0459440bb80b2013c0cf40b988aa23b205bc12b0dd102d60188021027102c60958a0081532c5c0958a08813f2c3409589fe800b00146df8db1053e36e2047c08f1bc205e4680408f82ce05bc677408597920f346a5407d8b2616342fb40798c32160c32081950b4901de31a82d50c0d01d62458681196612cc27183791cc5019e2448d2080c7188c89140618c46026c15740458c2246aa01fc28f10fd00f603883d480730fac3064013814e031407c8ff90531004683e841c801f1ad433e8e82801b19cc33583128017378c0b9818502f9)) (q (ReplayFast.packedGroup 6 0x344060806d00d601a401180190272095c435800b050a029c41f884d10921d1c275852c84af008c00c813910a502163ea88170fa61ebc80a86a5120e24f448f865d22d1009604285070b362334034830d00da01ac9308289050a009425982571135009601282d68b37021428380230032166c09c45c580de01ac0348f1119f617147434507919a22d4042806f00da01ac2e684890a0e13c425f84e10a5e49842f2889a8a0f173445a884909ea141c18e88da810b47d404288a48a0f01b403583111db2141c198925f12150216042806900d6066c0ff85d3033e138c03688b5119a01ac25f85d50a5e176c2f2c3111db20cc441888d48bb7477423d45d5919a01bc035850709c211f4455889b0d0a1a9440a881d0f5e1f648b4856d117611648ab88c6810b174c037806d00d601a4288800b10920a241428d450109174e45285d301a2030401380230032009443585d1073e48e41ac8523052e499484945d380d601a410e819a8ba301bc0348ee31c6a38b41e18cee8b9f087403580690ace3c340cd45cd8a020eb22e5d1e31ea9171e23f80b68b8b0f3467e459b8a16159e0358069043a0682212c52f20350ebe21283ae8a4f1ad43c042558c3e0952283c06f00da01ac12b87748953034c06090e487a70bec17c8e6a85fb0bf478d43a58c22189432042b98cf6414a151c45f063109be1c1884e84cf099c6ac8dc51ef5099e78e864b1a99098e1768ac284a30e4478c42378a0e1a448c542358c36238a0e3d20109520ae20e2d24d0179061e0c381c7038a38020c3c0030386369a0c2c18516220e04580407b8136000a038c0c321d90016028836504f609cc034807104ee01ec00283bd019a036406b826f046a08dc0c3848921aa0d2c0c9c90d03260d52002c07b04ee014413d827300d20d9412885d5091214041338135204200d404a8091000a222a03dc05106ca09ec13980692252416438880bf018e3f741de85d304c614c413384bd00f5099e3a1825080f70d941de8035092a174c133807b0e761822133c2670a4d0946777839e80f70d941de807b1dde0e7203dc3f9083501c6028859b20b201a4028826106ca09a475e82f1005209dc2b38581092a09ec32783bd16c61a7c1bc83a504e6094403891530a72138c28382a300f63f9419f8d8b0b9a17145a183d30f261e543d7881b0b8e310c61986110f49171e7918c65093e197435245c58b8a2d3c34183d30b8e1f9c3c845c58b960f4c3c987910f5e1f9c2e285c70c4a197424f8c4c8b9b2bdc57885cb8d0640548b085c68b370d940288069017e031c90683bd04d6174c2b3451f9ede3dfc1df8f8a86e7147c22083728b2b22044418627110d15f6313872e826704cc7794567a38634722b1c33b0961158631488de831f224c0c78d8d080a3a222a8c57f03e215da2a0cda91bb616e229fc5f31a5511be23786508a7b1ac435b8bb88a7716642cd833a8a6b3fe48d1862a885310a47e542fd85fa39f2298c069009a353a296c0031c360a8471140a98152263a274cc5509d231fa113c229044d03ce1c3910b01e508262718079088a0f142be852f041103960728f3f095d148e20d8f2b0829144e2898c210c462a9a289c6210c3e2a1a287cab1154e185c64045098bd6193226cc583114513560418284899f0fac0ba44b99a4219c4379449d8b3608f224bc6870a664022239c5f30d5111ae30c88e088c30814274872688bb118422e91c7161d11864bf898709ca260a22fc6b50d6e2b5a22ec4f309d22ba222dc67b1b45114627f8066889b116457b444783ee06f20a2c47f03561adc00786e90ac6051221fc459218910ee34b836521ce0ef21f3c3e7102910e622b86468637139c49941ef8d42337a091c1ef1a2504860df812300621a7c09081bd20ba035c0fb920503ea0c6c1de4437a41a00d42cd89148457187c11541af8a6606ba21ac54f1ce510ce3088098885f36d458d442d8c4e1844476442b95aa13ac568442996c63bb2211cd110c1510860d5847f12761bda1ffc37b101906be0d581ae8197032c90683fe842f141410b44119fe2376a1ffc69f207239d204fc09f13090f9e3d7893287c32644505812b16310f7e87d880c83930eac3e9867d0702114c27286dd0ada0724420431b88b60c6a1eec33903e702cc2a181f287b712440f98524876f12442aa8ea30d2e250a1dac80d0a5e43f21d9c1a510190ec63428b6c875b12fc74941f3892207cc69443a78e3249921b6d06b162d0d9e24885551d461a5c36790d506bf07d41be435b86ae23921acd21b0a8601cc2bd435789820434694433d89be136c1b6843f1fb9048609081be867704d409b803486730f9c24b432d8c321eea186c21d194d0b16162841682e301a40b84197832e40a2184c5931a1d0c062808d0c85b71a6c2ca42d98d2e439a16ac4891a0d0b36178921485971ac48ef42c98cf23f82163c6b321850b1642d918685870d1c05e42c18c263e8a15fc2ef23090af633c8b268577122469342b980b2403214dc139027a016c68c405780ae0d9c208839c84b3148c7e642578cda3d1a042c08517920f241e283c11a7d02160428257079e0f2c6a442579ec60f4469d4085810a3d9212ac38709ce32aa115c6790f020c643f0865b1145072e8dc8108825f1a4435641018fb61164115409984ae281c0808b4d01322cbc15c8b49025e) (ReplayFast.packedGroup 6 0x188c20440439ca6010a3d3c5e70ead1e6e02990c68dff179c60343f38dde0fcc06b81430dfd1d6633a875925151e661c28383137d1e5e27584f713a91e5627584f713a11e461bc86dc8f1b08142b6478b9662139c58b47898346044c0d047878d0a1a0c5c4477f92960a223bec68522b91dee35991f109ce31e23bcd15b162507e60fe81f909bd152610c85488eef1ddc52b861314b11dde30b862117151dce2a181d080df19ac037476d87021b723b2c76514d2185453947658c2e188c5e0439d9bd202d41ce47598a8e0d7c36747578b16215a3aac4f709e2277a3a9d1e71595153e2a781d0896b140425a4751867624323a6c50b039906ce49881b28e8b04f4001454d835a153449885c48e831acc0e4473d8cc6127a399ca41147e28dc0d389ec8e4f1ccc3934739892a16ea392c38f0e491cde247872c8e6b187430d8a808e67184430e8aaa8e631ac43598c928e5f2c1c04c83d916491cb6126824b00691c8628387208e4f321c30b8aac8e4b162c1cb86e08e430cec92745498a9215ea21ac48909fa10d216fc2df01b51c7e2c690748e3b07f42ae46df86861b7a136c69d04da17622ddc69f24850e361c685b28a3b16ec1c6851c8e2f119432947158a02019a214c58f08511196236846501b51c3e4b289c3013625d2386cfff20e91c0e14d8cb28dfb0cc437e47018912138237fcf4308821bba11dc23b0c151bee28590c08de332843aa8f428ddf122c69746ed8922155c90246e994522aa404d8c228dcf030c063855c8dcb06ac6ca46e18a0e174236fc157062112d625a84af095a0e2c19d44b5891a141c19d839309691b6e3618f588db3457c04c439d85aa0e72361cd03095d1afe0278567062e1afc816439d873a0a4a35fc671099a48d2224c3d708911aa624586a88d5f0b8c1aa415385e2054a356c61b0a4d1aa68b8902c8bc70d0c06d44938926178a34cc457109d069e19b924b0a6606ac0d34639835e2bda1dacde909fa0a4c0938000835f088c55d869915f22b445778aed13f20cdc0d78aeb004e18e419b83b48d332aec1118aef063a2be4568897f066e08742828a390af2188436c43b58cf220241da88268ce714bc0e8c48903a119b61bc81eb89fa0a4a0e8cde909fa07aa0e6c21d0dd500060e6800103a1077e23f81de8cd3138c91d464f866e3e643b387fb0a5e193c37b46678a661b1a327c1a51e850f7e0d583de8c6f088c57c43b58ece0ed2111c2231fd618da325c6cd068e0d24174834d0ba5192673d829c8c7f19ec46e46378c6e2bda31dc1c505d30ba4803463795de18dc31cc621147118de31b8e5115d518de72c8ad10cf2009c4fc81ab157620243b389010ded18ce34b8d3880db1b3403686ca8c630a3c04c462d85c60b7406d46058912178a2fdca1912c213d450a42c58aaa0b122acc0270fb502be06280ae880b156406d43fd86a21b3200cc18f02de006466e83fd080a336a2f7c345002e17122f4d1d311dd071e8ba8448827f04fc5f041c585b2071207bc0f70155002e00581c68ac7002c2b1453b801614ea21bc00b086d0cee005833a8197002c06545e580163cf22f1c00b23d9071600581c48bb7002c83945d5801639d22e9c00b1a811746005921888ef002c23b45cf8016367a2e6c00b0bc5010e00580428b8b002c92645a18016494a2cdc00b1b6d15ae005922c8acf002c906451d8016147228ac00b1b6506ee00581ba8353002c0d442e180160b8206dc00b01b500d600580348a0f002c7cb44bf870e26ba254c6d5230602aa1adc62119c10b1634b835b076d095e01383188447394411141b380161a540d9863084ab0e1c12a865b0cba219c792422384ae44f45748223054715c466f422384ae088c01382a312062f545ee8a6d0c421e0440b901517ae17ac16242a395ee088c568847f15de27e41518e5909510a8e3428a390c420a8a254c027149e18848b782b1102a14bc80a89230d961a645af4479912a04ac28a43ad8b26492212bcae904ae1aac575825715a209c44bf89f908c22bb212bcae915ee2bbc57a8e59004e186455d8685021215c457641df83be1684791406d80da0b3c11d82571a2901b6305806d0c110dce3118a70861b14bc49142f788e23db216bcfb902e9095e33683730d95082e1cb89590965066e056848700aa047a0c8cbd123de2fb209fcbf30ff22efa069c00b05ed03062808cb280df151c365406d8b324a0a035cd29243e2392013cb9f0d6e1ad47288b9880470e2c256401983223362005c01904e2002a00cc00b097e1aa4035800b01a603040138023003217d423c8edf0d5604fc1cf88a50ba217140b3884280d712fc00585f30d52002a034cd0502fe397a005c8cd00d2210c00c802300d204e4034800b00da01ac9308cf900de226a068c6b5109d033e0b5820a810b05bc0b58d1a80df0d4418840698b9e173445585cd119a002c036806b00d2008c00c8141033607fc1a8831123ba01ac25f88b509ce01bc23d852f09c21b3c24888d50a6622ba012c6590cc61b92005c00b00da01a4144400b804a002c04280cf0032008c09c8cf91085033e06780c10aea0882042c0250016138c22280d103fe087425488b50b9a15b42f885eb010a2332068c06b00d2008c00c819b1e1a17340a0400b80d601a4011801901a2095c09c800b10c50346068825780d615ac2b383ac81a3))) (q (q (ReplayFast.packedGroup 6 0xd6490491b70ac215de18c82c9175d15864098f990fd6187439a8a7b14fa158454440d98b1a03648d0435986c6047c2bb8ff1137a486c1ac8d81037126f608f857713792a1617989f28aef1dcc2bb4a819cf6345491283548aef0e3c27e86351f5a4a0c2bb47eb8c361faa290c5211446193c61786231569036633a866f0b1a181c93283f101b213e253fc4eb004d29e65e184f1182d29d62788c5a94e72a842788a748e7b1cf43ed4a47823e26f68dd8a468fd7188c52447958fd61e542778bce86d7220c1b580d71f111e5e3cb8bd309de26f23b2c76509d62a32536c4eb1e4529965d0862314c52986912926494b3302c04d8a90948f499431a829701b23a6216bc2d7075914865238a610c362992056c0ad0156007429047498a021d2252bc2ed1b05172e3e985ca949f2e345be85cb16cd291e311861d1749105e1a38416854f06ac19785fd054d1be619782a7051a0f5c37c4a2394b6188c5b5432d99320cb250bc09b1821218e4318a870c362aca4b0c2c30e8d0c264da8308918325844604a078f6a24ca4f9c49121a927ae7d086131f8d279e8eb878092530e542dc443f89e610fa0c8c9290321277e46e80d911052776130826511b909161ec8874813b091404e800283c7078c36649d98d6e1acc5db46cfa0661b320fac1bd03ea07dc367486b94ce27c40d58a9c90c7188c30e8c2c882b218c4354375a18e014c83e80a7082a031c1ba49d58aee274629788108a3f006c4e842e785ce11ba1adc51f06b52746016839f248d243e26a80da8b3b167448742cf859e18224e3c69f0a86486c08688e4938b1604303430f861e0e924e1c5830b85270629791069373230c3ed49b58e7604624d9c62114b5238647086190c422992470ca630c3a2eca460cc710c3a2a7a0b6c35f02d922be45788c088fb0bb4344867b0d761b1c47087710a5e11f489a86f69363446461449af8d621ad4636498d89e229f2092c125181d25de33d8dee92e314bc0ec496f9a22181a4a4c383233d22d645a8ab30c322a9a2d0c6231435152e2a585a08bbf34444a489008a1b14342ef464d84fa19324b1c96319ce05fc6fd496382f205dc68b44bf936212fc4da49618c421864550495d9f5e166c20d48af915e18644ba4959a43e13047a142a98cb20aa22edc41f083a451407f85da90cb3d8420f417390ca05cc0c18e5e929f3134623862f18a9210e6268843175124ee49d8c451895252e17c8d3489371e9436e8eb30fc6126a4a4c5990c0d250e6cc8d9118e524ee6298bf9189d20463588810804b009418c451f8a2613ac1b943c18a3e0f047b683c51ecd0f2e35886b516f50dce4a1861f0c4229e21adc35b06e62ef21e0c3cb07823dea494c929127630fa4a1ca8b0c46301249ec50503e524ee1c08385184124a61c18385181521c660c88708c9b0a0432640258d6237b4012491f8c4225ba012c0251881242e01280e8920f160c4814133831e05ac0994905a2ea1bba481c67b21c124061de8d1101b208ea47fc5eb0232164c6de48db8062236a47ec6b50d6e2eb2479c61d0c3225d45318a8b152a2a7c23089ee91e31ad435b8baa8ef71ac43bd48e38672227c01a48dd852e182246dc3ef09f5235676b81731ca9080e3438202919b1a0c4a748c7a48e034a274c4e913d505961f68164918b1adc5da48c39186187430d861914fd230e4618aa50c46307a461c61f0c422a12460c8af12ed22ee3048f74916b18743108c82915f187431089e6877f0efc7b848ab88b22daa454c383070a29e2452c55707b5226e3428108831713840c584d68bcb1a6c2f285e0912710f423a43f7a16a00c41fb488f86ca3f72446c96309da13dc50f44939e02124c01a48879a2218d2441ce990c0d0f0e7728e2d078638d243bcee119dd15f66ec8e0d1c550f462c98d1e879f0cdc2be43cd879a0f441e783cb1ab10f466a183d11ed921ce4b88a9109da25e2067cd5d1d2a3bec6ea80cf1dad0f367b78f8b079a3572438cbff178a115c5f3486b937226bc22b89b290cb3bec0b58e9490c7218c4ef84551381212642d8354905f2124417486388a611644e3486181c236bc4ae4085921223fc479888d10e622a44814069810a01a242dc0c501aa08820a2c67d028920f65f2883d142d21265fb884890b3355c0b98d0090ab10f42bc4853872211c2428c28f074121361c2910b11e121268208c0090870a3c548483f88a630b241ecb9b18022d840d38bda8ccb19f43d287e3070a16943328eb29067478c2c4482f97e22ff2079c58301e520b6359861101d111de23b882b8ace2452196ce6d07223cb48638055014e031c07c83f90f05082610483cb065920a619c856681d303a418c482586f2018a410c8911cda1bcc09a813708ed207e2f385b290330cdc7104151902a205c3ef815083bf1ebc0ef42938a020a4a407c6170c222922405c62704691fee39692708ff30a3c14e8db88feb0de422d47eb8f2a26e23ebc28d10fd1f462c58d1e8f9f277422b89c48f9b026c22a840c8f9724cc54c47c988b20e92202c55b08091eee1118bd28eb31acc30b87da8853162c214425589ce09522a7c66f0eb110d621a854e8f5b186477547ab84462fba1c6c58f0719195624691e885631adc15843a18d660e820e5c4e70395054633d815081d3195407443c78cf246320b4c3c702d11ea69198e148813) (ReplayFast.packedGroup 6 0x130a356c4eb0d330e0432f457f90aa15fa2b1c4890a02158a339ce850ac1197e33c85fb102a1a9432c91b88bf71ebc39e45b78d6e1acc5d3454f9c962ba204fc4a51e46027a24fc93b09d620ba1cbc141034508ce2c3885080df01bc72c854f09c601bc11983970a9e08cc271806f232a122429c830116c610f61c784ac872f46542ac423384660b4c2a783970eca10f44db87970d66127c1728794887b153c1cb876504660b4c350843d179a1dec61d849f05ca1e2a21ec54f00de138c21e8232893f189c727443d843a127c206928908220a0c2db4233887a153c271839700de17ec32f884b0912156411984ac8cbf17ec21e83970cbe01ba10cc219204d197e6f482d503d6158409c8029046517ee21e806f24e23a1221ec3970a9e1d943508f8519be49bc037854f09c60e5c33c8403136e1e5c3ca86810c4e23b44e08810880708742bf8579087a11d407f814d08060a122a0d2010a81041683786fb020a224a2a7c06f232a153a266c91106ae1752119c58b0e4a08e4119436f922216ea14ec57b096e15fa119c2ef046508e634e90331e720a74324823906de13346c2454f80de39641cb926f15063e142a745bb8912140434f815b2399156624487430d8615622b0cde905aa122427e8559816a16ec09c454f8cf242f4225452182b6067c6858051242d127e0ad85050851103610e850502b606721cbc06f1ca6047c2c6840d071e0e5c415444b90f642aa206c11f23762984037811f0b1a3fc48dd86070b3601444ee82848817290459a803f15b10d8e1b18a2287e71ad435b8b54876304fc2938b24827f04fc3f5436d81d610321b1c61d0c362942157c17b15a90a9e33c823582f62b4a0c9ca3909e22902075c45523662bb2073ce4b162501be937806e81b3026458b8b3115961acc44d406f81ce1a840378cdf00de039c1b6806f01b22a0c0738f93013215c433c87db0ffe064c27580eb15f5064e33c84e315d22be431388ed1c96111486040eb89d6202c58d406f81b22a0c073806f01d6026458b8a09160e2cc43a08af481d708d47c9867906321f6c33f8685157a172c561406f81b22a0c07582c916a203ac07380d9162e28245838af5070201bc5838b2503261ecc79140eb81b22a0c07582359f0a3e6c18c40eb81ce0364075806f8a9e01bc4f940eb950619e47c9809906321f6c35d88090cbe1a1407587ff0ee21ef455f8abd157627d411a82a71571039e93780e7055e0d8c1b543a7970613c45b0436b966213c457a4363855e039c27180d9074e2c1c633867914122924397882503d50abe07380d915060d8c1b5835901ce138c06c8a8306c60dac1578cb31a320e3c1f9436b89c60e9c1b58c6b0cf22c2c55e8afd13f60f7c56943a7891632cc8698d1923361bba1b5cc6b0cf202643ed87a50ffe20d43cf836b15f219cc787436b88aa202c5268a0d03d60de4497436381ce036454185711ca20abc1acd17915fd0abe04c86b30cf21e943cf87f3022a0f643ad81650dfe0de422591cb081629bc04d8a1482cb2bc42788b2c822b2c742788aea81cf036454180e7022a1cc48fc8318822b045407380d915060abc0b2887b07621a920b2c81515060592157c679055e21ec90486a50dfe19643428b3506f2284c34c8a5e81cf039c58380e701b20d6435290150cfe1a145c98a11171e296c5ac86cf0bce1bfc04d828f090e36e21acc0e701b22a0c72888150cf2319c3ed40e781ce0d6435290150d0a49c45b44359902a036454186790fb605ec3598ba281cf394408a80d9150619e41ac86a50cb2197433f86850fb6172c0738b81141e1b945ab435981b2205c40a86791cca1ab45914193950629243978c1c822b49c408a41658cf21f6c16486b3185504562b880d915061dcc8db8c6b06310366350835901b2337c1b1858d023e03648dd8ff1067e179c5238a8506f219e490488150f5e04543f587db0592198c24f8c52822b163408f80d923763fc419f85e7148e2a14904881506f204fc3d7879d0cf21f6c1648663004e127c5498a210f9a303206cc359067e179c08f837906c61634350867901b2059430383d7074e0dac2718193022a29e45398755004e018c2fd4193867e394c0c982dd05c60a0c1a98b7501b5064e2c6833f0bce25bc0c9828503f2020c28a9264822b0d641b1833f0bce0364728836b131a138c659811f072e04e408a852f067e179c1d391b70cf2432c35886c70f9e0cc41418fdb06a90dae2c68e510c0e0f5c08f83790cf2482440a88130f3a0dac29082c9185e31f42ac891b15690dae09f9209102a047c1bc82c9027e1e7433c855923962c2a09fc61b0c3a28ea06cc11f071e0d8c1ac858d067e179c1bc80d91106182438c8561137a0dac850819305a604fc4de8679107a29e453984f10c46280463e8c5917060f7c5d8413f8cf226343ed87a50ffe1e7c09f419383260a1209fc6430c8e277c314863507ae04fc27884551829277e33c86470c6a0f5c4ef84f108962f1a4efcbe908aa306a4c6c61b0c3a2634534436b8b1a047c19f85e712de1584271836b005e277a3e7c363067e179c08f83790cf21f6c3d287ff0f3e0a1416986430c8e18d41eb90cb0c5204fc27b87ce937b1ac435a8a75004d0dae2c6836b0c69158608f838f01b20d8c19f85e7236e15842bb87eb8fd62c1a2b0c33f0bce0d8c08f838f01b2)) (q (ReplayFast.packedGroup 6 0x18364a58e208a9f1ac430f803d047e1cc47e844c3898628344fa831d12be021c50081510445130e261803d0a1308fc8e78098898727d418e895f0d62187c01e823f0a12130c2a785a1140205444fc45a1a0de1bec29784450d8d153e30f916b13f91426358803d047e241a261ca0511fe2822201c3d7051a18321f3c6b111890b16130901884ab0f9c43d416d858a1554751816d07a1075e2c985d0838f1adc4be415189e20952082c8350ffe075c8c8403d81ce396420180e7020a1a540378151007a12bc33c88c3038e3f643e981c70d0a293a082c0e71cb201bc0a8803d01ce0db4082440382a2039c01e806f06db088c115c4f11655071e46181c6820b01bc0a88787020a071e18c86b715b5041633c86b9020a1a920a8c0e7045601bc01e8151095e230c33c81c714822cc457f8a01054e026c41187a106d908ae0a880e700de071c03780e7007a2cb457f8ad90d6e0a4411141c789e2088a0a8c06f01ce071c11584af02a2196434284c308062af2154c34524f9054646181508457039c037822b0445095630f82a88457095432c868304562c0a201c269068a2e120e3c0e7007a1d040e385090a9e1adc32c86a5103a1f642018ad28a9f00f4073850900de19e418c87db0d0a1f4c261898113f62af44a8901a8a1301bc57f82a7098708ac11144258d062d0a201c9f712fa08144588ae0854f1adc56c41c785ca14243a080e700de19e40e382550cb21a0c3be87db1316281447487d3084909563a081518d4a20540a8822307060a9a0e3c0e71cb200f48d640e784aa039c0378b3e81cf039c03782551601039e01e806f04aa039c59584f115dd039e01e806f04aa039c164887b0c460e7440e8a9f0fb229c48e49181040a14bc2998975152a14040e3425584aa130c278840315f1130e201803d1669100e201825501ce00f41ac84c3007a01bc46186790d621f6c3ff91b509e2138c1b591b3114e06bc21c919102960c040ad82d302ca0eec0a6927501b5130e01e867900de230c35888230f422bfc5008a411662026c1b6caff23b20db2201c403007a095425fcb3509e22be2201c03d097e100c57f44bf84aa13c427a803d05ca138c073806f097e026422d83791a3225fc25692750b7512fe47f84bf09e213d44bf85df060112fe03784ad89e206ba201c6b1007a1d0433c87a50fc6100c04c91fb15d9100e01e86b111fe2cb41488aec855f2c1c47f8b02855308ac1c182a884ab12b4585903d04562be211ac287168d039e01e806f01ce08d44618b2b167e0f1c577423581ce1a8401e823519be01bc46182c8846b2cd458d82551615039e01e806f0cf2039c5958b3f1602280c57781850d62114c4278a4281cf00f43508cdf007a08d414387410592039c85542359f361a943a08402820b1bfc40a40e78cf2205411a82ae807b039c25f8105007912fe073803d050e103633984a881cf00f44aa80e6843f087c35744038592054458d83871615039e037826f01ce230c0a98277859210bc4858b1a82a7392c4e740e7807a255407341419602188c52140e7807a01bc143826f138e039c495814116222c043568aee8283130c1b9812507ce112a073c741138e496c07340f38f3212fa073c0e7059210bc58d8b0b01e62d1a073c0e71c96153c1488afa820b087434f8505081a4a24201804d04ee04140a981408a6314c40288ca089530874282840d251200c40408140873b16844f7428785ca17ac143426f89fa0e72068c4eb035d00f601e806f04de12a437d906f11861114297857103d61dcc1bc80d08d8f19e434086c681a319e47cd877b0d8e29345858a0d01a22ca2363c6b10d8e33fc3cec33105a6335a3bdca09160e29245a886b1109d12a6037916d00de00f413785710ea6186425490ca8e630e0c0d7426f807a01bc461826f16221dec580426f8e62021c137803d00de230c58d877b161509be3ce803d00de230c33c86b1035e452457d89fd147a1154137479d807a01bc4618b17160e1dee35681ae8e6300f43a9806f22da18642b887311c9a1d9618e84ef157d1cc616490ca8de303fc23a466985c60b7400b80da807b12bc01e456f904e19a416444af85ca1422254c2c909c60e7201ec2e5007a0d6e2f780778da20d542b98650807b0b940378679095e087466b8331095211bc3288445007a138c2bc852f03fa0d2c168918901020d6c2b7925b03d60de47d680771546209c3c087e10de21ba44208c2286b71a8431c84eb06b6209c58d403d85ca335c19890a1007a142c837852f03fa20c428a8daf149900f61728cd7066201bc3b28b3f00de428435086390e621e4c10b8505069614541688daf231222a401e47318fbe1cc23b2c8310eb714bc12d44af80de432c8b684ad09c60e7417286b100de45b435086510c72111427584f70d4219e4439888d0f32213c4df44ad8e820b22156c4af0d860ab425645ef88de194423385ee8e4b167c39247398b3e26c2246c48b11b500c601887388047123401147558d6e0f7a325c3030c951d0630f862114751cf65858b4709b218da398cb471616136457c46f191de3bac645456f89160b9432886f10ade241425746f19e86050c37842358cf2205411a825515fe0e1c0a846038fde180a397cb03070e2c4a392c38707061eea37fca43041a2c02377c4f123011b967388dd689870dcc2778e0b123e) (ReplayFast.packedGroup 6 0x18345a8429b8592264a074c97309e225b205ace51091603a427186c31966036405a829b0ace044c2ac823584d245520abc4f5148103a6164859f01b2293434f8993166a283431b8ae50d5219ec35b843f056a08d45a840d981d2055c3a080d90a9d03a60ab80e909c6053e10e85792182056c0a59289223a053a162cf9f03bd090e02c824e82af090c2cf81570296153c3a082c388ca4542094c14b02510ac6261883082af1b7c1a1815724ea1cec91e82e51175090e35082b119be03a616482b102c60bd40a580e902530d14474840504361aba074d2851636235c4698a4d063e2834572865f048609043af86b706fe1b5c09480e88563167c05d42a387ca08ea135c69f05aa37a409c82f102ba0c5c134856084bb0cc492f40d98a0a0362104c2ef058902ee05d8e85096a0bbc135901881771224280815b0d3e00f405d902c83fb122483a85d1027219520efc14d03be13720f9c14b02b614041808539029a0eec2e741df8776036a0edc52907a905962c986e1122a19d4361411b80a20e7a08ac1fd059e0d2a068c349068e17142e9866b24ed015e0ed8115063a015c2cf80d103be005c2b882090a9e07cc08d869709c619ec2448293096a0edc1bc8e7b08be116c6f7809902320592104c11b022a076c068805703be15c418e859f03e61a5c32580990fea0a4a0f9c4ad130d077e25f8ae5141a1adc865811b09c6008c33d874d0a9e07cc59481ab0d761cac1da40d183b6015c350859f0546034458d41db822a1a1408d81db03be153c35288150fbe15242d08f930631077e08a86850b3e077c7c986d90631077e08d81df002e192c33582e90c0e0f9416185c501b61b440f882e506a9077e08a868500ae40f412e831883b704540ed80990c263e4c8d341db822a0824342811b03b6117c18c86850cf618843528a3d146e28fc0ef881484bb1884526420980ae2b9435b8b1b0b3e29340d786210cc905461f58d32822b04540a8859f095a2b0a0c9c6970c9505460c9815104120fcc33d83190cba27d455c877d15820c34158420982360b8400b863a82a339440c94115822a05420c9c057159d054602b85712195045610e8057090a2b3a06cc469228215442a540578326015c06c815105921ac433d859f035e04542788a0107be2b620c9c15101b2015c310873282a303640a8859f0cb206ba0a8c621146903660c9815109c6046c06c80570d0219ec16580990c26082410e906f0df61bac297844514d60dac592420983260b2c04c8613063a015c358867b130a257c1ef897c83270544271811b01b2015c33d859f04ba0b2c18e854f0326087483786fb035e14bc22282090d8e0dae3588a0907be2b82104cb2503d608247d6817516410b2e08d80d902a2138c12e80570cf60b8456086b10d761cac4fa8ab903560ed20a8c2cb063a21ec4098f9910361b8c40a811b01b2015c340867b00ea153c30f815103250b2e08d86810d6201d41708318820b06ac76440d980ae0364350859f035e041466f887a820b20543d786b122de0d6206cc057023619ec03a80d90eca04142a78193043a10ac19b856e832725f44af87551309041606c876509c6167c170897b2182096c0d784450a5e45243638b7281b31a04358854f063101d617290b880af064c08d859f07ba0e8c2a781050132036424580751a5e0b242718d1921b60dac02b8e6081b302642a7867b01b2189c1658d5f146d04160c9854f02360fac336811b07d6064c2a786b10cf60b2435d87db0ee21e2c1d3810502ea1de21d3cad9076643321d1c1930b3e1bfc205873109c634cc68c81af074e0f5c1bc84f107462e02398c19305c20b22205c19305c2102a37fc19305c2046c1f5866d08171a845ad82c887bb064c08d854f0592138c1ee42e18c3226ca0c9c59f035e064c33d82e10dfe026436c86810d7a1ac435d83190ee213c420546ff83260b842cf81af0b3e1ddc32cc6810d620c642788ac285c30b8408d419382360b8432c81930c421a0435886a10cf61e9418c87e30b42337a0c9ca3703260cdc35cc971106119b669985a109c6445232cc11b05c21a0435886a10cf628d431087a506321f8c2d08b5a8c3f3a9c5924359947a0d6451f460d966a0a4c25f8637132616ae22c878c8b4f0b642a6454f8c32153a2d0c3eb00720de44e285a484bb11a412e86ea8a9f188452445498cf6117c3ed44c39c9211ea1f1c03f15850b8623485491b2e0ba4328852307c60b821add0bb0a310c6e5048b25162e2cc4273831b1d92070c65a411b8b3e046a1acc38514d90abe20b87470231054637d906f088a14bc323879d2011046e0a8811b157a1a1401e823f06b2054408d835b0b7a2af457f868511fe0abc4618ae709863fd41868b0a89872bfc1e38ae686b302641ac8ca886b72c0c2c18aff157a1a1401e823f0e82169c573411b86b61d040a88abd063a260408d80871615046e55e8685095e2c1c01e823f0b422bec08d8ae686b71d040a88abd007a08fc5818d370fba3e641ad8b070c1a15c4585435b8ece2af44fd831d05ca260466b8ad306621bdc0d281ab24362bf20a8c54f09860d6c01e823f0c6e0e0c30f8151054e3f421adc57106b600f411f8b51219644ec526809b0cb21bec222866d0b55196611f8b1b22560e1c64e8fd286b70b941ad861f007a08fc57286b7211218da2eecd2d0bb9)))) (q (q (q (ReplayFast.packedGroup 6 0x7e7a780091fbe3ccc1de804d016a0bd406a862d24b6216c7ef8f3307f6416c09e85f90b3e08840dd80dd01f6107c1bc839f2046007c01b8297014204a605482b903010286001891301421bd43b0832081d3274c61c8205143d03660c88298809b3fac02640cb82fe05dc679404d8196002405a859f009a0364029834106860b0a029c489048e0b941aa885b1fbe014c16183bd03e2481206cc59f00a61ce44ec80d880a70b9434e8287061a1224027902c809b032c00480b51cb20134094855909c6167c4f589d90cf6089c41187d90e1a03a40ab845b12820de41eb8f130272014c20e415798ee27a464a900b203628ba074c59f009a089c09485f70e1a276433d89eb0fb620d42ac84890d3e0ce41ab84fb01d2192447283d704b23d0429789411db61b241938bb6809b04a402683451ca20592026c129091209a434e815702ca0d0c0ca915524ba0bbc17883a301de01341bb8276832b276433d859f13d61f6c3ff815d060e06547898707166609dc1698b53169e190c67f84590c4e2fea0cac3930c0905962448269001a07f401083930f3603ba0abc2690d3a167c6c586a902ae0d041a180db0c5a0a14154871101fe405a0abc2690d3a49f48ff83570e0504a60948e5902ad04a60ca859f09120ab40b284b3025204e4026834d04ed06561bc82a882cb09a434e927d001a13142f041578b3e0b82074cab7192a325c1638c8e8197002405a80cb02c903560f881ed247e4812065c0cb0686035434f848902be0b1491e88dc8197032c07482e511fe396479985df02ae0d041a7846505ae041c3739037086d055e1aa82e9044103a606588fd032a0d3415f859f116a03a478985f702ae08fc145871110c90afe34e8593122a19d42c98d150c1106560ca80cb11fa167c79988b501d217dc0ab823f057e1a7c24482c51e26057438380350516014c93c862c81d3167c45a837901d1065634e82690b260dfc0fe83550726216c7ef82210376040c20f40cb89161c241f5848d032a043400e80cb047505b611d83f10066166446e416582ca0b3405a88fd02d90b5e06d90f504750b3634f82d682db167c166416582ca05b405a859f0a7a0b360a880d8857f0e2c188416589161a741348593057e123416681d702ca13ec8b883ed0a620a14316834306ae49f21c5d23d13b90dfe2c98377a3c218b2083c07f014a041a1afc26922aa0d7c93e436b818e0f94231852286470b741a68279001a237218fc5f71c810c0612785dd005e04e465042c585de09841188e7b09390a462c983b907d20e2c1bb40f38b3e0e64238841501e6331c15c41db89da11640ed42358d620ae2094c2f1022608d2004c6ab016a234400480c1818212a413486df0d3a056c282814b0589002605a80c10b3e00248a58e5904120204094853d036e188452541b795ee0e1407441298b3e0824040814b05ca39648a5853d24ea311c5e882910586302a040c2e5050e0c34040824e801302d40b182f506461d743c280c10d5604a429e800906020c7c66f867b0c3220243f381b70cca0dfc6018bf505fe160c1d785c0863f02d435583010b3e32345ff88b5063d0c0662a8c4718a22f4461c81df88b20c02004c129016a1aac29e814b02b61a7c0b182f506461d8406082691f3e1b7c0ef84e300120dac57b86190cc90e8e01a83b90bc90dae05a86ab169d002633d8c5518a22f4461c8925124e186422c9051089e23b467f81dd0a6e00221acc6b702010c7e1c2867b0a7a37ba186c5eb126d0c0630c867b05ff1ac431488ec856b126c330866310ce16a20dbc67b0f4a1f8c5a787ad1689053e0a786b1004e1c948e8414f8e5e06dc33d859f13721e9441a87e31c421cf2060c0c10a16053a13bc2690a120a12060c0c1056a3a12060c129018209dc13486df0b750b8623885f7044e3e44167c87118f620fc5ff42cb8c4221aa15ac20906020ee419d42a988b602620abc67b0f4a1f8c69b8b4481b303a40ab80d884ef082424485010e9200c429041578cf61e943f180e91a6e168c58488a315ed0546461914b0a2503a633d8def168903665fa8383184902d6074895502a202d406c888b0c422364164884509de22b20a8c0e901b209aa074c0b501b2222c310859f003600ac12780c9017e00f4110884b059223641a2835505ca3b4206cc0d90b3e02d400d802b049e00f428f821d01d2138c2bc852f02b615c40f58e8506f249f417f833111b2404441a87df11de0262074c59f003600ac127803d0a3e167c00d802b049e0874048809520de142c297815b0ae23a14944826924fa497473f8331050620c46d7889881b3036405a859f003600ac127851f0079036605a80c91222056c74282a90b7502d606c80b50a9e01d43a040d982a203a406c815282a303a405a80d912aa09da074c0b501b209aa05ac0d9016a188407481511cb22932074c15701d1054606c80b50c421a842cf887b102a1ebc2a787410db223fc51c815106b214441f58031092213ea0a8cf33148225a443d881d0fb227b4244901b1e0e21ec40e87d90d7214d40a883310726133205ace59016a03644e580b501b209da05ace5901b202d48da91b0816b02d406c829b05960ad45268a3f13da1a04299820508f50b2e1648b34856b0b2405a867b0b3e283459486b50aee4a143ed8781056a196c11f87d30fc22d1c2d2828706f2) (ReplayFast.packedGroup 6 0x23846308a2708c230f2004cd2b04ea14fc8078007069e41a442d8fdf24060034188874720b613fc00481e50c1200cc49581b500410136495813d07ce138c09484130982032c0268c35144a315c46085c6809b24ac09483e7009a23cc642853318c1013601980370aca081467f8a26806f00cc4048f99006e36ec0268459167501363d58bd5092e2faa01bcc7518e238846374015a296396435580070a7e0f9c80784e31a56034c7ba84ff0e1a24ac09e8015073203a4019814f0043001c27183e71eea03a40ff834f00e61b4c9158020806719f45884021800e138c1f38f7501d20e64238813d05ea0484094802100660d540528279050603dc9148dd912c6000c8e280d50dd21b0406540339fbe05f41fa857c8043286c5d08c05028a303a00ad00f09fe04f429f870d000e1a4c00a834106860d3c1a680370042239419c8d8b0b9e00cc142831700fe20a2019c261060a1672010c129020e104c01980210e2225740c840378d260c1c185828503220da408d4015a01e13fc09e80070a7e3dd41f384e31a561a4c17a804d06720d5c6c583bd0baa1d3c18888e50dda00dc1be826504f609e42e7835501ba03d40818015083e1e4449d404d827a001c17a8121025201341aa8279050648a418889630982032c06a893b0d8203f45148bb508c231d206ace131c3a44e46fb40cb81963812026cfdf20b601340da40d3800e14fc1f3900f09c61a84069815109fe24ac09e839901aa0d3c074814f830a0292074cc3518261db45ef40d582ca06f442d8fdf02d9034e003853f201e3ccc48084ff1256035480784ff027a3ccc29f800706820d3c1a680d301d2041e09484130e2206448948f29020e106a094c9cd13b625944d588af028a275a069c34d0682403c0ae83070616483c14280d3032201fc79440d5a01e13fc09e853f000e24ac2fc8165037a216c7ef835301aa2cac06d81bb01f60a1439d8913151627bc4ba8a6308c22a52087cfdf20b642c2079cd25034503a664d83eb0ce219ac540860a81bf049c6f440d9851a182205ac67b0569017e3c987d303b5013e2a78664809b45340be80f500420fe429140318686057c188400986ae0c42003c0b5000e23441388008802b37dc6f2841919e900260038e5911b2167c003801b0056093c8a5801501be248405f80c90052002433d8139044220ec01882d3009a189c401404d90be24e447b8909087e2202018c009000e02fc06482210052006c09c914b1e9e005472c905906aa0a141858ed1113e104c3e18feb01e5005618180078012001c00a914b016a00c413583e08063001c00a8009016a00c404c914b13222bdc1358b1909da2132018c2e5043200c41a0846f05ad00c647f85df05ca086410f835505ae194413285750ae61f1a00fc1ab164d005600a80b50012001c00f81271bd20f8200fc015016a001c4aa801f0a7a02d458c800902ae2bdc2768990803f001c004826a802b09c4003c04d001202d400f914b07c20b9409e859f000e1a7413485eb050e0c34027824f05de165c189826d06861c5c0184007809a002405a801f22960f8409e80070b3e00c472c914b07c214442cf850f13b219ec5a98015168a0ce40db868707b6253c4e8401f800e013400480b500be007c28889d907c204f45478157108608e470d405f816a002402f801f9e9e403c3498e59003e02a471b8181058e42fa00fcf850b3e3dd4271867b01d21244386835709f623941eb852f1046202400f87b50fda03641c284a1105e1974785881117f903a62cf8f75235219ec41187b501b219944998aea81b319ec2cf8f750fb61ffc04c8b0f162e2c4c3e48ae8803f19ec36e845b1bde310a003c04d001202d4003914b0b3e04f41f0801f00632a3c28880d8803f452c47f85110062007c2488339114a06e4384401fa2962a3c1f0813d0a2223fc01881bf1bea452c1f082cb2296396429e801582522c62003c04d001202d400f800707c2124409e869f01d20fac00a84fb0362043a00ac7090c5604340fb837d0629001e2cf80b5003e3d3c248869f058a06540a8804d0732403c7288009027a06f419883431a2a053c003842f015208d40c0400788e238b420a80071bfa02940b5817f14023774674810d0e220272003ce1708e238b42fc817d06a208840018e1f01ba03ec21182a1211e33a47148015000e05a20dec4910d3e0b14807816510b623741ab923c832b403c64d8357247a3e94087401f9cb2007a055c3c310ed007e0268009016a007c05540e9951e144416784711c7902ae4d783e1027a02ac54785111c0603a40abc59f116a1b741c28af680bf0f8409e859f00bd04a633d8b3310461ed45938f77126502ae42d83e1135e19ec2cf88b510461f143da8b2716322ccc11d847f12660f5c28c84e880bf2a3c288831e803f0134004813d016a167c7a7900f003e496c02f839902a202ac07b816506620d0c0a781bd025102ae2cf80b502a20e6492d8009027a0d548138331068206f40b6814f018e02ac094c09d140204a4052c4711bfa38b42b284151c6205ac2608ddc80bf05941a183411e9e0d341518f331202496c09e859f01b61c7411d9037020e06440ab8581118e029402f823f0a9e240a0c8c7110bb5041e1cf8fad020d05966958355064609e41779162803f002442d8fdf02da0d3c00f41578c122774050c7470509)) (q (ReplayFast.packedGroup 6 0x1a0c47a86b70122247408484e7202a20543df8947126a23d4014801b00560ccc43e88e3020a24b2048c0c906dd02160429195014d02160018093014e14fc72c926f015a486c2b089190052006c09c8e53019a02fc016802b20b23af40488475010a0e6c05540919fca2464014801b0272394c1008091012a3ae422280c1019615e41a980b911162364296885d004a1e5205cc0b912ad032e22282010122024c297873f042620ec70480e1093e02e2060c4451fca00a400d81390402138c2ba883b01720b2446c40b98402253417f895a815b000c014801b02723964053853f000649bc72980ad151e144406480bf0122024c110891901c2165472140ad9ca6224448880c9017e088443740a7800e22fc0014011802211c203ad1b315e901ce0c38ea1030e36746f940658c360402018c6110755002628587210a0e10f2001c00301820022001c00912aa000a012c6b10d020c6427186790fb620d417f89c12089000e004806500060b9410c802501ce00c42f880ad22ad00c60738007167e0f9c00381410d0244ec05c8318804b002403a8003806201940048073014e039c89d823f000e2cfc461868101962c4409e892b00060094277870e819745c41804073a4b60194004826b0062032c8ca81530cf201cc22540cb81ce44ec0038b3f11860b2405cc26f162204f449584ef0e1e000a053d195138d00c60188009243604341af89c68063029c24c8065001202e492d91950062054c24c8679089620543d787db001a1f2a05cc0a700ca001c59d8007167e290c30e82c909de2622053c0a7001202e40528b1681730024053925b00ca19e41359195006224ec4b388ed0fb6111440a844b09c61a8c4ea8796814f0024003826b16210156053801d00aa1472052c4fd00cd019600480a524de0192056c2e72122119c16f406584e225548ca867309523f941f0813d01a614f443180ad138e0192056ca19145628c45198a1d0c5202e2032c86301d2000c0cd80ad044e032c0328df681d32964074847f142e2a72074c86301da026c5e280e9139103b64bc8a7701d313b405b40d3a32a19cc254813d04e20f847f289550a7a271c0188c27044e04846fb80cb00ca282a065c227184e31a46328a9d04662eb2032c1ab173a26b45d4882309da281a018c69f0b1a1c7c1b589dd1e66019430380310e5a0bbc7db82c5047a18b41429065081e05c414e40a5800e00241388b3c80ff026c00190af01ee44ec1454053a15e05f4079404d814a2d3a004c009009a2bb2004ce5900fe49bc0268af900fe4654029804d00122bd451c861d059213d466f8e8512fd02ee352881b0dc60c3a03fc04d000e2bba029c04d00122bda026c04d24de014c03f404d80a6013459840539cb2014a039c815027e1f6a029c05324de01345a8805301a613c400480bb00e601bc12682c9150616342b583ef0c0d01ce2488681232a362c0398339077a1bb4882862d01e902ee06984f110f6205c02686790762013406984f1059221ec40e87d910263e6440a87bf00a6465405d815b0412052c74280cb15321c9c4b38cb511be18bc12a8ec9038628b2065cf3301d102ee06984f1059221ec4098f9901762a6439388df0c5e026205dc04d01a621ec40e87d9102a1efc3d780cb0635014e34f80ed05ca014c2f58269050e0c3416d86be80a7014c00383e701a6002405d80fd1552308c51480d5188103f6278887b0592205440e8373154629941ce87bf0fb2177c08281250922441429786ef160102ee029800701da2cfc17280d309e2002434080bb0922362c19c83bd220a03d629782b0817721ec40e87d910263e64172800701ea052c93a82c280a7001c07682e50d3e034c27880bb0896204c40e8f990fb22cfc02980e70d5203d2029c007167e112c40e87d910263e64172869f0ab2091c07a8d8b06ae014c1de86fd0e0103d607a8a0303c22c7a07ac9d713c632d4724849681db01340038b3a81d323744808671247a1bf43ba40dd8b0e0e8206ac6230391034e0268009169e001c9378b3c81970e44123858d0b7241d41268476814b18745254073a32a3a142ac84e30722239c0878247248a362c376862d02860d5412e8f42809b013405280728153499404c40a5801201fc8ca8b2d14821a0c30e80a919be0292054cb2d0d063a144c384f7014b0c6416486b5166a394458e407f800e2caa039c04d00122cca032cf33006a1cb41ca811e809b3964026919508b20024032861d14962934278807280cb01fc1e38065168d01fe22c8b4516a618a434386411fee201c29785330fb22c9c475899109e615b41028a0a80e7187431e887b1fe6207429987d90ada07fc03987270e6a327c54b407390f6206c371807320c5019627884590d0640547fa83191036207429786e30fb2191c2b682d303fe0d541a0806480e718a419891a50c8901967c2925b24ca07643a3806e8047008c25c87371a41013672c8009000e2cf459f8a43006f18741e340218c3a0b2200ac5691a624112006ce370c3a02a2004cf4f22961aac8078d2b002a0a04349800705ea14fc13a827f00120d54198834506e213fc09e8033001a0d5c92e83170826182417589ab12ea04b44f2400d9256138c094800d009a104c0bf80ed098213146798ce319d633940ee80650862083c7fe400980120052006c92b07ce04a401b88f31182) (ReplayFast.packedGroup 6 0x3782070ce8f02d63bda00cc07f08e20154069808f024e006409d81c1016d0066012807f08e2015438d826721d6349400c40d380062af205bc0031dee38f48248fdb1d1e05bc42c40b388a622aa054c83900fe1d2c76880e9003a015401284f3071a000c0928205015202cc12888570722123c089866b0b1a491427083750a5e155480d87d5102e112c56640b380aa049403f8003027a046c2888e0310b60d4c893877e81531d5c09e811b0a22390202ac0b30006269c4cb807f133a19e40548055016e05ec4ca40b789e2015c4cf8815202a26843ab869b1332015c4cf8847059226a42e685cb134902ce09780548153015409780550006269c05480571346267c2c688571332188c4b540a98006185c4b5405580fe000c054899f107214444d3899b133a265c27280b305ca194c4b589a7108e33447a980b70c460aac4cc8dd508da015205bc10903961a0c1bc917b134102ce4cd899d132e139433e89a519a225ac30e8109059219fc08089a8815320e40018057134d01fe353807f0002264203fc00300ae034c000895f108a01fc2d3800312f625f417686b712d203f44c7861d0cf2264c19b83df130a327c096809880ff00044af800300ae034c01e913b12fa26044b4809b04961adc03f87f9013101fe4b489810cf2163438d81290c0d01ee14680a88003000c353812500020c7403f813d023602cc03d803c8167000c000831d01662b0403f8abf0eca1a9c092811b0e2632b43a9882d013102ce353812500020c74001807f157e1d9455c86b7146a19e40d5889508f21ec404d8abd0e260a543a9407f80021a9c001831d157204946f481d10ee613f421a8447158243b40d588d480031a9c0928003159a2b8c03f8de90ee615c40f58127164e2d4c0d5880d06f6000203fc6a715c6000c5258017024a0f8409e8b19016601fc58440b38d4e000c5668713009a2d3c0598b27016e060c2b880e116a502de23f86b7016d02ce24880b3195a15141eb80990a9a0f3c5a9413987c21d12094c3d7104901ee51a8abd227601ea092c125063a282a092c00313e9046e0958abe81ab03545928125162e05043d88a090236263c27788948237046c04381388237050440b81290272046c07b8b43024a1e2c80a414195c204a408d800315960bb406a8b25024a2c5c0a087c10ed61be20a0c1ab141103de20b89230d2a03da08dcae101aa2c9450481ab00062b2c1768685013204e40928b1708fe1ad433c88c91492203c52b81090ed61dbc59887f70f8a161c7ce811b168606cc583413994922d445708125162e035459281290cf2000c565833705da04b404c814116621e2c09c4141824a2c5c06a8b2516a22b840018acb066e0484504875b084104e62c68681000e1a9206aca4901aa0264570828f1412035404c86b3027204a4037823f160e19e40308a4881ab049458b8139160e05045a88a4902862cc43588a0901aa2bd20a1c54304b604820a0c1290b1a0d9a09cc139193e04a209cc125162e41ac570800315960bb404c8e5116a221ec1648337102a0754402400788fe001a092c12915ea28240928b071492026c01e913b027e04e459884f108a611c46e98ca50bce109418c413982520494464806f0242092c1268008824b0494094c0291675049638a812180061d4a08dc52f0a8e146c592410f8d4a000c342897a820f18443138a9a820b263c07ed2730006264402b926f131103de93283ad099213e207acb97172218945ca40a78b0e18bc30b828f05da029a066c113019903ce33d8619101103b62aa913e81d7097c0f140e9871a1cb428e40e78d120cdc33340e183560ffc80940978d12025a069c00322d903362559230819726244c98079131d00ce33d8032819306b4091822081833e041df8f9081730f4c17e40ab8c5a243a04acc25185a411461840758bce21a2013c0030c7100964fc809515ee2bd403a8af1000606bc33c802701562b9c30d8a390fb61e943ff879f004a2b9c57680eb08120e941eb8635013102ae04a8af700062aec18e897f035e1c5457a809515ee01d457880ab0cf2009c66f9015102e0a5451c40ab94721874012c0250ae22be203ac003012a2bdc0d78abb063a25fc57a8679114e49c42f3823f049a092c51c861d00ea2bb400489f901560e34568893d010e2bac3aa8af88157009c573806115a248dc3184075812a2bdc0018af500ea28e430e8abb0d0a095a03ac55f012a2bdc00181af1472179c2c58679114e009c2718cdf004616cc5738075049227e204acf4f10722bd42f98aef012a02ac30c8af10c52000c55d8027017102b631486891f321f9c0568e2081731a243c087290fd202b617c89c281572be45578636814f0cdc0a34097807e0cdc7d340958cf62bba048c09707de0cec6504085941e026c52a4081845e0842015c57d02ce063a014c00300ad006e30c89e6800f20543df835a8007021400d9195000600a400d82691e9e00ac0038081216e251466a8955170a096c4a383310a5e43a2014c01b232a006c1348f4f00060324015800711ea02044a289350d6e33545c28345128e07cc34081091239006e20686ab0006025472c815b1ca602449378fe5014e08044908ec7003600a4016802b1d7a0334064855d16ba0c6416488cc814f08044a688fb12a6256c44b82290465025672c8003000e1aac4a28935127e))) (q (q (ReplayFast.packedGroup 6 0x263c4c386bd07f6115c1c380cb131617b41cc82f680ef09c44c3407380d226444bf80730d1a15c44c388331fd6260a039d13d131d01a62cf8054808b01144c34051803e01ba024c17b12f901164c0861b12fe13c4087881d0fb21bbc29790cf0535007e00f81ea805f138c0338152803f16c403f401d8b1e16e200dc6230f01000600e8b3d24de000c566801b16a62b8c19b82ed0002058c57b801d167a292c3448b4f003e01c403984f308b22d1415987a7164e3f9464f83350131007e0268b4f00062b3400d8b53003a2cf40008a4b0bce2d1440c8045106a02643b4880d024a327c00f400195ee007459e800314962b3400d8b531612188c571833724de2d3c22a80010bce080c5a2400182c62bdc584801b16a6000c5668689003a2cf4571833724de2d3c22a88d1000201c4039847109e62d14159858b0d362c9c2488677000639c42c5816324e216cc3fd8081022e0144047401d805e2d3c092801d11fe2d140018acd00362d4c57183371496188433d86b107be11f4593402f80362d4c52586b1005e2c24310867b024a2bdc04d8948805f000c566801b16a6292c571802f168a0074310867b0d6204941ef8048805f0cdc31086291bfe388405688350ffa1da4321829f10fd00760018acd00362d4c571833705da292c3108099213a16140a386270c5e2d3c2578b44803715c40178b3300d22d1459e801b0132000c525801d11a22b3457b85f705ca2b8c176807706aa0cc41a4834724461dac3f0915109b2119458440778bee058c1a7885b22a206a43684069805e2cf45258621216e00742f58ae3169e02a457b401b805e2cf45258621216e006c5a288ff169e2b8c57b857101522cca00dc02f003a16f4034801b00ee0d542f785f680ef0b942fb401b966601a40178b3d11a201dc5a78b3315c6000c525802f216e2cf400e8acd024a081400d833105f60be41aa80b30da209e40fd8e5680ef0b943288af706aa0d241a3846504762c241eb887480d3058c4688069169e0b94328810301a201dc36881f1044101a600e85bd005e18f42fb402f803a17c45a7804d0bce2d14034926502c6007401785e700061c6403e81230ae2348c42d80a080fb00bc34b83fc80d3000c5258acd01322b8c022c28f008900be00e85f10bce292c0268b450ae200ba022c2ed0d16161c31280450fe2051a017cae315ee2d3c0018acd166613cc22c802f013201f405480d900d102a621f812480d30bb40018125040a1e3465887d30e321da465782f9065500be02290990f9100763a5802f02c600745a280f70132000c5668ae305da292c90986950d9e37ac65f812c805f058c00c831d167a00745a2802f161202a403481ff00e2006418e8b4f00fe000c2448af709e6116405b904903da12cc0b08379023a0f4404c85e90ad902de24480b91f1602dc7e28fdb01dd02e634d905b0e7e0eec27040b79d2205bc6ac406980320c740178b0901522d3c038848915ee116405b806902e61c4405c818d10c902e603484b32252046c77c40b780320c745a78071003a2d1400180a9005e2c2459e8af708b213cc244869b11a201fc05b84c523d602e425980ef0caa0de401a811d07a20aa205cc18d21da030c8a2819704cd02de03f80031f161ee48a290ec8153006418e8b3d169e01c4226807f00320c744dd8b19169e01c405481ff0ada1f4c43c8af68153006418e8071024a0f8409e8e068093133c593402f80320c740178071169e115c1fd8b3d00fe012400c831d169e01c422b816b02ee060c1fd807f15ee11c41c18f8b1d2238fc0668f6c809311c477c402f80e2006418e8b4f03fe00bc45887d300320c745a7807f07f611c4038845700320c7459e8619216e33343ed402f80320c748f28070803b006418e8b4f00e62d4c0548019063a2b8c85b8b3d00e2292c00e802f01660cc400dc2ed0d6e1864345831d119e232c092820502f610fc23580f31bde1aec00d87ff0ece0d74395804904820cac37b82a5053e04440e9843902560e22059cae30d6e1864001835505a60b7433482c719fe026422b82a3161100be1a48d12803b048c2de800300fe00741a383511a461dfa00ec01d00061a5c06483fd01d603ec3bf401d8032000c05c81610d2e00bc00e83fd23ed02a600c831d169e01fc02680a90c4a026419f926504961d1c7078fa5109102a600c8071063a2b8c35b8125040a02a4226864081531a2c3ff88010fb61fa432b8cb70b860d3c17c8cc480e701c400c831d169e01cc57b8459009a080a039c019063a0cdc5714071803201fc41c8987063a2cca00cc07f0032016e0018ac2803320e400c805500062b3202ac00300ae45b2015cb6d08ae2e5a00cc83924de015405480d300fe000c238802509e602cc00c802b00e201cc71e80b700b643b40bf80c320b2355a039c17902ee355c0cc8ef680e301fc288813b090e01c4001921f024a01cc0f6822080e3000c90f807f018a030c1718161024a04740398d230fa21dfa015c07f00061c6c01580710e220f34262826680e301c47b58dd108023e0a038c07f000613141338f1500e240a2015d0eb0782144425d84c712b20fda00cc02500fe11c402a80d300321c44028871b01c200ac8758f150781038638d871100fe11c402a8fdb2052031c6a8813280a3014482c80fb01c204ec08d8e5d02ce380208dc16b02ee) (ReplayFast.packedGroup 6 0x2b6c27882ed0356081a05bc6e507f102ce17285ef19ad02c636682e90b89013e352881501620c6402785b681631a8404f405b80b602c435b8adc8163000c3be8a4522b22d0a02dc05b004500761c7801c815b24a403740a98a9e290c30e80d4814f13c4587408f8bba00f202ec23100ba090c258408d822e055200cc0190dad022e08c8b448113150c12d407780021aac006406b9612282c04d8a4a80bf47f457c405b89e2009200cc0190006016c350867901160234031889d11421adc17688890c3a0ca202dc0030032015c93788bc809f19e43ed8a7f00b500ce000800c8033006413888ce8033008c46786ab10da022c044808d001a08140e787230ece228419782ed0006227200ac3410bc5000600c831d000249cc00c831d000201dc00c8015063a00040198ae1011e28247f580ed162e1184592403380320c74000801516a21ac459d8cbd09c63fac012804f162d005600c831d000232f42718f4f011e000c0b1805f166e00cc59f8691004a0054297853300d62c7a019c01900be0c74000868d15b61adc0128cbd09c6023c7f5803302021874521405f811e006418e8001197a138c33d8619014e1a34012805f1fd60d6456a40a7804a023c00c831d00023d3c22c805f1fd618645898b1b0c5202b48e0408f80320c7400082710045017e43c838500bd00660b180190006029c563808f1575029e0b18f4f0bce0154000408f811e008c138800302c60064000867900aa13dc2f88a3500c6187480a881502f62ae2047c00313ea058c00c84f3014e000402a86830be21a94031881d0fb2023a053c4f3000627d40b180190bea17cc5658ac50c32116433d90c51571028e1b28d928143137c44784da813f10cc031408f89e616aa03fca35146e0cdc526407d8c3a040202ec05d205901e60ad808116de19da00ac459002901de348847280e7000c86540718be21c2a031c0d5169d016e33e85fa8093188c497403b8c2a101a014c4891bd213f412982d51fce136a011c029166201245968aed00462ccc01d85f31656160c02d800d00c6138c7f58b0f070a3d243f287b501621292031c023197a2cca02dc0230d562cca01dc02310722cca014c023166617d40148023166600ec2c68d9b067e01246958f3105ca1934144403b80922cb45768b2b0b0629043108023166600a401d8b350d6218fc1c28b0f0a1a01c2024c0231e9e2cca014c02316663d3c5968023166600a40248b31013218945958a4115da2b6414782c1070a3fac587404980462ccc2f9823700e100a6520809900462ccc0018ac30bea44cc3b1868f166a2cb40538ad880470124520805b0d4200a45958077165a1a0c52088b900c649bc64f8b31163a187435a831909c6008c66f406380522cac037823f15fe280433c8a4124ca0a341538060809301dc596804916622cd43148a410c3a1ac43418679116622dc404872905920bfc727881100061f9c15b81e901e2109c561870505f21e3c2e185c906c20f141d7404980e60124031858d223501de039807900ee018a03cc0770092179c38d407781ee290402dc6791402026456c828f0c2e1acc35d877100b606ac58e800304c60cac198863280b7295c02d407380522caa031ca4100c62b62024ca41166a1a8403980990c2e01241c88cdf0591018e04c8617166a1ac433c86bb0ee2000c1f1404980de08fc57f8a4100e6026430b8379166a1a0435886a10cf22804031806106320f642fe85ff163a012466f407386f2290459a86b10cf21634500807715fe01bc11f807280ef0de45208b350d420e4466f8077193e48bc3da881d202a23fc596407780422cc2039c0610806018a028c4890522075a024c80910221fb429784490c010116379806e8063028c6c9400d806201144c4800d005e11444c8402f806201144c4897d0d6e04144b4861d0cf200bc85e810e801b0124006857108b9012600680491e9a01242c58983106e26440878815102e1ebc028809f00d30de440f4051806204142678f930165012641b8049155e0032024c98b020a264480a881512d21874024403180622624022c073001900c6018898f0be200c43a5898e8063003401889910ec600c42f989908063260430d804500a200c42f3898b0d06071c0478318806301fc022400d80623fac0064031801a26440348989006202940284031932225fc07e898f1326261c278887b102e19e435880b2801b00c44c48069132200344c0899301fa25fc03e8031131201a44c885030062262403489911326260c0068981070e03f44c7845500f23eec4c54031806201dc047c5f302a6264203bc03100fe1172018c031011e00344c080fd131e25fc22a861b106e0bfc4c94031932225fc4c1800d130203f44c7861b0d310036006803104e21172018c00d130600c44c4897f00ee03f44c78993209e162431380a0806325fc018800d130603f44c78969193e18744c2916706f217cc38d403181fa263c04c800d106e00c44c38459132603f44c786270c221ac447640318be61a9a006c983132603f44c786b1132201a43408989005e1a9440a800d00620262006c991015201a44c4802f1326260c6568985001a0952059c29512d10036034898901fa00bc006829a815301a44c480fd131e00bc4bf89930d02261c22c8ff5020e02862978533013207644c2408fa006262a03ec59f1306)) (q (ReplayFast.packedGroup 6 0x94238801f09e2008a00fc0111f0a2a0c8d38319059246dc8fc807316da179c28084551f15004e0038a830022009400f804f1f0a0c6416486850025007e00d806f049a023410e801f000e006c037802500220234010858b0b5a16bc2c7821d010609f466b833121421bc46a983bd2182030429784e3106200ac07a4021803601bc046821d0496093401085b3073610440168505033a096c269807880430874037824d0502007e28280c2800f006c729858d000e0084037801f011a087491b806506e2499200fc24b00aa002400f4021800e006c05280110042017c01fcacf00571a84342806315ca293435b91588043006c00880070b1a0004012802109c613ac013899b2182096c10b8043022a335a013c6a1004a13ac0008679005e018c51e89fd0856022430e8755006d008606a8001005e0044010825b0a5e01fc41840078036009406a80070d0a008c27886a5102e009c0088ff50a5e00fc299802a807f293433c861d03b2149c01b4027800e1a14012802309e21a9440d86e301aa116400d858d00de11c409f86410c6a009c008886900ea09d402d8d110c5201140848b1a804f006c0038685004a008c27880d508b201bc09f8635049611c4000802f0d4a205c33c83190a4e333401b85b10121001e06a801b0cf2009400384e309e2013c0338b6508e2004404284550c36066c5c38dd305fe179c5bf4007804a009c008800706c60b24009cb770d5a2db2003c0270036004406a858d000e2ddc52f861d0cbe0de4009881f079646dc8ac40078b1a21ec164861d14a62954003802b993e00da013c0d50036000401280270f4e1c544c389a112d6004422c861d1b9601ca013c01b08e20d8c164801114be2e1c5b680730056066c509809b0a02374200dc01b0152015c5628685004a009c3528813102a004459f86b10cf20eac7538b11006e193c56d402780222cfc33c84f709e200bc0118089140602a401b875515b5006e02b80250036138c27b84f109d600bc0118b11039a023c0f5401b80ae290c1728011167e1ac45628679004e00fc47f8b37202a205c00d90b9160100fe0088b3f013221ec40a8769007e2b6a013ca4300222cfc33c8023004e026443d87591029009e1728011167e1ac433c88ff166e405440a8813103a3e643ec820d1602009c01b8cb51c92492a013c0270d71029e313809881170e0c012407b8c52022a030c455004900de0018036807b394c38f858d0912082c21b403780ee2c9c0538a3f0c3a00dc0088b290d021ac403b82bd0fb6205401286a509d62c3201bc0111652029c01e8025004600dc51f403d804a27fc05380ad00222ca43588077057a28fc052803d15fa08fc22a8061085a01ea056c057163d029e03b8b25164e015c9378b1e811b0004017408187920092038c3850049009e19b8ada804b000400686ab004e01c42f8802480e31d2c0124055849a02b2027c4eb014d011665c8ccf0b7e3322008c003017a005c2d3801100aa02f472886970102013c06380b70f06005c03891a903de1b2c04683a9008902362c592710bce17642eb854104e612f4268819f0065013e00b81c4808b013c3418b710e4e46e2008c017038a005c34b80811ca2015405e81f50d4203e408180ff011a01142a080c9049a092c00885e7092603a408e8155017100460648e510d2e015404080c7016e03fc17180bd018a005c0388f31049a0a242d880108193015434b80bd01020234022854101fe040c07c82e30d9e39440fa92710d960a140f19021099612dc7d589e113962182046c0ff05c6015434b85910b16078c142869700aa162c2c881e301fe0b8c2d6828880e301c423681c4808b011419680670496480425392068103000c00080550b1a1a5c0408e530d9a1b2c3039265068e0d24220873b01560032040c055010208b4932408180aa02f40408f331ca612543964081817a015407b8e530b1a1a5c350867705e6020490088870f6e169c0e290950a22086c041808c817b15c40018055019202f4037824b002e032c037858f0b5e158c01940cb8d2e0154037824b049a032405e80170a0e19dc179920124de39448d48025197619e454187db0fa601bc04083190d0a032c01186ef020214bc09085012501032e5b5810116c9032602a806f12c2499205ece510d2e19e48d480bd1506000c01287db0fa61b2c29780c9161e13c437781011811032627586ad06321a1455e40c38f120e5a05ed26f00a902e64e58511019d02ce125825f0509019613f835480bb0a0c1aa405580ba021c02a405d8006015c032878704460174169836d01661a9440d82e50dc62cec22c80a90c8d02ce02b8b2a80bb000c02b82230456000c02b8b2b00ba019400180570f0e02cc02b8e5111e20c6432980a88167000c03280570f0e1a9440e87d91ca2088c222856d03fe02e41aa40658ae23944001805711e21a5402e8223061212bc7ba80bc80bb015405985eb0006015c0598695044639444788087017a3354032805c817b08ac33c83190d0a2cec0808b7c80cb105c7ba892305460abc4da855b0155017601e800300ae021c72880b311e21a54111867911861f6c40a80bd00ca138c244805c80cb19e446187db102a1a943428b3b16fa01945b340bd8d42250c86886a481671a842fb80550166000c728822300ae1e1c05e80b986622b1458f8a030046) (q (ReplayFast.packedGroup 6 0x2400dc0051fd6023a004c3791fd60024002801b003a007c05d401b9fd60de4002800708b602640718d2d0006006c35a8977016e0bcc1e8401b800a24348b9801a803f0014051890c803b001c05b85f712ee0044048401b8a02122402887a9006d00267f5806f006600247f58005000e022c7b683650a023e2c7bd80811ab2012c6e98feb00d50026004801b000b0014004c501006500163a1803309123fac00280590e2a04d4149838f24de092c396859b1faa44ec0278093017e394c042807900ea11d401b8099013601841ec8dc6800b001400480330a0210a49284005800a2084019400580020034149838f0a02002424480050cde49c492040059fd60024000800d0a020084053847105260e3c2148135026e12248d080050342085410d81e7003e007447c80db006a03948a191bd244e02ca00ec443088218d4044801c803f04d42808feb09123d4419e8887003e0aec0448f871daa145c7c740059fd60024000800d0a0210a48d08021014e11c4149838f06f204d409b8fdb009600b47ea80a5016200ec26f8d87000a221c11e828d005100ee7f584890a5e01f422184410d6a089431a88230fb602643d0883500760252016c501085246840108293071e122405088f9006a1404214814d24e22d8c2da805d04f607e428a823c8043087486081490de2068200ecf7d1ab602047c640098226000c244801d00120e44410811f243e43b4098902b01ae183c20e4009803a000c0209049091249c4019850102b20cec086926f0012008437d906f0afe02bc2699021015500267f586b500120242010cfeb00660a4c429850100a6029c05883790006010419d815903124124244803d09a64084010834d0c5a1b34016403d9fd60a4c429850100a6029c05883790006122401e802d0d2e10ec26b402d814a42841aa82d3005900f6149800309120ef4316818b00420d5434b803c805b208c67f87a100da015c0248068805302dc0148098805706ac016400b805e002c04185a68053022406e401b89121b6a009c27101be0234043804300ca037c017801b1fca000c02f83370d124754009401b8c421874003926f00c5005605486068027030c01680390106031404b801b00c6004c498846304b6003404e804310123e640608e2100be02dc00a869d0052016c046813d0056389c2ba8dfa813b118c041854c8027025c36a806b00de031422280c3005a00e435d88410e56074c09380131bd202e2009d06f0025006e222802f005a49bc234800700de01ac36a808b00921e8c39581d3039e049c0d2801b011a0e6410e809c8037069400d81ab00c9025e2bd821d0065009e0138096818b07fc2bd80c724de001c062806b00de030c01c844501162102063c0c500de030c017802d00c60184427837903d6004e037801300b503162b881ff018600b401c80831262453c2bd844508c61e9440486e31f32030402f8015234a018c01c86468183010c01c86890d8a03043aa806481871ac42b880428183010c03180270c5202dc0548174806f14ac01b40a987d600da03ec553006d01462ab8036809b150c01b403d85a20d2a012c459004900e601c8063005e18849378006807318f4026400b8152008c01c800b1fc900e603180650d6e008c01280390d2e337c03e40398152018c01180250016010c01e803700720e4400381df099e02da01ec0230152002c0218063004a116402680650d6e020c299803d000e42dc0ef80e7089e02dc02f84e300a21224361403d804602a4005804300c63ccc0168065018200f402f400b804a3ccc026806300ca00b400587150065002e22c86b7010642dc67f843f05a6003448687510526071434b84890a76002c81084d481831adc0d380370072193c1c880f3000d02a6026806300ca1adc04c80a90c4a009c05b86951cb21b3402f833105da488c3b38809216e1e9c7f240a981520264026806300ca1adc011802508b223b432086570c061ffa04bc09900ca010c04b800300bd02c60358ca28023000c03b80b100220262058c5710046005c25780b724de001c16c86970d9600942aa80370162091403740bd8aaa00da05dc4890a02422a003c007167901ee003807a80d7001c03540b9800e04e205bc007168902560038094815b001c59940a9800e4272026c0070099029e00382ce814b001c431409f800e22d2048c0070a79023e0038512811b001c1f04089800e089a042c007122d020e00388d080ff001c4654079800e221203ac00712ad01ce003832480df001c584406d800e30b2034c0071461019e00389f080cb001c571405f800e2b3202dc0071631015e0038ab280ab001c55b404f800e225a022c00714cd010e0038b52807f001c52e402f800e292a016c007141500ae2768024804f001c5a980a700c500860858288800f000c003401f8a4a00da00dcf43006d004e1c0802480231a5c728819300d900267518036800f006c937801b0d42001c0088013003e002404f83190d0a0c64164865d236e2ddc759858b00d1002600380990022002400d87a7236e0e44010801f0d42018c05d805a8043001c00f80210002141401740218022026400086a1005e018c8608445020e00fa00fc01b0012004401284e309e213ac0338b0f00be009c55f401380223e12004c013003601bc125824d0002005c00f8009005d007e003801b0026) (ReplayFast.packedGroup 4 0x77000a000431e800300160022001c065005e000431e802700861ac47f280390006017c3448337101249ec3b387d700f500060318001001a49bc0038fe5002200e4048805b00e2003c2718cdf002608742bc84a30099003e031800124de001c0388011012200e4007802f016a3acc02382410902120c03f80190ebe01ca007c0390db90026867800500b60194004852f017a00ac007400980220292002c009000a11147f580150046009403140158df600ca004c005088a005400d4005803a3fac0048005000e000c0198293121a0de4207801708b6026429d8606803b002400e847100373fac002801b000e007c045806e803f004400380910051007600181d1009a1ad400281eb06f237a400d8feb000e25dc05b869b00610026004801d002b00147f58033121a0a4c1bc800708b6026475c853b003e000c00a802d0c42011401f806700aa069c010402d9fd6024400280070053116c04c897711fe02da00ec009000a3fac019890d05260de4003845b01323ae429d801f0006027c00e80218df602b200ec00708b6026433d8091002a1f6c41a805f003a492c021401f921a0014149837909123fac00380110d2e027c22d80991d7212d429d8e7b0232005405b86b512ed007602f8065066e010a004c0330526)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32173 : (runProg 6 (evenMask 217) (s32173,get4 s32173 0) p32173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h84 h94 h96 h100 h107 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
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
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z762,(R (R (R Z4945 u26 26) u78 78) u90 90),Z762,Z762⟩,⟨Z1931,(R Z5706 u100 100),Z1931,Z1931⟩,⟨Z2740,Z7077,Z2740,Z2740⟩⟩,⟨⟨(R u84 Z181 84),(R Z4108 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1012 84),(R Z5263 u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u57 Z2091 57),Z5858,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z7266,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4476 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5367 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2272 107),Z6759,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3386,Z7508,Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R Z4788 u26 26) u90 90),Z564,Z564⟩,⟨Z1723,Z5490,Z1723,Z1723⟩,⟨Z2507,Z6901,Z2507,Z2507⟩,⟨Z3627,(R (R Z7832 u52 52) u119 119),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u78 78),(R Z5020 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z7122,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R (R Z4259 u26 26) u90 90) u93 93),Z270,Z270⟩,⟨Z1079,(R Z5295 u86 86),Z1079,Z1079⟩,⟨(R Z2159 u46 46),Z6079,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,Z7302,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4572,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),(R (R Z5392 u26 26) u90 90),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u32 32)⟩,⟨Z2334,Z6799,Z2334,Z2334⟩,⟨Z3447,Z7618,Z3447,Z3447⟩⟩,⟨⟨(R Z597 u92 92),Z4808,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1763,(R Z5536 u93 93),Z1763,Z1763⟩,⟨Z2566,Z6934,Z2566,Z2566⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3984 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z871,(R (R (R Z5201 u26 26) u86 86) u90 90),Z871,Z871⟩,⟨(R u71 Z2018 71),Z5778,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7168 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4294 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2222 107),Z6577,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3231,Z7364,Z3231,Z3231⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4680,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R (R Z5408 u26 26) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2427 u43 43),Z6859,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,(R (R Z7687 u52 52) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),Z4852,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,(R Z5659 u100 100),Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z7003,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5224 u86 86) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2055,Z5825,Z2055,Z2055⟩,⟨(R u57 Z2942 57),Z7203,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4332,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1217 96),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2241 107),Z6733,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,Z7428,Z3328,Z3328⟩⟩,⟨⟨Z540,(R (R Z4739 u78 78) u100 100),Z540,Z540⟩,⟨(R u1 Z1675 1),(R Z5451 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z6884,Z2459,Z2459⟩,⟨Z3583,(R Z7786 u119 119),Z3583,Z3583⟩⟩,⟨⟨(R u7 Z719 7),Z4887,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R Z5688 u100 100),Z1897,Z1897⟩,⟨(R Z2665 u119 119),Z7048,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z776,(R (R (R Z4949 u26 26) u78 78) u90 90),Z776,Z776⟩,⟨(R Z1948 u46 46),Z5714,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7081 u119 119),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4191 u26 26) u86 86) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5267 u86 86),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5864,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),Z7278,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4500 u100 100),Z387,Z387⟩,⟨Z1381,(R (R Z5371 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2280,Z6767,Z2280,Z2280⟩,⟨Z3413,(R Z7520 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z574,(R (R Z4793 u26 26) u90 90),Z574,Z574⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u57 Z2521 57),Z6906,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,Z7837,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5046 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z5748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,Z7145,Z2830,Z2830⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4272 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1088,(R Z5302 u86 86),Z1088,Z1088⟩,⟨Z2171,Z6245,Z2171,Z2171⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7316,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z447,Z4588,Z447,Z447⟩,⟨Z1464,(R (R Z5396 u26 26) u90 90),Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u125 125),Z6812,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3456,(R Z7622 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z605,Z4812,Z605,Z605⟩,⟨Z1768,(R Z5549 u93 93),Z1768,Z1768⟩,⟨Z2585,Z6942,Z2585,Z2585⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5205 u26 26) u86 86) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2032,Z5782,Z2032,Z2032⟩,⟨Z2923,Z7175,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4304 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5323 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),Z6635,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),Z7377,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z514,Z4696,Z514,Z514⟩,⟨(R u96 Z1589 96),(R (R Z5412 u26 26) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2431,Z6864,Z2431,Z2431⟩,⟨Z3519,Z7718,Z3519,Z3519⟩⟩,⟨⟨Z663,Z4857,Z663,Z663⟩,⟨Z1827,(R Z5665 u100 100),Z1827,Z1827⟩,⟨(R Z2638 u52 52),Z7023,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4056 u78 78) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5247 u86 86) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2070,Z5833,Z2070,Z2070⟩,⟨(R u57 Z2948 57),Z7222,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4348,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1228 96),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2255,Z6740,Z2255,Z2255⟩,⟨Z3352,(R Z7466 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R (R Z4768 u26 26) u86 86) u90 90),Z551,Z551⟩,⟨(R u65 Z1694 65),Z5459,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6888,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z4899,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,(R Z5692 u100 100),Z1903,Z1903⟩,⟨Z2697,Z7055,Z2697,Z2697⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R Z4963 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u62 Z2774 62),Z7101,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4232 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5275 u86 86),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5869,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7285 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4532,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1388 u92 92),(R (R Z5376 u26 26) u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2294 u100 100),Z6773,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3425,Z7552,Z3425,Z3425⟩⟩,⟨⟨Z581,(R (R Z4797 u26 26) u90 90),Z581,Z581⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z6915 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3652,(R (R Z7848 u52 52) u119 119),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5054 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,Z7149,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4284 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5308 u86 86),Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z6301,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7336,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z462,Z4636,Z462,Z462⟩,⟨Z1553,(R (R Z5400 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,⟨Z3471,Z7654,Z3471,Z3471⟩⟩,⟨⟨Z620,(R Z4839 u100 100),Z620,Z620⟩,⟨Z1788,(R Z5569 u93 93),Z1788,Z1788⟩,⟨Z2602,(R Z6957 u52 52),Z2602,Z2602⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R Z5211 u86 86),Z917,Z917⟩,⟨Z2038,Z5786,Z2038,Z2038⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z7182,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4308 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),(R Z6695 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7386 u52 52),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4712,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1640 96),(R (R Z5416 u26 26) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2435,Z6870,Z2435,Z2435⟩,⟨Z3531,(R Z7722 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4865,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1836,(R Z5670 u100 100),Z1836,Z1836⟩,⟨Z2649,Z7027,Z2649,Z2649⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4064 u78 78),Z141,Z141⟩,⟨(R u84 Z997 84),(R (R Z5252 u86 86) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2077 u100 100),Z5840,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2961 121),Z7234,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4368,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6744,Z2259,Z2259⟩,⟨Z3359,Z7476,Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z4774 u86 86),Z555,Z555⟩,⟨(R u65 Z1701 65),Z5468,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z6893,Z2487,Z2487⟩,⟨Z3596,(R (R Z7817 u52 52) u119 119),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4935 u78 78) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,(R Z5698 u100 100),Z1919,Z1919⟩,⟨(R u84 Z2705 84),Z7062,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z794 96),(R (R Z5000 u78 78) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1973 u118 118),Z5736,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2783 62),Z7112,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z247,(R Z4252 u86 86),Z247,Z247⟩,⟨(R Z1072 u86 86),(R Z5288 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2136,Z6005,Z2136,Z2136⟩,⟨(R u121 Z3057 121),Z7295,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4552,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u92 92),(R (R Z5380 u26 26) u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2316 u46 46),Z6787,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3441,Z7599,Z3441,Z3441⟩⟩,⟨⟨Z590,Z4802,Z590,Z590⟩,⟨(R Z1759 u100 100),(R (R Z5524 u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),Z6924,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z7159,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4288 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2217 107),Z6431,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3181 62),Z7347,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4660,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1574 u32 32),(R (R Z5404 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2415,Z6852,Z2415,Z2415⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4846 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u107 Z1805 107),(R Z5586 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6980 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R Z5218 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2047,Z5820,Z2047,Z2047⟩,⟨(R u57 Z2938 57),Z7190,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4312 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2237 107),Z6723,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3321,(R Z7394 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z526 107),Z4728,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u1 Z1663 1),(R Z5428 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),(R Z6876 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3550,Z7782,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),Z4878,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,(R Z5683 u100 100),Z1879,Z1879⟩,⟨(R Z2661 u119 119),Z7038,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4092 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1003 84),(R Z5258 u86 86),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2081 u100 100),Z5849,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7246 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4412 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1346 28),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2264 u43 43),Z6749,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3378,(R Z7481 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u28 Z560 28),(R Z4782 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨(R (R Z2503 u110 110) u128 128),Z6897,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3610,Z7823,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,(R Z5702 u100 100),Z1923,Z1923⟩,⟨Z2719,Z7070,Z2719,Z2719⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,(R (R (R Z4946 u26 26) u78 78) u90 90),Z769,Z769⟩,⟨Z1934,(R Z5707 u100 100),Z1934,Z1934⟩,⟨Z2741,Z7078,Z2741,Z2741⟩⟩,⟨⟨(R u84 Z184 84),(R Z4112 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1015 84),(R Z5264 u86 86),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2093 57),Z5860,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z7267,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4484 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1367,(R (R Z5368 u26 26) u90 90),Z1367,Z1367⟩,⟨(R u107 Z2274 107),Z6760,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R Z7510 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4789 u26 26) u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1724,Z5491,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7833,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5031 u78 78),Z811,Z811⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),Z7124,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,(R (R (R Z4260 u26 26) u90 90) u93 93),Z271,Z271⟩,⟨Z1080,(R Z5299 u86 86),Z1080,Z1080⟩,⟨(R Z2161 u46 46),Z6081,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3081 28),Z7303,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z431 65),Z4576,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5393 u26 26) u90 90),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2336,Z6800,Z2336,Z2336⟩,⟨Z3451,Z7619,Z3451,Z3451⟩⟩,⟨⟨(R Z598 u92 92),Z4809,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1764 u100 100),(R Z5538 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2570,Z6938,Z2570,Z2570⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3986 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R (R Z5202 u26 26) u86 86) u90 90),Z883,Z883⟩,⟨(R u71 Z2021 71),Z5779,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7169 u119 119),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4298 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2223 107),Z6579,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3232 u64 64),Z7365,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4684,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1585 96),(R (R Z5409 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2428 107),(R Z6861 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,Z7699,Z3505,Z3505⟩⟩,⟨⟨Z653,Z4853,Z653,Z653⟩,⟨Z1822,(R Z5660 u100 100),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z7010,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5229 u86 86) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2058,Z5827,Z2058,Z2058⟩,⟨(R u57 Z2943 57),Z7204,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4340,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨Z3335,Z7438,Z3335,Z3335⟩⟩,⟨⟨Z546,(R Z4741 u78 78),Z546,Z546⟩,⟨Z1680,(R Z5452 u100 100),Z1680,Z1680⟩,⟨Z2461,Z6885,Z2461,Z2461⟩,⟨Z3585,Z7798,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z720 7),Z4889,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,(R Z5689 u100 100),Z1899,Z1899⟩,⟨Z2693,Z7049,Z2693,Z2693⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u32 32),(R (R (R Z4950 u26 26) u78 78) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1949 u46 46),Z5715,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7083,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5271 u86 86),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u121 Z2115 121),Z5865,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z7279,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4510 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5372 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2281,Z6768,Z2281,Z2281⟩,⟨Z3415,Z7533,Z3415,Z3415⟩⟩,⟨⟨Z576,(R (R Z4794 u26 26) u90 90),Z576,Z576⟩,⟨Z1743,Z5495,Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7844 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z5049 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z7146,Z2831,Z2831⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4274 u26 26) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1092,(R Z5303 u86 86),Z1092,Z1092⟩,⟨Z2177,Z6269,Z2177,Z2177⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7326,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z453,Z4624,Z453,Z453⟩,⟨(R Z1469 u30 30),(R (R Z5397 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6813,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩,⟨⟨Z609,(R Z4820 u93 93),Z609,Z609⟩,⟨Z1771,(R Z5560 u93 93),Z1771,Z1771⟩,⟨(R Z2586 u52 52),(R Z6944 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2033,Z5783,Z2033,Z2033⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),Z7176,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4305 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5324 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),Z6673,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7383,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),Z4700,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1605 u93 93),(R (R Z5413 u26 26) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2432 107),Z6865,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,Z7719,Z3521,Z3521⟩⟩,⟨⟨(R Z674 u46 46),Z4861,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1829,(R Z5666 u100 100),Z1829,Z1829⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5248 u86 86) u100 100),Z958,Z958⟩,⟨Z2071,Z5834,Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R Z7225 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4356,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1235,Z1235⟩,⟨Z2256,Z6741,Z2256,Z2256⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z552 28),(R Z4769 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1695 65),Z5461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6889,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3593,Z7808,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z4903,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,(R Z5693 u100 100),Z1905,Z1905⟩,⟨(R u84 Z2699 84),Z7056,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),(R Z4965 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u62 Z2777 62),(R Z7106 u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5276 u86 86),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5870,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3048 121),(R Z7286 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4536,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u92 92),(R (R Z5377 u26 26) u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨Z3427,Z7553,Z3427,Z3427⟩⟩,⟨⟨Z583,(R (R Z4798 u26 26) u90 90),Z583,Z583⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5056 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2839,Z7152,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4285 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5310 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6325,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7337,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),Z4648,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1564,(R (R Z5401 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2404,Z6825,Z2404,Z2404⟩,⟨Z3472,Z7661,Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4842 u100 100),Z621,Z621⟩,⟨(R Z1789 u43 43),(R Z5574 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6965,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R Z5212 u86 86),Z935,Z935⟩,⟨Z2041,Z5787,Z2041,Z2041⟩,⟨(R (R Z2930 u118 118) u128 128),Z7184,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4309 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1182,Z1182⟩,⟨(R u107 Z2234 107),Z6713,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,(R Z7387 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4716,Z522,Z522⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5417 u26 26) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u107 Z2438 107),Z6871,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R Z7728 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4866,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1842 u52 52),(R Z5671 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2655,(R Z7029 u52 52),Z2655,Z2655⟩,Z3759⟩⟩,⟨⟨⟨Z159,(R (R Z4076 u78 78) u100 100),Z159,Z159⟩,⟨(R u84 Z999 84),(R (R Z5254 u86 86) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2078 u100 100),Z5841,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2962 121),(R Z7236 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4376 u93 93) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2260,Z6745,Z2260,Z2260⟩,⟨Z3373,(R Z7477 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z556 28),(R Z4777 u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1703 65),Z5470,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6894,Z2489,Z2489⟩,⟨Z3606,Z7818,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4936 u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,(R Z5699 u100 100),Z1920,Z1920⟩,⟨(R u84 Z2707 84),Z7063,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z801 96),(R Z5006 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5737,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z7114,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z267,(R (R Z4254 u26 26) u90 90),Z267,Z267⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5289 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2145,Z6007,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7298,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5381 u26 26) u90 90),Z1393,Z1393⟩,⟨(R Z2318 u46 46),(R Z6791 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3443,(R Z7603 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z593 u92 92),Z4803,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1760 u100 100),(R (R Z5529 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3910 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5197 u26 26) u86 86) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z5773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2851,Z7160,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4290 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2219 107),Z6469,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7349,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4672,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1577 u32 32),(R (R Z5405 u26 26) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2417,Z6856,Z2417,Z2417⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩,⟨⟨(R Z647 u78 78),(R Z4847 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 Z1808 107),(R Z5655 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6986,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z5219 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2052,Z5822,Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z7196,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4322 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5334 u26 26) u90 90) u93 93),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2238 107),Z6725,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,(R (R Z7397 u52 52) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z529 107),Z4732,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1666 1),(R Z5444 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),(R Z6877 u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3575,Z7783,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),Z4883,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,(R Z5684 u100 100),Z1893,Z1893⟩,⟨(R Z2662 u119 119),Z7041,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4096 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5260 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2082 u100 100),Z5850,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7259,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4416 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1347 28),(R (R Z5363 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2265 u43 43),Z6756,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3382,(R Z7484 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z561,(R (R Z4784 u26 26) u90 90),Z561,Z561⟩,⟨Z1715,Z5487,Z1715,Z1715⟩,⟨(R (R Z2504 u110 110) u128 128),Z6898,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3611,(R Z7825 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4941 u26 26) u78 78) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,(R Z5703 u100 100),Z1924,Z1924⟩,⟨Z2723,Z7073,Z2723,Z2723⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,(R (R (R Z4947 u26 26) u78 78) u90 90),Z771,Z771⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨Z2764,Z7079,Z2764,Z2764⟩⟩,⟨⟨(R Z189 u100 100),(R Z4116 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5265 u86 86),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2100 57),Z5861,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z7272,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4488 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R (R Z5369 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2275 107),(R Z6762 u52 52),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4791 u26 26) u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6904,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7835 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5036 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7139,Z2826,Z2826⟩⟩,⟨⟨Z286,(R (R (R Z4266 u26 26) u90 90) u100 100),Z286,Z286⟩,⟨Z1082,(R Z5300 u86 86),Z1082,Z1082⟩,⟨(R Z2162 u46 46),Z6083,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7313,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z436,Z4581,Z436,Z436⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R Z5394 u26 26) u90 90),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6805 u119 119),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3452,Z7620,Z3452,Z3452⟩⟩,⟨⟨Z599,Z4810,Z599,Z599⟩,⟨Z1765,(R Z5539 u93 93),Z1765,Z1765⟩,⟨(R Z2581 u52 52),Z6940,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3988 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5203 u26 26) u86 86) u90 90),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R (R Z2903 u52 52) u64 64),Z7173,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4300 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2224 107),(R Z6593 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3233 u64 64),Z7366,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R u96 Z1586 96),(R (R Z5410 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2429,(R Z6862 u119 119),Z2429,Z2429⟩,⟨Z3506,Z7706,Z3506,Z3506⟩⟩,⟨⟨Z654,Z4854,Z654,Z654⟩,⟨Z1823,(R Z5661 u100 100),Z1823,Z1823⟩,⟨(R Z2636 u52 52),Z7016,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5232 u86 86) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2059,Z5830,Z2059,Z2059⟩,⟨(R u57 Z2945 57),Z7209,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4344,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2253,Z6736,Z2253,Z2253⟩,⟨Z3337,Z7455,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4745 u78 78),Z548,Z548⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6886,Z2463,Z2463⟩,⟨Z3586,Z7799,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z722 7),Z4890,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,(R Z5690 u100 100),Z1900,Z1900⟩,⟨Z2694,(R Z7052 u119 119),Z2694,Z2694⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,(R (R (R Z4951 u26 26) u78 78) u90 90),Z780,Z780⟩,⟨(R Z1950 u46 46),Z5716,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7084,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4208 u86 86) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5273 u86 86),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),(R Z7281 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4512 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z5374 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2284,Z6770,Z2284,Z2284⟩,⟨Z3422,Z7540,Z3422,Z3422⟩⟩,⟨⟨Z577,(R (R Z4795 u26 26) u90 90),Z577,Z577⟩,⟨Z1744,Z5496,Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6911,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7845 u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5051 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,Z7147,Z2833,Z2833⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4276 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1098 u30 30),(R Z5304 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6271,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7328,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z458,Z4628,Z458,Z458⟩,⟨(R Z1470 u30 30),(R (R Z5398 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),Z6814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z7639,Z3469,Z3469⟩⟩,⟨⟨Z611,(R Z4824 u93 93),Z611,Z611⟩,⟨Z1777,(R Z5564 u93 93),Z1777,Z1777⟩,⟨Z2590,Z6953,Z2590,Z2590⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2035,Z5784,Z2035,Z2035⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z7177,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4306 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5325 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),(R Z6683 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7384,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),Z4704,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5414 u26 26) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2433 107),(R Z6867 u52 52),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,Z7720,Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4862,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1831,(R Z5668 u100 100),Z1831,Z1831⟩,⟨Z2643,(R Z7025 u52 52),Z2643,Z2643⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4059 u26 26) u78 78) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5250 u86 86) u100 100),Z961,Z961⟩,⟨Z2072,Z5837,Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7227,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4360,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z6742,Z2257,Z2257⟩,⟨Z3355,Z7474,Z3355,Z3355⟩⟩,⟨⟨Z553,(R (R Z4772 u86 86) u100 100),Z553,Z553⟩,⟨(R u65 Z1698 65),Z5463,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6890,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3594,(R Z7810 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,(R Z5696 u100 100),Z1911,Z1911⟩,⟨(R u84 Z2701 84),Z7059,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z790 96),(R (R Z4995 u78 78) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5733,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),Z7107,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4244 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R Z5286 u86 86),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5871,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3055 121),(R Z7288 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4540,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u92 92),(R (R Z5378 u26 26) u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2308,(R Z6777 u52 52),Z2308,Z2308⟩,⟨Z3428,Z7572,Z3428,Z3428⟩⟩,⟨⟨Z585,(R Z4799 u93 93),Z585,Z585⟩,⟨Z1757,Z5505,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,Z7153,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4286 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5311 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6327,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7339,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z470,Z4652,Z470,Z470⟩,⟨Z1565,(R (R Z5402 u26 26) u90 90),Z1565,Z1565⟩,⟨Z2405,Z6833,Z2405,Z2405⟩,⟨Z3473,Z7667,Z3473,Z3473⟩⟩,⟨⟨Z623,(R Z4843 u100 100),Z623,Z623⟩,⟨(R Z1790 u43 43),(R Z5576 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6976,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5215 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2042,Z5788,Z2042,Z2042⟩,⟨(R u57 Z2933 57),(R Z7186 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4310 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1186,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1186,Z1186⟩,⟨(R u107 Z2235 107),Z6717,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3318,(R Z7391 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z523 107),Z4720,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5423 u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2439 107),(R Z6873 u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,Z7770,Z3546,Z3546⟩⟩,⟨⟨Z705,Z4867,Z705,Z705⟩,⟨(R Z1844 u52 52),(R Z5681 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2659,(R Z7032 u52 52),Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4080 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z5255 u86 86) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2079 u100 100),Z5842,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2963 121),Z7242,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4400 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1341,Z1341⟩,⟨Z2261,(R Z6747 u119 119),Z2261,Z2261⟩,⟨Z3375,(R Z7478 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z557,(R Z4778 u86 86),Z557,Z557⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z6895,Z2498,Z2498⟩,⟨Z3608,Z7819,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,(R Z5700 u100 100),Z1921,Z1921⟩,⟨(R u84 Z2710 84),Z7064,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z803 96),(R Z5010 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5739,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2787 62),(R Z7117 u119 119),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z268,(R (R Z4255 u26 26) u90 90),Z268,Z268⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5290 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2151,Z6071,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7299,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4568,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1404 28),(R (R Z5390 u26 26) u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2320 u46 46),Z6793,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3445,Z7606,Z3445,Z3445⟩⟩,⟨⟨(R Z595 u92 92),Z4806,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1761 u100 100),(R (R Z5530 u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,Z6927,Z2556,Z2556⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R (R (R Z5198 u26 26) u86 86) u90 90),Z859,Z859⟩,⟨(R u71 Z2012 71),Z5776,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7163,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4291 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5316 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2220 107),Z6471,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4674,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1578 u32 32),(R (R Z5406 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2423 u43 43),Z6857,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7676 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4848 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1814 u100 100),(R Z5657 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z6988,Z2613,Z2613⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5220 u86 86),Z943,Z943⟩,⟨Z2053,Z5823,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7197,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4324 u100 100),Z334,Z334⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2239 107),Z6726,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3325,Z7405,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4734 u78 78) u86 86),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1668 1),(R Z5447 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2451,(R Z6879 u52 52),Z2451,Z2451⟩,⟨Z3581,Z7784,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z714 7),Z4884,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,(R Z5685 u100 100),Z1894,Z1894⟩,⟨Z2663,Z7045,Z2663,Z2663⟩,Z3775⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4100 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5261 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7263 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4469 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1349 28),(R (R Z5365 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2269 107),Z6757,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1717,Z5488,Z1717,Z1717⟩,⟨(R Z2505 u128 128),(R Z6899 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,(R Z7826 u119 119),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R Z5704 u100 100),Z1925,Z1925⟩,⟨Z2735,Z7074,Z2735,Z2735⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z773,(R (R (R Z4948 u26 26) u78 78) u90 90),Z773,Z773⟩,⟨(R Z1945 u46 46),Z5713,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7080 u52 52),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z194,(R Z4120 u78 78),Z194,Z194⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5266 u86 86),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u57 Z2102 57),Z5863,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),Z7273,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R Z4494 u100 100),Z386,Z386⟩,⟨Z1379,(R (R Z5370 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2278 107),Z6765,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3412,Z7518,Z3412,Z3412⟩⟩,⟨⟨Z573,(R (R Z4792 u26 26) u90 90),Z573,Z573⟩,⟨Z1729,Z5493,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6905,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7836 u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5044 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z5747,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z7141,Z2827,Z2827⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4268 u26 26) u90 90) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1086,(R Z5301 u86 86),Z1086,Z1086⟩,⟨Z2166,Z6169,Z2166,Z2166⟩,⟨(R (R Z3118 u122 122) u128 128),Z7314,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z440,Z4583,Z440,Z440⟩,⟨Z1461,(R (R Z5395 u26 26) u90 90),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z6810,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3454,(R Z7621 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z602,Z4811,Z602,Z602⟩,⟨Z1766,(R Z5547 u93 93),Z1766,Z1766⟩,⟨(R Z2582 u52 52),Z6941,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5204 u26 26) u86 86) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2031,Z5781,Z2031,Z2031⟩,⟨(R (R Z2904 u52 52) u64 64),Z7174,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4302 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2225 107),Z6611,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3234 u64 64),Z7371,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z499,Z4692,Z499,Z499⟩,⟨(R u96 Z1588 96),(R (R Z5411 u26 26) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,Z6863,Z2430,Z2430⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨Z1825,(R Z5662 u100 100),Z1825,Z1825⟩,⟨(R Z2637 u52 52),Z7022,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5233 u86 86) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2064,Z5832,Z2064,Z2064⟩,⟨(R u57 Z2947 57),Z7221,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4346,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2254,Z6739,Z2254,Z2254⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z549 28),(R Z4749 u78 78),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),Z5458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6887,Z2472,Z2472⟩,⟨Z3589,(R Z7801 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z4891,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z5691 u100 100),Z1902,Z1902⟩,⟨(R u84 Z2696 84),Z7053,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z782 u32 32),(R Z4959 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1951,Z5726,Z1951,Z1951⟩,⟨(R (R Z2771 u119 119) u125 125),Z7089,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4224 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5274 u86 86),Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z7283,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4516,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5375 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2287,Z6772,Z2287,Z2287⟩,⟨Z3424,Z7546,Z3424,Z3424⟩⟩,⟨⟨Z579,(R (R Z4796 u26 26) u90 90),Z579,Z579⟩,⟨Z1746,Z5500,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7847 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5052 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z7148,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4282 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),(R Z5307 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6297,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7331 u119 119),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),Z4632,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1472 u30 30),(R (R Z5399 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨Z3470,(R Z7641 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z615,(R Z4838 u100 100),Z615,Z615⟩,⟨(R Z1787 u43 43),(R Z5565 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2596,Z6955,Z2596,Z2596⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5210 u86 86) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2036,Z5785,Z2036,Z2036⟩,⟨(R (R Z2927 u118 118) u119 119),Z7181,(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4307 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5326 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2232 107),(R Z6687 u119 119),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7385,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),Z4708,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5415 u26 26) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2434 107),Z6869,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,(R Z7721 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4864,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1833,(R Z5669 u100 100),Z1833,Z1833⟩,⟨Z2647,(R Z7026 u119 119),Z2647,Z2647⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z5251 u86 86) u100 100),Z969,Z969⟩,⟨Z2076,Z5838,Z2076,Z2076⟩,⟨(R u121 Z2957 121),Z7232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6743,Z2258,Z2258⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z554 28),(R Z4773 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6892,Z2485,Z2485⟩,⟨Z3595,(R Z7813 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4931 u78 78) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,(R Z5697 u100 100),Z1914,Z1914⟩,⟨Z2703,Z7060,Z2703,Z2703⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z791,(R (R Z4999 u78 78) u100 100),Z791,Z791⟩,⟨(R Z1972 u110 110),Z5735,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z2781 62),Z7110,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4248 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5287 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z5872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7294,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1391 u92 92),(R (R Z5379 u26 26) u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z6784,Z2310,Z2310⟩,⟨Z3430,Z7582,Z3430,Z3430⟩⟩,⟨⟨Z587,(R Z4801 u100 100),Z587,Z587⟩,⟨Z1758,Z5507,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6923,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1998,Z5770,Z1998,Z1998⟩,⟨Z2848,Z7158,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4287 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5312 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),(R Z6341 u52 52),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7346,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z481,Z4656,Z481,Z481⟩,⟨Z1566,(R (R Z5403 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2409,Z6850,Z2409,Z2409⟩,⟨Z3489,Z7673,Z3489,Z3489⟩⟩,⟨⟨Z625,(R Z4845 u100 100),Z625,Z625⟩,⟨(R Z1791 u43 43),(R Z5582 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2610 u122 122),Z6978,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z5216 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2044,Z5817,Z2044,Z2044⟩,⟨(R u57 Z2935 57),Z7189,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4311 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5332 u26 26) u90 90) u93 93),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u107 Z2236 107),Z6720,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3319,(R Z7393 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z525,Z4724,Z525,Z525⟩,⟨Z1659,(R Z5424 u93 93),Z1659,Z1659⟩,⟨(R u107 Z2440 107),Z6874,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,Z7776,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),Z4877,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z5682 u100 100),Z1871,Z1871⟩,⟨(R Z2660 u119 119),Z7037,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3761⟩⟩,⟨⟨⟨Z163,(R Z4084 u78 78),Z163,Z163⟩,⟨(R u84 Z1002 84),(R (R Z5256 u86 86) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2080,Z5848,Z2080,Z2080⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7244,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1343 28),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2262,Z6748,Z2262,Z2262⟩,⟨Z3376,Z7479,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z558 28),(R Z4781 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1706,Z5472,Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u128 128),Z6896,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3609,Z7820,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1922,(R Z5701 u100 100),Z1922,Z1922⟩,⟨(R Z2713 u100 100),(R Z7067 u119 119),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z804 96),(R Z5019 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5740,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z7120,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R (R Z4256 u26 26) u90 90),Z269,Z269⟩,⟨Z1077,(R Z5292 u86 86),Z1077,Z1077⟩,⟨(R Z2157 u46 46),Z6077,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7301,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R Z5391 u26 26) u90 90),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u26 26) 28) u32 32)⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩,⟨⟨(R Z596 u92 92),Z4807,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1762 u100 100),(R (R Z5531 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z6928,Z2560,Z2560⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3982 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R (R Z5200 u26 26) u86 86) u90 90),Z864,Z864⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7165 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4292 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2221 107),(R Z6485 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3228,Z7363,Z3228,Z3228⟩⟩,⟨⟨(R Z490 u90 90),Z4676,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1579,(R (R Z5407 u26 26) u90 90),Z1579,Z1579⟩,⟨(R Z2426 u43 43),Z6858,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3501,(R Z7677 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4849,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1819,(R Z5658 u100 100),Z1819,Z1819⟩,⟨Z2632,(R Z6990 u52 52),Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,⟨(R u84 Z944 84),(R Z5221 u86 86),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2054,Z5824,Z2054,Z2054⟩,⟨(R u57 Z2941 57),(R Z7200 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2240 107),Z6731,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3326,Z7417,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1672 1),(R Z5449 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6880 u119 119),Z2454,Z2454⟩,⟨Z3582,(R Z7785 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u7 Z716 7),Z4886,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,(R Z5687 u100 100),Z1895,Z1895⟩,⟨(R Z2664 u119 119),Z7047,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3776⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4104 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),(R Z5262 u86 86),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2089 57),Z5852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7265,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R Z4472 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1350 28),(R (R Z5366 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u107 Z2271 107),Z6758,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1720,Z5489,Z1720,Z1720⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6900 u119 119),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3620,(R Z7828 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R (R Z4944 u26 26) u78 78) u90 90),Z758,Z758⟩,⟨Z1928,(R Z5705 u100 100),Z1928,Z1928⟩,⟨Z2738,Z7076,Z2738,Z2738⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32173 ok32173)
