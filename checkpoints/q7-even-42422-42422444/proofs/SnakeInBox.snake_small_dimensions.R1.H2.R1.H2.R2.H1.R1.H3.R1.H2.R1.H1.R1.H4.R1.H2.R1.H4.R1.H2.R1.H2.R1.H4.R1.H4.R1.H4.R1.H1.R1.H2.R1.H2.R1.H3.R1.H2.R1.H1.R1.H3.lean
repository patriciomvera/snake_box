import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139650191573046) (lf 90117) (lf 90117)) (node (lf 3288670217) (lf 1116987273641459756) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 9150566957436944203852) (lf 14027448519) (lf 14027448519)) (node (lf 17114587327) (lf 7231979454286396899370) (lf 17114587327) (lf 17114587327))) (node (node (lf 1269899) (lf 126459138850916) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8412679166894570913844) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 8855491120846208843872) (lf 66526426882133) (lf 66526426882133)) (lf 3391803)) (node (node (lf 117110136283283) (lf 7896044218846057807900) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 8855446061760190873654) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 5534689831825006821388) (lf 53332690018385) (lf 53332690018385)) (lf 3391859)) (node (node (lf 10805805200) (lf 7822194198753371848744) (lf 10805805200) (lf 10805805200)) (node (lf 127008023044291) (lf 1008926169741606976) (lf 127008023044291) (lf 127008023044291)) (node (lf 15973834922) (lf 7305766419586253045782) (lf 15973834922) (lf 15973834922)) (lf 117658213859356))) (node (node (node (lf 1597575) (lf 15704342592) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 9371900847131911159852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901283135817486237712) (lf 8412724220483030745172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244301) (lf 7969885249331675054128) (lf 3244301) (lf 3244301))) (node (node (lf 647185) (lf 756690503600504860) (lf 647185) (lf 647185)) (node (lf 1080961229026328744) (lf 837769591081353270) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136354476007638) (lf 9372063008604333998182) (lf 136354476007638) (lf 136354476007638)) (lf 3293511)) (node (node (lf 100065692762246) (lf 1144000075715313692) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 1026922976333267002) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7231817308207136849932) (lf 1876069) (lf 1876069)) (lf 3408255)) (node (node (lf 55528894308389) (lf 837761893963087912) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 1117024657037197376) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090855) (lf 7969849208440028119066) (lf 132507192090855) (lf 132507192090855)) (lf 119858042454056))) (node (node (node (lf 10000343173) (lf 125358016593996) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 9371765743541136310324) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9372062998708729348180) (lf 6107619411) (lf 6107619411)) (node (lf 3244315) (lf 8191291221909447508030) (lf 3244315) (lf 3244315))) (node (node (lf 1187857) (lf 8264916049926136627228) (lf 1187857) (lf 1187857)) (node (lf 3691405351) (lf 1053942375476887606) (lf 3691405351) (lf 3691405351)) (node (lf 794709) (lf 7969687068957837836296) (lf 794709) (lf 794709)) (lf 3277145)) (node (node (lf 981886983751221386) (lf 7896161312436369653788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 8265123232001670463546) (lf 1597507) (lf 1597507)) (node (lf 1958119) (lf 7305766414088694906892) (lf 1958119) (lf 1958119)) (lf 15033524320)) (node (node (lf 6641602578041397330052) (lf 8043735271623384268840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129207314768067) (lf 1117010363385823304) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713584) (lf 8191327234213792120864) (lf 202317723713584) (lf 202317723713584)) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 126458199326806) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 918833285130944564) (lf 7449485359) (lf 7449485359)) (node (lf 12617996333166656897094) (lf 8486511200076538052698) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3244331) (lf 8191327260602071187536) (lf 3244331) (lf 3244331))) (node (node (lf 14026940553) (lf 819740898383806492) (lf 14026940553) (lf 14026940553)) (node (lf 8120705079) (lf 8486457137089800208438) (lf 8120705079) (lf 8120705079)) (node (lf 105784551419033653416149022) (lf 7231979435594699227144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359083)) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 981896874993221696) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983273) (lf 7305631310497920057364) (lf 16711983273) (lf 16711983273)) (lf 1116994971498381370)) (node (node (lf 127005875298467) (lf 9150666016837537234984) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 1117021358502264904) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089143) (lf 8781623046772594769956) (lf 2089143) (lf 2089143)) (lf 131953475846196)))) (node (node (node (node (lf 155659) (lf 123157785346106) (lf 155659) (lf 155659)) (node (lf 97318121824393) (lf 7822338316140471222316) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972619) (lf 9371972922318135263308) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 8781505956480817807402) (lf 3187075) (lf 3187075))) (node (node (lf 42334217805837) (lf 139653278580836) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 8265123228703135580212) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 9372026976508780085344) (lf 53332287332425) (lf 53332287332425)) (lf 3277119)) (node (node (lf 810733704834072708) (lf 8486340029205837201436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1532061) (lf 9150611981338590085174) (lf 1532061) (lf 1532061)) (node (lf 123710025179345) (lf 6124985642184786214924) (lf 123710025179345) (lf 123710025179345)) (lf 3539315)) (node (node (lf 15033704592) (lf 810740296198815784) (lf 15033704592) (lf 15033704592)) (node (lf 1035945575395639430) (lf 1144034160575987776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999)) (lf 128653330300956))) (node (node (node (lf 1335443) (lf 13690830920) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 9150666019036560490540) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595533) (lf 9150593983432754987092) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244303) (lf 7305793463174249873470) (lf 3244303) (lf 3244303))) (node (node (lf 647215) (lf 8264898035527627112476) (lf 647215) (lf 647215)) (node (lf 1080961228892078224) (lf 8486340043499488362550) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107521051) (lf 5460866824533992112136) (lf 6107521051) (lf 6107521051)) (lf 3195211)) (node (node (lf 1269787) (lf 981870486714122268) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 1144016568389795898) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 7010483400919983849484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9060286475)) (node (node (lf 88255274378863047984037892) (lf 92363809095720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1008918473160097864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 7969741125347505913888) (lf 131407411994799) (lf 131407411994799)) (lf 128654135607336))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 98960878862388) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 9150566962934502342742) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277089) (lf 8781650082664010203198) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 810733699665920028) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 954863182198407222) (lf 30239992635415) (lf 30239992635415)) (node (lf 696349) (lf 6493992579054663139336) (lf 696349) (lf 696349)) (lf 3342687)) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 9371954898024021098554) (lf 6644359235) (lf 6644359235)) (node (lf 1892519) (lf 8781505939988143390732) (lf 1892519) (lf 1892519)) (lf 16644137080)) (node (node (lf 56628540153895) (lf 9371900844932887904296) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 1053962166686400584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507191877809) (lf 7969759141945038684196) (lf 132507191877809) (lf 132507191877809)) (lf 100067638165556))) (node (node (node (lf 9740205152082650513412) (lf 139652339056726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243495) (lf 8265060178308352278580) (lf 4228243495) (lf 4228243495)) (node (lf 14967054551) (lf 9371954915616207143002) (lf 14967054551) (lf 14967054551)) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 8043600157037493141532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120606761) (lf 9371900852629469298742) (lf 8120606761) (lf 8120606761)) (node (lf 123710025195735) (lf 8191210127429340741640) (lf 123710025195735) (lf 123710025195735)) (lf 3162479)) (node (node (lf 4228112411) (lf 9150593952646429409308) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 1144026463994478656) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131956832239784) (lf 7969876226739257507860) (lf 131956832239784) (lf 131956832239784)) (lf 1117021359777448042)) (node (node (lf 8486322024707362447494) (lf 8264952087519248678956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1695823) (lf 1144050653250650184) (lf 1695823) (lf 1695823)) (node (lf 1144050660230742198) (lf 7231979452087373643814) (lf 1144050660230742198) (lf 1144050660230742198)) (lf 12214337590)))) (node (node (node (node (lf 548883) (lf 589888) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 9371864818334892130348) (lf 11879653541) (lf 11879653541)) (node (lf 16040845519) (lf 8043744303011894837332) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7305766433879904206896) (lf 3482023) (lf 3482023))) (node (node (lf 112711552868493) (lf 136355146301546) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491191848) (lf 8634085131775761973300) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12691900407449987481672) (lf 9371981942711529554020) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3440961)) (node (node (lf 954862087519248516) (lf 954848888547180572) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 102266662387868) (lf 9150639002936354357302) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709958062288) (lf 7231790286609372577804) (lf 123709958062288) (lf 123709958062288)) (lf 3424633)) (node (node (lf 2886000675) (lf 9371756729744811786280) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1080987063388209216) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 8191327228716233981974) (lf 69826572574823) (lf 69826572574823)) (lf 98967321215016))) (node (node (node (lf 1089541) (lf 15033172040) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 7896026217641687826484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178579089) (lf 8855473099850629562452) (lf 132505178579089) (lf 132505178579089)) (node (lf 3522835) (lf 8781532989073698357310) (lf 3522835) (lf 3522835))) (node (node (lf 1433745) (lf 9150341751067296202780) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 100060390490166) (lf 1482805) (lf 1482805)) (node (lf 14899962010) (lf 6272523563778688778248) (lf 14899962010) (lf 14899962010)) (lf 3178833)) (node (node (lf 85232590957989897410068490) (lf 7822338307344378200092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796044462) (lf 8633995063081749282874) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 7010501415318493364236) (lf 1892455) (lf 1892455)) (lf 12080701492)) (node (node (lf 125905424130211) (lf 1144006672785080360) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410416455883) (lf 981901273039798344) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762366017710) (lf 7305766425083811184672) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 98967589650476))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 981883680853590068) (lf 11879686309) (lf 11879686309)) (node (lf 14295793812) (lf 9150593984532266614870) (lf 14295793812) (lf 14295793812)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))) (node (node (lf 5436088337) (lf 8043591149838238384156) (lf 5436088337) (lf 5436088337)) (node (lf 12819292327) (lf 8043699250522946633782) (lf 12819292327) (lf 12819292327)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (lf 3424613)) (node (node (lf 88521223397517) (lf 9371900838335818137628) (lf 88521223397517) (lf 88521223397517)) (node (lf 111063963566275) (lf 9372062984415078187066) (lf 111063963566275) (lf 111063963566275)) (node (lf 16175128805) (lf 8781623033578455236620) (lf 16175128805) (lf 16175128805)) (lf 1035920282600914984)) (node (node (lf 88859811120685952419553286) (lf 8412724196293774934056) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 1117015860944044104) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7231979450987862016036) (lf 811059) (lf 811059)) (lf 112162266251316))) (node (node (node (lf 756683911430455428) (lf 136354072559706) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702695) (lf 8265096207105371308084) (lf 11879702695) (lf 11879702695)) (node (lf 14967038151) (lf 9150639022727563657306) (lf 14967038151) (lf 14967038151)) (lf 3244337)) (node (node (lf 82814444134824463330082835) (lf 8633895967397272535068) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576115755) (lf 8634040096878999814198) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202699612375) (lf 7969876220142187741192) (lf 140202699612375) (lf 140202699612375)) (lf 3309935)) (node (node (lf 6375858207) (lf 9371972895929856196636) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1026937269984591936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 7010510428015306260502) (lf 1925227) (lf 1925227)) (lf 94568469331996)) (node (node (lf 2751782949) (lf 8264961094718503436332) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 8486457149184428113996) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 8781505954281794551846) (lf 2089087) (lf 2089087)) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 14630469696) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 8265123246295321624660) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 7305793455477668479024) (lf 3260681) (lf 3260681))) (node (node (lf 7527046286980976582794) (lf 139654620758136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849705) (lf 8855473082258443518004) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117015867454570708) (lf 9372026978707803340900) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 10256777044238822162438) (lf 1026906483658850332) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956091) (lf 102259413745722) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709555343520) (lf 7969660049559096819724) (lf 123709555343520) (lf 123709555343520)) (lf 3219847)) (node (node (lf 93469629776035) (lf 7822239234749645635624) (lf 93469629776035) (lf 93469629776035)) (node (lf 48933166964745) (lf 1144039658134208576) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 7305631313796454940698) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11274879016))) (node (node (node (lf 4630585349) (lf 116561923440716) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8486322028001467220020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080978823360118928) (lf 9150639019429028773972) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3277079) (lf 8781541996272953114686) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 774704902646890524) (lf 1433735) (lf 1433735)) (node (lf 12148056213) (lf 981884780365217846) (lf 12148056213) (lf 12148056213)) (node (lf 794715) (lf 5682263782215928414216) (lf 794715) (lf 794715)) (lf 3391829)) (node (node (lf 837755303000948874) (lf 8486421093999130017820) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592289) (lf 9150539925943575281722) (lf 4362592289) (lf 4362592289)) (node (lf 1612349146651181094) (lf 7305703363693911605260) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 1105984)) (node (node (lf 99517145063557) (lf 8265060171711282511912) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314784459) (lf 1144030862041055304) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372022478413690945710) (lf 8781505950983259668512) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 116559775957036))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1053941275965259828) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 9150639020528540401750) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309863) (lf 8191291226307494019142) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 8633886960198017777692) (lf 11879456909) (lf 11879456909)) (node (lf 4362526773) (lf 7896161326730020814902) (lf 4362526773) (lf 4362526773)) (node (lf 53332690001951) (lf 7010555456314998652936) (lf 53332690001951) (lf 53332690001951)) (lf 3359079)) (node (node (lf 88521223348365) (lf 8486484144393913319452) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 123151745351744) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128745) (lf 7969687075554907602964) (lf 16175128745) (lf 16175128745)) (lf 1035922481355735084)) (node (node (lf 127004935774371) (lf 8634112146776456478760) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 1053968763756265544) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040023) (lf 8781505953182282924068) (lf 2040023) (lf 2040023)) (lf 123157382692916))) (node (node (node (lf 221195) (lf 128657893703776) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8855392017465150701620) (lf 12819226795) (lf 12819226795)) (node (lf 999917878962077846) (lf 8634112177562782056544) (lf 999917878962077846) (lf 999917878962077846)) (lf 3424565)) (node (node (lf 84672462880915) (lf 837755296893321244) (lf 84672462880915) (lf 84672462880915)) (node (lf 1414164371814563866) (lf 8412697182392592056374) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479630) (lf 7969930263337716285448) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3441009)) (node (node (lf 10625612834976808796176) (lf 6641602578033813061672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 1117009263874179136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 7010555464011580047382) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469507100)) (node (node (lf 2751782921) (lf 9371783753541599313964) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 8043744298613848326220) (lf 6375989319) (lf 6375989319)) (node (lf 210015244501054) (lf 8191327237512327004198) (lf 210015244501054) (lf 210015244501054)) (lf 126456051843126))))) (node (node (node (node (node (lf 155653) (lf 12482773050) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1144008871808335916) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966989007) (lf 9371927886321861476428) (lf 14966989007) (lf 14966989007)) (node (lf 140203773386943) (lf 7674701312056231444522) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1400971) (lf 128658162139236) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8486466143189543338036) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 9150639026026098540640) (lf 53332287348809) (lf 53332287348809)) (lf 3473723)) (node (node (lf 117108525670533) (lf 8043618171436002656284) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155389082) (lf 9150593966940080570422) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018337) (lf 5682263784414951669772) (lf 53332690018337) (lf 53332690018337)) (lf 3424627)) (node (node (lf 123156108116112) (lf 8264916056523206393896) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023109831) (lf 1026940568519524416) (lf 127008023109831) (lf 127008023109831)) (node (lf 130857655943338) (lf 7969849206241004863510) (lf 130857655943338) (lf 130857655943338)) (lf 119857237147676))) (node (node (node (lf 1204363) (lf 16107044928) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8265123224305089069100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 8486511196778003169364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 8191246178216592326704) (lf 3293453) (lf 3293453))) (node (node (lf 253963) (lf 7527028272577902870556) (lf 253963) (lf 253963)) (node (lf 8855234388183685070992) (lf 7822257256844736544822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136354476007636) (lf 9150666053121420951658) (lf 136354476007636) (lf 136354476007636)) (lf 3342663)) (node (node (lf 117657878806662) (lf 918820090991411228) (lf 117657878806662) (lf 117657878806662)) (node (lf 96114251527134608856891438) (lf 1035930175722225722) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 195719848542276) (lf 7305604284502109274124) (lf 195719848542276) (lf 195719848542276)) (lf 3441023)) (node (node (lf 55528894341157) (lf 7822257249148155150376) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460473106039095364) (lf 1144050653250650176) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203907735787) (lf 8191210137324945391642) (lf 140203907735787) (lf 140203907735787)) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 128656551526476) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 837768491032854580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 8781587032269226901566) (lf 3277083) (lf 3277083))) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 1080963973643763766) (lf 4228309031) (lf 4228309031)) (node (lf 794701) (lf 7969714090555602108424) (lf 794701) (lf 794701)) (lf 3178845)) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7674701295563557027852) (lf 16040911047) (lf 16040911047)) (lf 15435874315)) (node (node (lf 8412490009117514285188) (lf 8265096200508301541416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043708269824413548682) (lf 1144031961552699464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723467824) (lf 8781623044573571514400) (lf 202317723467824) (lf 202317723467824)) (lf 131952938975276))) (node (node (node (lf 9740061023700435124228) (lf 128657222615126) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 954862082686779444) (lf 3154468903) (lf 3154468903)) (node (lf 12617969311018801217558) (lf 8634085152666482901082) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3309867)) (node (node (lf 11879587985) (lf 7527091322972686172188) (lf 11879587985) (lf 11879587985)) (node (lf 8120623145) (lf 8634031089679745056822) (lf 8120623145) (lf 8120623145)) (node (lf 105785658228184424664121374) (lf 7305766411889671651336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391851)) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1008918473160097856) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081577) (lf 7969714097152671875092) (lf 16712081577) (lf 16712081577)) (lf 112155286896647)) (node (node (lf 6715398561535624495238) (lf 9372026945722454507560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114362968260748) (lf 1144042956669141064) (lf 114362968260748) (lf 114362968260748)) (node (lf 1892567) (lf 7010555472807673069606) (lf 1892567) (lf 1892567)) (lf 136351522422836)))) (node (node (node (node (lf 286731) (lf 125356808634426) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 16040714443) (lf 9150621000632472748108) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 8191327239711350259754) (lf 3252619) (lf 3252619))) (node (node (lf 80999653353768227677749252) (lf 128658296356966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 8634058110177997701172) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769429) (lf 9372063005305799114848) (lf 66526963769429) (lf 66526963769429)) (lf 3309887)) (node (node (lf 954848892909928580) (lf 9150422815860589019164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482925) (lf 9371972910223507357750) (lf 1482925) (lf 1482925)) (node (lf 123710025179297) (lf 6272559594774731063308) (lf 123710025179297) (lf 123710025179297)) (lf 3252619)) (node (node (lf 1335331) (lf 7822230227550390878248) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442438) (lf 1026943867054456896) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856929895) (lf 7969876227838769135638) (lf 62129856929895) (lf 62129856929895)) (lf 136349911810076))) (node (node (node (lf 1597587) (lf 14227767368) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 819754092523339828) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353743) (lf 9371954912317672259668) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260687) (lf 7674728344649111994430) (lf 3260687) (lf 3260687))) (node (node (lf 81605370723245044590002182) (lf 8412471988117571960860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 8633913996089433210934) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (lf 3244363)) (node (node (lf 50031738724379) (lf 1008892084880998428) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 8043699252721969889338) (lf 140200551866551) (lf 140200551866551)) (node (lf 195719848296484) (lf 7231844329804901122060) (lf 195719848296484) (lf 195719848296484)) (lf 11275395112)) (node (node (lf 88255274414891845003001860) (lf 954855485616947240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385855918090) (lf 1035940071326974024) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485263) (lf 7969786161343779700768) (lf 140203773485263) (lf 140203773485263)) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 119860995244116) (lf 13221601413) (lf 13221601413)) (node (lf 11879686315) (lf 918833285130879028) (lf 11879686315) (lf 11879686315)) (node (lf 119311307415701) (lf 8412724221582542372950) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293473) (lf 7674737355146901635140) (lf 3293473) (lf 3293473))) (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1008906378532159542) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 7969732104954111623176) (lf 630813) (lf 630813)) (lf 3514795)) (node (node (lf 18143888187405) (lf 8634031075386093895708) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 9150611983537613340730) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)) (lf 17046757502)) (node (node (lf 88858040197222780681601030) (lf 8486466136592473571368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1117012562409111624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174948529) (lf 7010555471708161441828) (lf 16174948529) (lf 16174948529)) (lf 102266661453876))) (node (node (node (lf 9740205152083120300038) (lf 123159932829786) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 9150503893848021368884) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 9150612001129799385178) (lf 122610110881943) (lf 122610110881943)) (lf 3522861)) (node (node (lf 1204243) (lf 8264961085922410414108) (lf 1204243) (lf 1204243)) (node (lf 8120705065) (lf 8265105215404137693238) (lf 8120705065) (lf 8120705065)) (node (lf 123710025195727) (lf 8781505937789120135176) (lf 123710025195727) (lf 123710025195727)) (lf 3244399)) (node (node (lf 6375596059) (lf 9371954881531346681884) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 963886874261880896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136354878750888) (lf 7674755343157132083220) (lf 136354878750888) (lf 136354878750888)) (lf 1117024658312331376)) (node (node (lf 8486322024707295297670) (lf 6863008545114027376684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 7896161338824648720460) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929)) (lf 12214403126)))) (node (node (node (node (lf 548899) (lf 13690830912) (lf 548899) (lf 548899)) (node (lf 11342749833) (lf 7896161321232462676012) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7969849220534656024624) (lf 3178761) (lf 3178761))) (node (node (lf 112710479093893) (lf 139653681234026) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494582086001678942224) (lf 8855446060660679245876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 8855491123045232099428) (lf 123709622509781) (lf 123709622509781)) (lf 3473729)) (node (node (lf 1237015) (lf 963856087936139292) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9371999931821271629878) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 7305577262904345001996) (lf 123709958062240) (lf 123709958062240)) (lf 3449251)) (node (node (lf 11208532131) (lf 6863008542915004121128) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1117015860944044096) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 6493974574551758274586) (lf 69826572574799) (lf 69826572574799)) (lf 100066832859176))) (node (node (node (lf 872488965) (lf 15435874376) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8043600170231632674868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 9150621005030519259220) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162391) (lf 7674737351848366751806) (lf 3162391) (lf 3162391))) (node (node (lf 1695889) (lf 6641602571436743295004) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 918834384642506806) (lf 3557187621) (lf 3557187621)) (node (lf 122060489179290) (lf 6493884492663606050824) (lf 122060489179290) (lf 122060489179290)) (lf 3211601)) (node (node (lf 120407060603027) (lf 7896125283639350624284) (lf 120407060603027) (lf 120407060603027)) (node (lf 139650796011694) (lf 9371864826031473524794) (lf 139650796011694) (lf 139650796011694)) (node (lf 56631493189671) (lf 7969732107153134878732) (lf 56631493189671) (lf 56631493189671)) (lf 12080734260)) (node (node (lf 125906229436579) (lf 1053934678895558696) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 1008922871206674504) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 7674701306558673305632) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100067101294636))) (node (node (node (lf 73735) (lf 128657088397396) (lf 73735) (lf 73735)) (node (lf 11879686285) (lf 1008905279020466228) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 8781623064364780814404) (lf 3211559) (lf 3211559))) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 12819292311) (lf 8265060179407863906358) (lf 12819292311) (lf 12819292311)) (node (lf 69825498701915) (lf 7969741112153366380552) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 10805813403) (lf 8043744272225569259548) (lf 10805813403) (lf 10805813403)) (node (lf 1613893) (lf 112155286896704) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 7010456383720266088468) (lf 16711999717) (lf 16711999717)) (lf 1053934681110429736)) (node (node (lf 88859811120685952352403462) (lf 8634085125178692206632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1144037459110920264) (lf 42336231399437) (lf 42336231399437)) (node (lf 203416228479026) (lf 7305766427282834440228) (lf 203416228479026) (lf 203416228479026)) (lf 116560312827956))) (node (node (node (lf 92368171745412) (lf 139652607492186) (lf 92368171745412) (lf 92368171745412)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 9372026973210245202010) (lf 122609976533143) (lf 122609976533143)) (lf 3260721)) (node (node (lf 10134659219) (lf 8855256896282189807644) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8855401025763917086774) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 7674737322161552801800) (lf 140202699612367) (lf 140202699612367)) (lf 3342703)) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839556) (lf 1035944469373550656) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 7305658333195195957270) (lf 61030076604459) (lf 61030076604459)) (lf 98966515908636)) (node (node (lf 22542605918217) (lf 8486322023603420708908) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 8634031101774372962380) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 7305793449980110340134) (lf 69826438225983) (lf 69826438225983)) (lf 119858981978166)))) (node (node (node (node (lf 1335429) (lf 15033172032) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 8634031084182186917932) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192781) (lf 8412697198885266473044) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 7527046286980775231620) (lf 6346436651858344083484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833321) (lf 9150620987438333214772) (lf 132503030833321) (lf 132503030833321)) (node (lf 123159866687700) (lf 9372063007504822370404) (lf 123159866687700) (lf 123159866687700)) (lf 3211591)) (node (node (lf 10256777044239291965446) (lf 1035913683047809052) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956087) (lf 918836583665762362) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3416479)) (node (node (lf 1351717) (lf 8264961092519480180776) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1080990361923141696) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361578709332567638062) (lf 7969714100451206758426) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 112161460944936))) (node (node (node (lf 2483134469) (lf 117661435084876) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8633895980591412068404) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 9371999948313946046548) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293463) (lf 7969903271426765963326) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 7527046286976412385308) (lf 1695879) (lf 1695879)) (node (lf 12148048020) (lf 1008906378532094006) (lf 12148048020) (lf 12148048020)) (node (lf 745557) (lf 5903624711100845686792) (lf 745557) (lf 745557)) (lf 3359063)) (node (node (lf 981870491076804746) (lf 8633995046589074866204) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 9371900854828492554298) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612345298024710182) (lf 7674638245168773726220) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 1138752)) (node (node (lf 125906229469349) (lf 8486421100596199784488) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416439491) (lf 981902372551442504) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 7969876233336327274528) (lf 1974385) (lf 1974385)) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 119861129461846) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1080962874132135988) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 9372026971011221946454) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326247) (lf 8191327255104513048646) (lf 3326247) (lf 3326247))) (node (node (lf 14026940557) (lf 9150395794262824747036) (lf 14026940557) (lf 14026940557)) (node (lf 3691421737) (lf 8043735279319965663286) (lf 3691421737) (lf 3691421737)) (node (lf 69825364451415) (lf 7305703361494888349704) (lf 69825364451415) (lf 69825364451415)) (lf 3408231)) (node (node (lf 10805813397) (lf 8634058096983858167836) (lf 10805813397) (lf 10805813397)) (node (lf 97926681079912863791333380) (lf 126450682888256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999657) (lf 6493974571253223391252) (lf 16711999657) (lf 16711999657)) (lf 1116987274916986924)) (node (node (lf 100617059377319) (lf 8855473075661373751336) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 1080990361923141704) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039991) (lf 7969885242734605287460) (lf 2039991) (lf 2039991)) (lf 125356405981236))) (node (node (node (lf 352267) (lf 131956428636256) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (lf 3424567)) (node (node (lf 1220629) (lf 837755297430192156) (lf 1220629) (lf 1220629)) (node (lf 12819325099) (lf 8412724203990356328502) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621446862) (lf 8191291192222633558024) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3457393)) (node (node (lf 10625756950164884652048) (lf 6715389554328785485864) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 1144030862041055296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 7305703369191469744150) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10469572636)) (node (node (lf 3288670245) (lf 94562832351276) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 9150548943038434689100) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884026638398) (lf 7010555475006696325162) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 128655075131446))))) (node (node (node (node (node (lf 286725) (lf 116560715481146) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 954857684640268332) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 9150593979034708475980) (lf 16040730831) (lf 16040730831)) (node (lf 140203706269886) (lf 7969849217236121141290) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1663115) (lf 131956697071716) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 8855401024664405458996) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 9371999954911015813216) (lf 66526963769431) (lf 66526963769431)) (lf 3162431)) (node (node (lf 117110136348821) (lf 8264979100320919928860) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532085) (lf 9371954895824997842998) (lf 1532085) (lf 1532085)) (node (lf 53332689952801) (lf 5903624713299868942348) (lf 53332689952801) (lf 53332689952801)) (lf 3473779)) (node (node (lf 15033704604) (lf 9150359772062875484200) (lf 15033704604) (lf 15033704604)) (node (lf 963883583311200390) (lf 1053962166686400576) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772237994) (lf 8191210135125922136086) (lf 15772237994) (lf 15772237994)) (lf 125354795368476))) (node (node (node (lf 1335435) (lf 16643981376) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 8634085149367948017748) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162383) (lf 7969930285327948841008) (lf 3162383) (lf 3162383))) (node (node (lf 385055) (lf 7822176177757792567324) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 8264979114614571089974) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 9372063010803357253738) (lf 1794139) (lf 1794139)) (lf 3490121)) (node (node (lf 963870385950048390) (lf 954848888547246108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251527134608856891422) (lf 1116994970222854202) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 195719848542244) (lf 7969687071156861091852) (lf 195719848542244) (lf 195719848542244)) (lf 3473791)) (node (node (lf 88253503491431971867082756) (lf 8264979106917989695528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 954875276826345544) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 7969876230037792391194) (lf 132507192090831) (lf 132507192090831)) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 131955086458956) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 7822257255745224917044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933445) (lf 8486484176279750525014) (lf 5704933445) (lf 5704933445)) (node (lf 3178785) (lf 8191327250706466537534) (lf 3178785) (lf 3178785))) (node (node (lf 3288473613) (lf 6715425576528734748700) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 1116992771199598646) (lf 4228309015) (lf 4228309015)) (node (lf 794653) (lf 6125057697579801018376) (lf 794653) (lf 794653)) (lf 3277151)) (node (node (lf 18143888236565) (lf 8265096193911231774748) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 9150566947541339553850) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7969849200743446724620) (lf 16040911015) (lf 16040911015)) (lf 16107233392)) (node (node (lf 8412526040113556504708) (lf 8412670153098246389800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 1008926169741606984) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194321) (lf 6494001601647080685604) (lf 16175194321) (lf 16175194321)) (lf 136350985551916))) (node (node (node (lf 9740205138888510980100) (lf 131955757547606) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1008905279020531764) (lf 4228243499) (lf 4228243499)) (node (lf 12617996333166656798742) (lf 8855446081551400173658) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3326251)) (node (node (lf 14027071633) (lf 7822239228152575868956) (lf 14027071633) (lf 14027071633)) (node (lf 4362510377) (lf 8855392018564662329398) (lf 4362510377) (lf 4362510377)) (node (lf 105785658228184424395685918) (lf 7674701293364533772296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3441003)) (node (node (lf 6375612447) (lf 8634085118581622439964) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 1053954470104891456) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549855972) (lf 7231979442191768993812) (lf 136355549855972) (lf 136355549855972)) (lf 128652189450312)) (node (node (lf 8486285992611741450374) (lf 810742495758942252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713499443340) (lf 1117024657037197384) (lf 112713499443340) (lf 112713499443340)) (node (lf 1892535) (lf 7305703377987562766374) (lf 1892535) (lf 1892535)) (lf 139650057355316)))) (node (node (node (node (lf 548875) (lf 136351925076026) (lf 548875) (lf 548875)) (node (lf 11342766217) (lf 8486421102795223040044) (lf 11342766217) (lf 11342766217)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 8781623050071129653290) (lf 3318163) (lf 3318163))) (node (node (lf 81000834017446539126980612) (lf 136354877866086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 8412724202890844700724) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 8634112179761805312100) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 954862087519248530) (lf 9371783744745506291740) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482909) (lf 8855473083357955145782) (lf 1482909) (lf 1482909)) (node (lf 123710025113761) (lf 6493920523659648335884) (lf 123710025113761) (lf 123710025113761)) (lf 3375481)) (node (node (lf 2617548835) (lf 8264952085320225423400) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 1035951066443415616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574827) (lf 7674737329858134196246) (lf 69826572574827) (lf 69826572574827)) (lf 139648446742556))) (node (node (node (lf 1597603) (lf 14362001480) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 7527091336166825705524) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353741) (lf 9150611997831264501844) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293455) (lf 7969876249829001691198) (lf 3293455) (lf 3293455))) (node (node (lf 1187979) (lf 8486258964412544385052) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 8855274924974350483510) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 5903588682303826657288) (lf 122610245001371) (lf 122610245001371)) (lf 3260747)) (node (node (lf 50031738740763) (lf 1116978477548503068) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844192430) (lf 8412634134196832010298) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369543845) (lf 7305631306099873546252) (lf 15369543845) (lf 15369543845)) (lf 11274616843)) (node (node (lf 88255274414894044227608580) (lf 1008898681950699560) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 99740291233317385788735498) (lf 1117004865827602504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485231) (lf 8191147090228696973344) (lf 140203773485231) (lf 140203773485231)) (lf 136350717116456))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 954862082686713908) (lf 11611234469) (lf 11611234469)) (node (lf 14497259716) (lf 8486511197877514797142) (lf 14497259716) (lf 14497259716)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 5435957257) (lf 7822230220953321111580) (lf 5435957257) (lf 5435957257)) (node (lf 11437260579116744491030) (lf 1144014369366540342) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839366270349736509468) (lf 6494001586253917896712) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3375461)) (node (node (lf 2214830101) (lf 8855392004271011168284) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 9371972912422530613306) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 7969930265536739541004) (lf 16040911015) (lf 16040911015)) (lf 92368305455144)) (node (node (lf 88859811084653856798556166) (lf 9150548923247225389096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1144034160575987784) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7305703376888051138596) (lf 132507124760752) (lf 132507124760752)) (lf 12080119860))) (node (node (node (lf 756683911430455428) (lf 125358956118106) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449600047) (lf 7896161325630509187124) (lf 7449600047) (lf 7449600047)) (node (lf 14564384967) (lf 9150621008329054142554) (lf 14564384967) (lf 14564384967)) (lf 3178801)) (node (node (lf 1543675923) (lf 8412535038512355262492) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732671016) (lf 8412679167994082541622) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 140202833862875) (lf 7305793433487435923464) (lf 140202833862875) (lf 140202833862875)) (lf 3260783)) (node (node (lf 4228112407) (lf 8634103132980131954716) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 981901273039798336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549855912) (lf 8781623037976501747732) (lf 136355549855912) (lf 136355549855912)) (lf 1144050654123114616)) (node (node (lf 1384489) (lf 819749694476828716) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 8265096220299510841420) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 7674701309857208188966) (lf 25233924184) (lf 25233924184)) (lf 112162400469046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 8043735273822407524396) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192783) (lf 8634040113371674230868) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 8191210149419573297200) (lf 3211529) (lf 3211529))) (node (node (lf 6346382602072256233604) (lf 136355548954736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 9150593965840568942644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930391) (lf 9371999957110039068772) (lf 136904298930391) (lf 136904298930391)) (lf 3547567)) (node (node (lf 10256632915856606773254) (lf 981870486714056732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 9372026953419035902006) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709957996704) (lf 7453151215494289850380) (lf 123709957996704) (lf 123709957996704)) (lf 3473785)) (node (node (lf 11476967587) (lf 819747495453573160) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 1144037459110920256) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 7010483408616565243930) (lf 69826438324327) (lf 69826438324327)) (lf 102265856147496))) (node (node (node (lf 1409359877) (lf 15704342600) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 8264961099116549947444) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080987069898670284) (lf 9371981933915436531796) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211543) (lf 7969885257028256448574) (lf 3211543) (lf 3211543))) (node (node (lf 1433739) (lf 6715389547731715719196) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 954863182198341686) (lf 3557072917) (lf 3557072917)) (node (lf 14698496154) (lf 7010393326728413020168) (lf 14698496154) (lf 14698496154)) (lf 3244369)) (node (node (lf 120409073885339) (lf 8265060165114212745244) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196298414) (lf 8265096210403906191418) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231)) (lf 12214919222)) (node (node (lf 99517413531813) (lf 1116985074618269736) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410282221763) (lf 1053958868151468104) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762365821102) (lf 7969849211738563002400) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 11543248940))) (node (node (node (lf 188423) (lf 131955623329876) (lf 188423) (lf 188423)) (node (lf 11611185293) (lf 1026919677798383668) (lf 11611185293) (lf 11611185293)) (node (lf 52232775721043) (lf 9371972927815693402198) (lf 52232775721043) (lf 52232775721043)) (node (lf 3227943) (lf 7969903275824812474438) (lf 3227943) (lf 3227943))) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 12282290327) (lf 8412634131997808754742) (lf 12282290327) (lf 12282290327)) (node (lf 53332690034719) (lf 6494019600652427411464) (lf 53332690034719) (lf 53332690034719)) (lf 3506533)) (node (node (lf 10537361557) (lf 8265123215508996046876) (lf 10537361557) (lf 10537361557)) (node (lf 55530505183301) (lf 116553870278720) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023721) (lf 7231817312605183361044) (lf 15504023721) (lf 15504023721)) (lf 1080956278606266408)) (node (node (lf 96218610196643) (lf 9150593959243499175976) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535388872717) (lf 1117018059967332424) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089209) (lf 7969849213937586257956) (lf 2089209) (lf 2089209)) (lf 117659824472116))) (node (node (node (lf 92368641532038) (lf 125359358771296) (lf 92368641532038) (lf 92368641532038)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 9372063002007264231514) (lf 14967038103) (lf 14967038103)) (lf 3309873)) (node (node (lf 10403094675) (lf 9150404801462079504412) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 9371909859828724056118) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708973774) (lf 7969885227341442498568) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375473)) (node (node (lf 53328528777233) (lf 9150638988642703196188) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1053958868151468096) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7969741119849947774998) (lf 58830516477995) (lf 58830516477995)) (lf 100066027552796)) (node (node (lf 3288670247) (lf 9371765739143089799212) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 210015244632158) (lf 7969876236634862157862) (lf 210015244632158) (lf 210015244632158)) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 15301640256) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 8855392013067104190508) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192777) (lf 8486484175180238897236) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 253969) (lf 6641584557038233780252) (lf 253969) (lf 253969)) (node (lf 132503030800529) (lf 9150639001836842729524) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867454570708) (lf 9150639029324633423974) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 1053928081825726492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956063) (lf 954865381221597242) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (lf 3359103)) (node (node (lf 29140078370853) (lf 9150404808059149271080) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1144040757645852736) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 7231979445490303877146) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 119860458373196) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 8855256909476329340980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 9150666041026793046100) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326231) (lf 8781560010671462629438) (lf 3326231) (lf 3326231))) (node (node (lf 1695919) (lf 7822194192156302082076) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 1026920777310011446) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 7305586267904576503816) (lf 745549) (lf 745549)) (lf 3424599)) (node (node (lf 981886983818403978) (lf 9150503880653881835548) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4362477601) (lf 8043744288718243676218) (lf 4362477601) (lf 4362477601)) (node (lf 1612349146650951718) (lf 7969786150348663422988) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 1105992)) (node (node (lf 125905424130181) (lf 8633995053186144632872) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206509461699) (lf 1008923970718318664) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 7969885240535582031904) (lf 62129856716849) (lf 62129856716849)) (lf 119858310889516))) (node (node (node (lf 1237127) (lf 123159664394326) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1116991671687970868) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 9372062999808240975958) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162411) (lf 8781623065464292442182) (lf 3162411) (lf 3162411))) (node (node (lf 10805715081) (lf 9371756723147742019612) (lf 10805715081) (lf 10805715081)) (node (lf 8120623157) (lf 8265096208204882935862) (lf 8120623157) (lf 8120623157)) (node (lf 69825364451359) (lf 7674638242969750470664) (lf 69825364451359) (lf 69825364451359)) (lf 3424615)) (node (node (lf 10805813389) (lf 9150566931048665137180) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289283) (lf 139646433034304) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712081637) (lf 7010483405318030360596) (lf 16712081637) (lf 16712081637)) (lf 1035926879402246196)) (node (node (lf 127005338443943) (lf 9150620980841263448104) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 1144040757645852744) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089191) (lf 7969930278730879074340) (lf 2089191) (lf 2089191)) (lf 126455917625396))) (node (node (node (lf 614411) (lf 136354475212896) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9371900851529957670964) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 9150621011627589025888) (lf 53332287348821) (lf 53332287348821)) (lf 3277113)) (node (node (lf 46732801187861) (lf 7527109337371195686940) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325083) (lf 8486511180285328752694) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530088654) (lf 8191327221019652587528) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 774711499179786280) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 1035945568885194816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 8191147084731138834454) (lf 131407411765419) (lf 131407411765419)) (lf 112160655638556)) (node (node (lf 26940786647049) (lf 954857684640202796) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8412697194487219961932) (lf 7449862223) (lf 7449862223)) (node (lf 17114718431) (lf 7305703380186586021930) (lf 17114718431) (lf 17114718431)) (lf 131953610063926))))) (node (node (node (node (node (lf 548869) (lf 117660227125306) (lf 548869) (lf 548869)) (node (lf 11342766245) (lf 963864884029227052) (lf 11342766245) (lf 11342766245)) (node (lf 13893198023) (lf 9371954907919625748556) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 8191210146121038413866) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 136354743648356) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 9371909858729212428340) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 9150666047623862812768) (lf 66526426882121) (lf 66526426882121)) (lf 3244351)) (node (node (lf 117110136283269) (lf 8412553052910864777244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1532077) (lf 8855464076158700388406) (lf 1532077) (lf 1532077)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617)) (lf 3506547)) (node (node (lf 123156108116112) (lf 6715425583125804515368) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035941177349128326) (lf 1117012562409111616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857655943338) (lf 8781505945485701529622) (lf 130857655943338) (lf 130857655943338)) (lf 126454307012636))) (node (node (node (lf 1597579) (lf 17046683712) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 8412724198492798189612) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573325) (lf 8855446078252865290324) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 8191327243009885143088) (lf 3211535) (lf 3211535))) (node (node (lf 647199) (lf 8043537106642709839900) (lf 647199) (lf 647199)) (node (lf 1080961229026295952) (lf 8412553067204515938358) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376087627) (lf 9372063014101892137072) (lf 6376087627) (lf 6376087627)) (lf 3162443)) (node (node (lf 117659959222406) (lf 963856087936204828) (lf 117659959222406) (lf 117659959222406)) (node (lf 96114251527134608588390430) (lf 981886979388538938) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 6493974566855176880140) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506559)) (node (node (lf 88255274414894044227608610) (lf 9371783751342576058408) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99739700883462732043010058) (lf 981896874993221704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090799) (lf 8191327230915257237530) (lf 132507192090799) (lf 132507192090799)) (lf 126455112319016))) (node (node (node (lf 10000375941) (lf 136353133035596) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 8264979113515059462196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973385285) (lf 8855419057754612645974) (lf 5973385285) (lf 5973385285)) (node (lf 3244321) (lf 8781623061066245931070) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 810733699129049116) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 1144014369366474806) (lf 3691307031) (lf 3691307031)) (node (lf 696397) (lf 6272631650169745866760) (lf 696397) (lf 696397)) (lf 3318163)) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 9371927876426256826426) (lf 5033746499) (lf 5033746499)) (node (lf 1892551) (lf 8191210129628363997196) (lf 1892551) (lf 1892551)) (lf 16644104312)) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 1035947767908483144) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194289) (lf 7969741127546529169444) (lf 16175194289) (lf 16175194289)) (lf 139649520484396))) (node (node (node (lf 79791760605864921497911300) (lf 136353804124246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 7822338320538517733428) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 9150593986731289870426) (lf 122610110881991) (lf 122610110881991)) (lf 3375405)) (node (node (lf 14027202705) (lf 7896026204447548293148) (lf 14027202705) (lf 14027202705)) (node (lf 8120705077) (lf 9150539923744552026166) (lf 8120705077) (lf 8120705077)) (node (lf 105785658223678075989245982) (lf 7969849198544423469064) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457387)) (node (node (lf 2080595991) (lf 8855446047466539712540) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 1117004865827602496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664420122792) (lf 7969849205141493235732) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 1144031961552699403)) (node (node (lf 8486322021408760414342) (lf 7822230229749414133804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362968211596) (lf 1144046255204073544) (lf 114362968211596) (lf 114362968211596)) (node (lf 1761463) (lf 7969786164642314584102) (lf 1761463) (lf 1761463)) (lf 102266795671606)))) (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 9150503889449974857772) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 9372062994310682837068) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 7231979457584931782704) (lf 3350935) (lf 3350935))) (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 8486511179185817124916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 8855473108646722584676) (lf 66526963769417) (lf 66526963769417)) (lf 3408193)) (node (node (lf 7822230220957683957892) (lf 918820090991345692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1417373) (lf 9371981917422762115126) (lf 1417373) (lf 1417373)) (node (lf 123709622460577) (lf 7010429357724455305228) (lf 123709622460577) (lf 123709622460577)) (lf 3408249)) (node (node (lf 2885984291) (lf 9150395800859894513704) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1053965465221333056) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 7969885235038023893014) (lf 62129856929871) (lf 62129856929871)) (lf 94569274638376))) (node (node (node (lf 7158066364012550996100) (lf 14630469704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 7822239241346715402292) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085556881) (lf 8634112170965712289876) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 8191237178713918963774) (lf 3326223) (lf 3326223))) (node (node (lf 1187975) (lf 8633832917002489233436) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 14899962058) (lf 6051162634893771505672) (lf 14899962058) (lf 14899962058)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 1144000075715379228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796044470) (lf 8486421110491804434490) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369535652) (lf 7969714092754625363980) (lf 15369535652) (lf 15369535652)) (lf 11275427880)) (node (node (lf 99517145063587) (lf 1116985074618204200) (lf 99517145063587) (lf 99517145063587)) (node (lf 113813212455107) (lf 1144026463994478664) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762366017742) (lf 7231979448788838760480) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 139649252048936))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 963869282075672628) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497259668) (lf 8855446079352376918102) (lf 14497259668) (lf 14497259668)) (node (lf 3309861) (lf 8781541999571487998020) (lf 3309861) (lf 3309861))) (node (node (lf 3288604689) (lf 7896017197248293535772) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 7822338321638029361206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 3391845)) (node (node (lf 88521223397525) (lf 9150539909450900865052) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 9371981919621785370682) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 8191327223218675843084) (lf 131407143297191) (lf 131407143297191)) (lf 1035920282332479528)) (node (node (lf 88859811120682653817520134) (lf 8265123222106065813544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 1053965465221333064) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091)) (lf 12080185396))) (node (node (node (lf 79174032212100) (lf 128657491050586) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 8043735278220454035508) (lf 11879702699) (lf 11879702699)) (node (lf 119311441649815) (lf 9371981937213971415130) (lf 119311441649815) (lf 119311441649815)) (lf 3211569)) (node (node (lf 1812127763) (lf 8486322014807327686684) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 7674728314962298044424) (lf 123710025162959) (lf 123710025162959)) (lf 3285391)) (node (node (lf 6375596055) (lf 9150611967044938924060) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 1008922871206674496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549839528) (lf 7010501420816051503126) (lf 136355549839528) (lf 136355549839528)) (lf 92369446043676)) (node (node (lf 26940786663461) (lf 7822239236948668891180) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 8412670172889455689804) (lf 6376005711) (lf 6376005711)) (node (lf 2040025) (lf 7969849215037097885734) (lf 2040025) (lf 2040025)) (lf 116560447045686)))) (node (node (node (node (lf 1138821) (lf 14362001472) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 8265096202707324796972) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 9150548947436481200212) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 8781505959779352690736) (lf 3227913) (lf 3227913))) (node (node (lf 7526974222789667537028) (lf 139654083887216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491159056) (lf 9371954894725486215220) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930389) (lf 9150666049822886068324) (lf 136904298930389) (lf 136904298930389)) (lf 3227973)) (node (node (lf 10256777031044682629126) (lf 1008892084880932892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 9372062982216054931510) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 7674512144379207122956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3187075)) (node (node (lf 11476983971) (lf 819747495990444072) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1117018059967332416) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 7231844337501482516506) (lf 69826438324303) (lf 69826438324303)) (lf 11274813480))) (node (node (node (lf 2483101701) (lf 16643981384) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 8412535051706494795828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322190992) (lf 8855491114249139077204) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227927) (lf 8191246185913173721150) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 774704902110019612) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 963870381587300406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489179290) (lf 7969624018563054534664) (lf 122060489179290) (lf 122060489179290)) (lf 3342673)) (node (node (lf 120409073868947) (lf 8412634117704157593628) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592305) (lf 8855392020763685584954) (lf 4362592305) (lf 4362592305)) (node (lf 1612349146651181126) (lf 7010555458514021908492) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 12214951990)) (node (node (lf 125905692598437) (lf 7822338313941447966760) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243971) (lf 1117009263874179144) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762097385646) (lf 8191210140623480274976) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 11543314476))) (node (node (node (lf 319495) (lf 136353669906516) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1035926877187342388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 9371981935014948159574) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260711) (lf 7969930297422576746566) (lf 3260711) (lf 3260711))) (node (node (lf 10805715085) (lf 8486313007608072929308) (lf 10805715085) (lf 10805715085)) (node (lf 104465886920854) (lf 9150503894947532996662) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825498701911) (lf 7969759126551875895304) (lf 69825498701911) (lf 69825498701911)) (lf 3539301)) (node (node (lf 10537361549) (lf 8412697168098940895260) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 119852807815232) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 7305604288900155785236) (lf 16712081639) (lf 16712081639)) (lf 1144006673389568040)) (node (node (lf 100616656707747) (lf 9371954888128416448552) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082885) (lf 1144039658134208584) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040039) (lf 8191210142822503530532) (lf 2040039) (lf 2040039)) (lf 119858847760436))) (node (node (node (lf 106507) (lf 126458870415456) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8634031088580233429044) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 9371972933313251541088) (lf 14430036119) (lf 14430036119)) (lf 3391797)) (node (node (lf 10403111059) (lf 9371765730346996776988) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 8265123229802647207990) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621479638) (lf 8191246156226359771144) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408241)) (node (node (lf 53330676293661) (lf 9372062967922403770396) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 1080980466318344256) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 7305676347593705472022) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102265050841116)) (node (node (lf 26940786663433) (lf 837764092986343468) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 9371900864724097204300) (lf 7449731147) (lf 7449731147)) (node (lf 210015244632126) (lf 7969885243834116915238) (lf 210015244632126) (lf 210015244632126)) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 15435874368) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 9150566961834990714964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149))) (node (node (lf 385041) (lf 6715371533333206204444) (lf 385041) (lf 385041)) (node (lf 797232803100295312) (lf 9372062981116543303732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136354006221012) (lf 9150666050922397696102) (lf 136354006221012) (lf 136354006221012)) (lf 3260743)) (node (node (lf 118209782145171) (lf 1116978477548437532) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 1008908577555349562) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 7010456379322219577356) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 55528357437477) (lf 9371765736944066543656) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 1117021358502264896) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361574202983892762670) (lf 7674701303260138422298) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 117659019165736))) (node (node (node (lf 9463472261) (lf 123158993305676) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 9150404814656219037748) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 9372026969911710318676) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 7969930293024530235454) (lf 3195163) (lf 3195163))) (node (node (lf 927837190414745734) (lf 8043555121041219354652) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228309043) (lf 1035927976698970166) (lf 4228309043) (lf 4228309043)) (node (lf 745501) (lf 5903651732698609958920) (lf 745501) (lf 745501)) (lf 3490135)) (node (node (lf 8043618171440365453450) (lf 9371864809538799108124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 9371909862027747311674) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208364209366475784230) (lf 7231979437793722482700) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 14630871130)) (node (node (lf 125906229436549) (lf 9150503887250951602216) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314800843) (lf 1053959967663112264) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713616) (lf 7969930276531855818784) (lf 202317723713616) (lf 202317723713616)) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 125358687682646) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1144013269854847028) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 8412724223781565628506) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 8781650087062056714310) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 6863008536317934354460) (lf 11879456905) (lf 11879456905)) (node (lf 4362526761) (lf 8412670160794827784246) (lf 4362526761) (lf 4362526761)) (node (lf 69825364418639) (lf 7969786148149640167432) (lf 69825364418639) (lf 69825364418639)) (lf 3457383)) (node (node (lf 2214846491) (lf 9371927859933582409756) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 954875276826345536) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175112361) (lf 7231844334202947633172) (lf 16175112361) (lf 16175112361)) (lf 1080963975187660854)) (node (node (lf 127005875314855) (lf 8855491090059883266088) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260804) (lf 1080992560946430024) (lf 114362968260804) (lf 114362968260804)) (node (lf 2089175) (lf 8191327236412815376420) (lf 2089175) (lf 2089175)) (lf 128654940913716))) (node (node (node (lf 1155211) (lf 139653010145376) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8265105214304626065460) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 9371981940512506298464) (lf 48934106603593) (lf 48934106603593)) (lf 3359035)) (node (node (lf 117108525670547) (lf 7822257242551085383708) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550758555) (lf 8634085132875273601078) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 8781623031379431981064) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 123705863938193) (lf 774711499716657192) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 1144031961552699456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973834954) (lf 7231979443291280621590) (lf 15973834954) (lf 15973834954)) (lf 116558702215196)) (node (node (lf 2751766537) (lf 1008900880973955116) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 8486484170782192386124) (lf 14027448523) (lf 14027448523)) (node (lf 17114718399) (lf 7969786166841337839658) (lf 17114718399) (lf 17114718399)) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p28606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49e02e812680eb016c03a409780fe025a04ac07f0129026603f8098824b0174092412380ba048a09dc081027504e60408138827f020409f438980c20e221c5c06107150e1603083849d430d3c7504f9b81c23a327ccc0451d31399602f8e649f2f0a04796465d8cba088a7a0cf4100c53b9602e8ee48cd31bf4334425581ae01fc12a8094824301740904f0184be033c19d828e8cbf3c0432f4f9580863a627c9c01f00560e1a1c6c06107193e2e0fb8f8a9f233bec3434f8f896a13e27c6c5a30c091a2e363868a9f17032c32c470b858e196232ac6550e161a1a357c68d0d5d3e2620283e29f0f00ac1b84f858102237a7c0c02b00320dba77cc0df00d9083e021820e9dcf3b9c11248f9808a39da315c0571df102ae31580aa91bf039c31bc403017d18a646f831b11f101c610a807080df02fc00b806e8c4b014c05580530c4a18a438b870b0c2618dc0318f8102293e0e2de84209f0307b415e81e29eff01ec78f4f7d8d32184a7b3c0531ecd3cd602f8f348c8f191c0be4f7b868e3d62765cecb01553b4e1318ed29ef3039c7ba4f778d361aa638c86a89eeb020c13780be878f02141e34ef98586074a4f1c5f309cd277e0558ef9022d1a7605586250c521c5c38586130d3a01940038378879702141e549db93b6277c2ca89e2965f16545974f7380be09c405f4f7189fe10927b7c2cb0cb13db61658f1e9ed7162c5f14f5f9ebe0f2a7b4c4ff09c93d9e0fb82971d5a3b4a7b1c3eb00a60d1c7b14f6580a63d8e1cb837a9ebb3d740554f618d6210827afc021017d3b6e76d80aa9ebb18a430b80668c5f18bc0554f5b80a6045a7acc5730759182e029860a9eaf1894055471b9daa0732380c71b0e02174a4c9c31913253d562e582a69ea7014c0f9803700c53d4630b86709d9b3b340354f4f819207dc12e86589e9b14142124ee38b760a9a32cc0531e061b1c32c81cb001e00147714f0380a6186c31d8f029d973b2c0e84f4b8be60c9a344c6ef0d113d262e582a29e8f08ec14f46419df61902331c6c70cc53d1602e846b02451a5e38586968d471a343514f438b8e0a9a313c62701553d06790817884430bcc1104ec780be3b1a79fc07b04413cf639086818e361a0279dc053019205840bc81150c8f3bec3234f3980b6010406f80709e6f198c36386229e6b152c1c5460d8c1a1ada799c27103c53b1e1388ec68e231c4c388462d8c5a02aa755c6bf0d961c9a35cc71b0d71197632e8eab051d3cc626b85f89e5f00fc06a8e9682b3035c0ac471d8e3e1c742fc4f2d880a02fa795c04100e5183e06a860e9dcf02ac773865e9e531c5c32e4eb180863ac2793c1910a6a074a792c0ab1d963b4a791c70b0ca93c8632386178e16185a78fc05501563be408e4f1d8cda0a5a33fc71f0cfd3c6e072850f03113c6632f8f0105253c5e76782929e1b39ac3664edd8ba63b743664ef78e32197a765cef70ca9194602b8f0c8c1f01fc01f80948c1b02ac307862e8c13194432c86090c1a184c3508eca9e2b18a4055460b8156189431486090c16184c34e8ecb9d96019a789c70b0d393c4632c86c70d413c3e20484fc9e1b06440e64f0b868e117c1bf4f098066030c7784f0780823a62782c0550196080405586250c52182430586130c6e3c0e031800302293a360218e8c8c3f022c147861f1e031c643374eff810a0ffc05f4efd9df202aa77acef501553bee38586369df318dc77bc70b0c513bd63158ea7022919d630686749d97001c1bd415980fe056476546338e2e18ca779c055006e0324778c0631d9b02ac76686128c871bbc3214edf9dbe1942777c16702293bb619e828e9dd71c5c328406d80b601b231fc7190c7d1a6638b86989dd302ac31f8ee78e32189a76dcedb0c5904f6040813c9dcb03cc09046398c721bbc32b4ee3822a018c770c6331dbf1c5c3094edd8e3e1bfa74fc0851d3d3b6e0e58ed98c1a196276bc7210dc71c6c3714ed58cb202ac306862c9da706440e54ed1851e3b3e055866d1d9b1c5c3124ecb808e0252764c05f04fa3b1e0c981e280e7016c03946fb80be09f40c981e48c23184437d4ec58bee39b673685ec9cf7011473d4ec388260f7a0a0c08102813b0620685108cef1c6c33b4ebf8ac60a7a75ec37708c11c0e38185d29d77038c14f46bb8e3e1aea33cc7130cf13ae613c82309d6f0ee41ef443d8bea16fc38e871f0de910d621a80b308793ad600c802b06d509360ca824d04613ace23980f89d63016c10980729d070d3c7414eaf810a101c1a783ca9d5b1944755c7170cd91a1638b8684830702cc0c1454780c2151a754c69f1d4f1bbc31c45478a8e0e1a752c0b7017600ba751c5e308f2018420383869d43018420383849d3f10241e54e9d81ba060274dc411017d108e1f584229d33037474bc05b00dd3a56079810a9d271434748c40308753a3e2eb8568841f016c06f820f00e13a3602d821300e13a2e07182a49d131754743c5dd0ac93a1613a85b69d07021420383c29d0311e42f18e7e9ceb02141a68e749cff100473ec06106960e1a73dc05b01c201c273cc50d080613e273bc05b01c201ba73ac3d707fe0f0a739c401070939c60cb82308d9f1c6c3674e6f8a9e3992736c70d1cd71c7c38e4e698512170a733c2af062a0bd2732c19704ee07aa565c485090e2b2a731c419083a30121d1c3770745) (q (ReplayFast.packedGroup 6 0x365284dcda11b6a051c6a24d53810a020425a4d1f9aa6052c68f5099828a051c6875097829234ba84ac277032e0792849cee102294246138819304060792847c07b04b618b2846c193040e07927bbc3f3068e0dfc7bb83aca117142c27d401580ae063400a508987ee0d1c29a837ea10f14d41be508581de277a841cdaf028e3672840c07d07ea1b2a83fc26902e23c5283ec0c5019e32b20d2c1f3031a069283dc50109c941e61808138a0ef038c05f5075881e0e2a839c5cb080210e2838c26f049241be0ca82308e3b1c74386506d8a3a14a21e8c3d1079e3442835c5c120d3184438a5001a0020de2833c0e501ae345a7bec3ed072e3df41be50658d1a1992831c5730b3541860418279017d417e2c08eae81db03b40778d0293bf01544ef505d816602c430185b48cbf096c147865f1e7d416e12d818f047a088a82cc0bd0166415e0f2801b00d941562de8296a0a703dc092505188ce413e206838aa07f101c81f4efd82c23bf408d504d86020aa613c832c85430aa405882a0a097087c2c68e089aeb0b146ba50498a361492823c6d90d99044607a8138821b044400c810ca08b16342fb504384f60932820c497089d40fe1a78386a07b148c1b9c6d10dc90da61b4801d06e540ee1ab8522a0730ee47fa50378bd6159281ac5c50afd40ce1b18450a0630ee425a502f86c614ba816c42d0a3140ae1dc84aea05304d4258502784f20cc2812c35307bd408e38886e4a043100c21980bea03f14742bd501d84f20c0419a501b80ae1a847898ed91e2a002c0e6501980fa0fdc365501780fe035c05f501580320702809c53920231b7c318500f8096025a194c2f3065140361e383cb069a0f9a805c16720153f1e0728fc6a01705ac0b48d849a77033406180cb1a7540261bd8f7d9efa019a803c0e50c6d3aa602a845f0dfa3aa408e500584be0cec190500380720e4c1bd90019efa01922e4c2750b9210142d94fff81ee04827fec0f702713d261088f489ff70b1408a4ff98b8e0a927f1c0df008a3f8a7fbc52d06d93fd627484ae9fe703d40a781389fe312bc09e4f19847a063c78c4fef817a10e27f6c61300cd3b6e03c805704d205a476d4feb8d460de2773c07b04ca0bcc7734fe99dee08927f3c1f91da53f9620083869fc708540364fe186723bba7efc18d1ea63b7c0e54fdd881e0e1a7aac0e71ea93d961318f649fb710341c64fd98a1a06227ebc61d0d6e10927eac01700d93f4e187829e9fa3168c2c14f4f84c6064403d80571e2a18b479186631e9d3f3e0f6806c9f9b0b0c7694fcb80ba02fa7e4c0e303013f1e28681869f8b09cc46f4fc38b0a16d27e0c5a5017d3efe22981229f7b1a3432d4fbb81e604927cbc05d1f2d3ee602180729f6f048c01583849f6b048400c8e969f6310447d84fb386960e1274dc2811d353c862068473071505ee790817a9f63180c7cf4faf8b7615a27d6c47307093eae20084369f530d2c23383849f4f00b41b64fa38d9618bc30986a31f453e961d0806a9f47019c00383789f43117c08e4f618d963d827cfc2810b6d3e7601481c49ef7114c27a4f6786960e327b2c1911dd63ca47a7c1cb1e9e08927adc61700cd3c6612d8f1904453d660ae80949eaf180c14083328d871afc3614f4f857a3d36177832c9e83185c035465d80f608f40c7865c9e4f010c03646218116278c31040d580c63b8406a4f1181ba0104036461f84ba07bc062803b0486187a785cf231da50956024815d04a93bce2f381229d973c441bd49e38c2e018a312c05f0c49197612d865c8c3f01dc30f471b80ae1c6a38fc0571d951c660208e968e2f09747b3460980b21822389c1611de5088603d82208e130fbc7a6470780fa3d62382c07d1ef51c0e1fe89e28dff016479346fd87ea3c2a038c06100e11bce0b08f5a8de305847a746ef87da3d92033c05300cd018e029806280d3014c034406580a60192035c05300d5072e02b81ca811b01dc046422380f6088a097c079025d04c603c813086f701641bd408b80ee022a1d4c07d07510de602c837886ff01641bf437d80b20df20e7c057039d074e02b81d2839b015c0e641d180ae074208ec0550239045e02a81168233015408c411b80aa046a08ac05502290e9e03e83a6875701f41d5422580f608921d6c07d07591ba638987028dbb1c4c36e46bd8e261af233dc7130cf51b4638986d08d971c5c7ab40158e2e0052353c7170dd11a5638b86a681e31a54078466b8d2a19aa35fc6cb0d7d1a9636586a48dcf1bf437346df8dfa1b7a369c6fd0da5181e38f86068dc31c7c37046d98e3e1b62346c68d0de51b2634686c88d6f1a3435b46c78d8e1bc2327c6c70c9d1b1637786c48d831bbc360467d8dde19f2324c6ef0c91193638c864c8ba71c242e946c38e0e174a318c7050ba5181e37f85d2899b1b0c26640f18c6203c200ac60700293bbe06480531e8100d6029815f019607dc01a81451e813b4e02b8ed281ab03bc02a8eee807f035401f806c9e6b100479a4f3380be3cca75cc0831d710936041824c9ce701847394e9381ca3a4a1e1c0850785026e03f809a9cdf017c73741e380be078a1e2c08507890f2604283c883d7017c0f541e780be079a0f2c05f03c907a602f81e88473020c11c4231810608c2119c083046508d604182349ce3020c7384237810608da1c3c061070d) (ReplayFast.packedGroup 6 0x2efe240848d177d472e1a784070789472671f8e35071e38b28e3c2d915cd28fe16c88f4931f263c16f8a3ea38b0b9c63351c3850217328e0c3d70899454e8a9847890eb05dc43a51bf8b9a0a6c2b551bd87fe14428ddd0232159456e042802f0212456a8dcc1770f11310e26b8c42a36f00741a68451236b03d408451b39fe6144a8d8c2eb131546be1738814a35b0b9c16e8ab497130b9c5c451ab85ba2ae28d1c021234546a652691a785c228ba8cad19514a546961708a32a34702ec1e551a1881609ec11c802d0795467e245848d17a52e161738b84a33b122c2468bcea3371644762519981ee04ea8cbc2e716e546561708a34a2cf459c48e51938b2217d28c8d0490b8207bc29c518f986e1644617518d85ca0b644cf4bdb8b1a16545ed4c7b8b1a165463d4c318b1a1654618518b85ce30a2626c4db1899462616c8ae2a30f10b48065185881617328c1c58b18692f7e1bb853696970c645a54bd997b22f7a8b2c58d1d892c265cb82d916112c4658882e722c92c465cf82d91621460637387250bed45fe8b98b74a2fb0aac8bdc6e90dc945e62c885f693a70b944e9517785ce2e3a77ec0551df945d640b8377103d45ce1738c38a047408c2f6517185c223126aec19704ee08e26adcd5b066e35725e0c0b1047200a409c447d8912122c23e8bc0a2df122423e882ca2db296454e82e1147545ae2a885b8a2d31f8c3e682e10f91459e1738974a2cb0b74560516384f616d20bdc0c902f53fde0288ff69dcf05a4773514587264512875c0cd21d543a612f90e88e1707e43854d319a6e34c282ac0d320a941fe02b907ea0f70fbc83d4f7d819a3df2776c0cf1dd93aa60b78ea8865309941944f8b84ba3e2a38cc0e10e311c5e0658716811b00ec04650d382d6434a0d2c0370349421e1fd9086a0e7039c839516184e641da7a4c0e71e913fee0b68ffa84430994110470981a21c22383c3f70e0d1c161f987048e0705c438146ff84ce1bfa37ec0590df944d60289134a25f0fac897507d819641f2038c0df00e1447613c911c9ce309dc738515f8ab20e1a8aec3c522b70d3422851598a6a18228abc0b1016608cc01683c4a2ab104413d80be9f5310347d451538bce3b928a8c19f2091453e13881e88d3b1a74000800d2001444e13880d922253d6606b8f58a29b064c0f3472b83f21caa8a5c73905ce1cc28a4c2c72281451e0658608a28b0d0c01c81f9058e01a430986991dd60dec05481d09d8f080c763514381b60262780c23d1e014026205827b0afa16ca304d0090c1145060c681f1039544fe208860309f1432e0c890caa27b13c4258509785ce1f2a692cd25212e366a41ec84b0976131c41e484b909612fc3bf4f6b8bce17941c44bdd97b23dac5ee4bd98b2216345ec513b90220b9c3e746218066188289cc0a9014e072c31c811aa26f063413481ca9d2b010474a5135842209242969133832a070a736ce6d0be944c61a58e72a25f0d141e783a6a25b150c7ee512b84d20b0c38f462181861882894c0dd00e9449e06480629fc30cc42f0832c9187102425684f891570edc2bf489b913622ac45981a1118522ae0ce819f11a9226e44d88ab034622727e9c0e31fa606022d8c1631fc116be2d780bd0b6119063208130a24b012c04a5123808a3a5a890c0df21d9437629a90dca1ff063487f511f895a04ea88ec2fb0499446e0b080cf13bd446679f8663211d445e15e904c9a4b052c0a28d24a22b0d5c23f8e4ca227094c14f5111803e054c17e8138a21f02e4057824b0549443616586f082f705ec031408d84860232885c21f1ccd44262c88536a20f164418d85f6a20b032c0fb825d0d96277c309800300c5440e0c8871a8ca3098c3284fdf83e63f7a880c01106fd43fe0f790e6a1fb08fc1218cc6a1f732cc664824119a943e60bd8f52822f1a7c7898ea71e2a002408b50f78d52194a842c51b0a4536661348f6e9a5b34140b08d009a47348c6cc81491a59348e0a581451a4532fe319811499770ee42bf4cb9863217e2656c167210932ae6558cbb1952051c65c4cab995632b40a48cbe9957052c0a28caaa1eb068c29550f385be1caa804c013000a4022801c343200543c60f781f319bd43be0e9863902391b0e3618ebca1db085403a50eb8c321a7c1cb8379000e0192802c163200943a619b81f5052d439e12e871a8c1318240e650e584720c1c11950e388de048a870c34307220de286fc18d21bb09ac0e64f5b9eb61ad286dc04500e51a5e34b86aa9d4b3a941c350d98a96423286bc78b0ef20b9c3b950d5869a0f0a869c4ab026103be0b380ef0239434602a816f0c59433e06b81510129433605780ad069a013c0174e83895a3a0a865c26303a54326027836ca18f132457250c580ba048c01180bea187017c0f28025017d43063d980890ee942fe1ab90bd8a3a148a85dc3550a4542e6286850f09623fcc22750438b0a410c2bf50b787720f92113c2270b0142d62c690b38a3a42c681e8576a15f1b343708576a15b162c28f85769f0f00647c350ab8096026a854c6d10df137c61638df0a14f10642df50a59cd617da851c08501061612850c493089d34de120823d1a6d34c6698823f1b95427e042807f085a0f8a84ec51d0a49426637386829b2b021404084f1096d34a604280831fa1347e68f90991aba05246944d1f9a3e))) (q (q (ReplayFast.packedGroup 6 0x1a3e19f868f0d221b3c38885ed118242fc25d8bca953b12ec26488d094770c1c8f24a0985920c24475c4c911d50dce1648a09078e0dcc45bc307116d0dce1b98a25859212ec5458b8518e128261b982c912a9256e25c895a92ab12ec2608c6286e70dcc26482c9060e22f418488eb897613044aa437385921ba416488eb078e0c1c1b98a08878f0ffc1e34373874a1454288877108f602f40599185147612ec54e8a2518d60dcc2ca829f0ab231b254ec5ed0e1e1b3c1738a3f96ae42fc5c14a3b89762e2463a4a098592246e25d87d68ee30f2c3b8900c8dd30c1c37449138b2a17d2478c2e716c523ae16488cf097623ac2608b8091d713048e248db85ce2e02467c4bb09822a2245ecebf116e0f1e21683c6916f3afc1e385151d7e0f2c3b891869167035c04a4771803a3d62374cbed23c60f2a35ed0ff1a11111626b85f485931dc42f082fd0b120b2422285df239e17741d286e916e62d5435e8b6a8dd317742f082d9074a2b8456c8ac90d7b147c1bb85770dca1b7429b43738a3a068c2bb837321391116164877105fa16242ee83a514ee29d428f85770dca1b7453185df17be29b2164c771088a0b2435e85e10aba2c4235ec5e11476157445e42c98bbe0bf42c483090bc217741d282c90d7a1324489891b11c210fc28f8a9c8d7b0c242f084c90aba28fa29fc4c111d5118e36c870c8593177c17e8589061217842ee83a50992235c46288c9119e147c21f837708fe15dc37286bd0dba1ba423182c90a7d227638a86df0a6d111650487710612178418384c9088a23c446c444585fa162418485e1074a2274459851d0aee1b9436888db116e23840d182ab20da111437448db8a3a15dc37286d111b60b6445a48db83464272459c8ed05b2246244ec5dd074a235445988d70a3a15dc37287110da2454444e84c111a610b4288847b0bda158c46d4a9d855645ec2bb42fd8c0a0bf425848c185ce2c2245eca5905c22a723b8c771118222f418488cd122215748ec48bd91821dc418383a523ba30b41848951117a252c4a381a30a3a155c29291ef129130b63b888c1185a0c244884c2d8ee223048ee82e70612253a460ca090762050c61688c12315476e28f859517bd462e616855d231545ce2628c28985b1dc45048307074a47cc616917310b21ee442788530346427436685570dc24784428517393ce29dc53e8a7322e6067c2b1898aa2e7427436685570dc2478453a4c2d885a144423d83a5185a29344fe8b7103462dd484e86d30e2a17b45bc50af834614742e690af213930b68fc91fd22e6476c1738c2d0346427436686e123c230cc2ac82e5138d47f68fc89e714ee29cc53d85ed0e1e1b3c371909d23c2067c53a8559131547e653e82e7188147ce3b88307074a24748c5916b098a30946108a17034614742ab852523de308a8c5c771231613145b7518ba2d613148c551db85ce287a8b5c4c514e124762628c2a8ee328243b883090762230418484c923ee1dc42ae891d0612132426082e712d124765048771061213241d891f3118310b428a81810162038c8b585cc8ee313245048307123a230418483a50f0a1e2421685150a3a476c3b881a3213a1b3437085770b123f242e651db91b6237446491db0dca1b4485f51dba3c2155c46b48c18992230418484c112c9230648e84c9060e476c18483a523e223040d184c112d225ac28e85570a4a258c8f7c6cd0dc24782460c4c11181476e18484c112c1247626491db23de0b9c184891ca3df476c2648a09060e47bc8fc842d0a220c2423d8919116e068c8fdd1f5213947e68f784c9061247de2608916a3df0b9c8edc4c923b6132450491ef23e610b4288847b23ea42fc18488c8a3eb1b4c38a85eca3e70c248f8c4c111a547be18488d4a3cf10b428a51d5885a14428bec29d053202fa6ebd1d514bd2fae54b8595151d282650485e106122fac6eb88e512220b644664dd794122fac8be8dd6a39f2b8c16c8b74a2fb17848be8ab505ba0b6c5bc8563135545f62f084cb05b22b3a5f7c4cb17dd375e5f584cb14cd2fae50484c91bae2faa478c8f105b22472857c589215d375e2f083091ade131c16c88e29ba7131c49b4d6f898e243a5f5c309098e232a504c30723ca0c1c184917d141222f44668947034625448e5891105ce253c75f83c5005a00740e285d90962250417e85db1ade2392504c30723ca0c1c8be84cb17ee299c504830923962fbc0d191cf17ea46b475f83c5005a00740e285d909622fac17e85db159e35be829831b1ade375c22f8dd2a39f0b9c8d6517d8612131c26488cb23ca0c2426484c712760e9449b851d239e24f42ec8933087e176c2eb88e322fa479a8f6c41323d716242e651e98092026a8f3c93f23c224e275fc0b31d7d47965f691e307892fb6016801d17d9478e05e80b3230a157c14f51e18a3e16542bb51df81ce0a7a8e7c4c9098e473a8eec3091199476e18488d89d7f02f475f918497db0d34297855f038124d61b5852e926324d45f68931098625125f6c4c509962fb249ac4c70982132449a51c7929e132c5fa51ad96be132c48851a9a35229ec8e38b78a35346b48d451d985ce253a51fc2e7147d475e16c8b02a3ab165452b51d399062e3c1738a90a2ff45fc53b4ad785b22b5a8e8d171118d26261718988a39f0b9c487518587fe46128e6c1370961) (ReplayFast.packedGroup 6 0x2cc27e46e9980212ec3744c01983e131c6005169885e109c05f4af789762bda8b3c35d08a1456e028836d223300b40e150b1835e06e40174ad793560b844cc4a6b94d62d9a46dc8db1529294652882e7234929468d58a5094d72b5c53550a584b644627afd0a50de93b5e20983e298f702147af4c2998f630a464445fb8dae3b5c2fd4c4789a6135c62350af89822512836c4d309ae216a81ed1810dad28fe51f82d905ca1e4a36bc51d0af119ae33586d68d1f1304347502985b21fc2812c2d90fe5408e0d190489d8704d425a4ad985b22b62621cc431055312e62588309d7f02cc27d46938c221a4a740c3a5215931c617187e898db0e947614c51874a4092625c47f10b9310e2418848985b135c8c94c2b85121702614c58b18fd299e26184c114cd307620483c49833236483485ec9457006c016836a9313122c2468830930f261c1708988930f261c1758a2a980f06c42974bb99856123c5dc4c059dca3a025fad13b106d2fb626084bb170126764ce82d905b626ba174c2e705d20b744ca4beb85ce0ba43cb4bcb90fa20dc244885697130b943d6489b913645a25c1c40909f52c4620e87ce88fb2c4423e8a8b10ad2c465c48b8316212e266098c29090e2eca5c1c481091a2ef25abc43107c52c465e8847f18a12c2628f858b0af12b26250844c931f263c52e4a918fb212143ea4a8b890a123c4164a899062121c42e45038a0639042838db68a07140c2808db294ff36d471f85051c8928fe3f482db0f2d226e51f889b05b21ffa51fc89b104928ee20e8e68933b26741728ac493a71fd416c881a92b70d440174917869a0f1246cc5910b7d22de46d82dd0fe90f262078384878f43d48548e6885fb0ddc8844173869a0f22010c021078e008417e8173151612e4548417385fa05cc01089170612234c8bb85d1898a256a010c1730ba2008424b90410a2211348e088b7170500860b985d1239a40a417e8ac9004210b428a81810162038c2e68541147616e22e8d02905fa174446c84c5152117462e8902905fa1e242628b8f0ac6274a45bc3ff116e0f1251dc5e1162245b22e8c2fd2052474c2e884c522cd285e14c82168ba3131446c42fd8ba205cc48b82fc938b134c6214917a3460c244e283cb005a00ac58445d182e640a417e84b1236e17444e283c48ba305cc17e90290ba20d948e685ef11e3042422748dd834606844c14679960a0b645ca45d18bde113217ec2fd078e19e215bc5d1056d14a60d185288cf30c2433c82fd11a5236e8eb8b9291af011c06c809491ab136c2698c5091a7234c63384bf12d1234e25c84c512b9232628e903d23c119e6184867905fa0f1c46448d1817a0cca464c8c911a612fc54448c98972131446847718ee212e42618c0291370b9c16e87e88ee3301c25e8c688cf30bf433c8309078e0b9c36943c786120f1a369c9150972245a33cc14305fa19e41e3c307078d19e617e86788d23136c6254679897e131446d43c7878e145456487708a5319e436882b714ee14a217ec6d3147605cc17e86d3060e40a42a8836308a2232443e42fd8da605cc814869106c6114417e830711920b9c40d8551898a435a17ec363089a11ec2a8845120520e9418388c905fa131446b85ed0e1e1b8c8f08b57118d0bf654785ed0a3e1c3c37191e10aee2a5c2c482fc8d2305cc8e690290042226c34848c9885a14540ac83e68da71b4c81490d68da705cc3699029239a221c1d288c911aa131443e48d58a3a2e22464c021147d1b4e81486d311aa1de2369c1732052473418386d311920e9446a881d11ba10b428a81810f6a038c85748dd898a206c46ac30705ce1b4a464c0211137226c1738a17122d226e26584c511e11b4e0b991cd20521a4453f88d5118e23245e588dd17d61b4c247889a97d740a45e588dd08f6226a5e5c5e122e1226e46a851d074a17b4388870f11ae1b3c2928559113529fe0b99029239a1a442628bcb0fb51b4e0b991c10a2211341a9851d074a299485e86cd0da61b8438a85770b120bf45f585ed090e178c53f4bcb8a3a40a41d287d9171310b428a818101c6035c2e683e70b120d4c858469180421a425c2c44d089e2e0e1a690c896af0b8446e85e11189008656483c5005a0084584c01d22b52b2605983ff153b060428a4a7786a603ec2284a6f947e24f42618968947f132c2628c04944b285c5b184cb122d285e26184c5121d232e4658c07099625aa465c4c3098a24fa45ec6e50dba14e2348c69114d2132c46946918986131446542c980a20134228417382e60b2453b88bd0d222dd245ec173059245fa348c5db23110b26183869102e60b2418488bd1181285660e84bd17e128262ca918123c127161838ebe92ab2b6c25c8adc928b285425c8a16928706744e248c1918212e425f8944918330642628942916f0c1c5f6469182e620540b9869110ad1ba625e8bf48d230b9c0b98a7b149a1a440b986e88d2305cc53d8a7d05921a441e383a50a2211ec3888a7502e629342ac91b08e23408c8f046e98bc2469a348c17314e20b24347c4b914dd0dce8f08ed7122505ce0b982c90d1e0dcc4aa468f944a05ce1648a0906e61ba40b9437385920f1c45b4173859228241e38373060e14543b8840b0c0a144428a8309230a0c4c141847b02e6178454e868f0d2212ec5c346918bda1c3c36784bb147d)) (q (ReplayFast.packedGroup 6 0x206a931c44f24c3044425a525da4ba1f628d1c48d23453e9e00d8fa6a4bf011c04d525d85ce206a92dc3630899468e226884c9ea310448d14697a48207f47a8435b868a0ea434b835aa4b3013c2265257863e0abc17a51d781ea12c221ec5910879456621683de973b0b0c5ce4d97810609ec8eb4d638ef21e2c1708774973b09a40e84b23973a2c8c18f8abe9ac30fec8ac4d5f84f608e2695c4010715348628880e50a2505166908149028a34aa690cd210296365a6abcd571a25356668c8d59028e358a6aacd55028e357a6abcd61028e355a92acd111a12344c1fd818d06860e4476547658ae61d92311c64f0c45490601b9240a4a700dc032525183ee43aa927c029021149362d4924b845a1602924c40921a9491e2a281e4a48b129409d52438cea0a3a7a8cf51051d49060fe8062a47f19240be523d88b620b291dc3ff122d48e61d284aea46f04e4919c01924650bde15782f69d9f09847678f8a8cbf063c11e865ea46b3434683865d1a1548ce015836ca46323a425e88e28c8f05843238114a3430b1c8d04a7f8fb21f5426b87e48a07140c53f522f803201ca916c19704ee078a915c271054d48a607b8122a44f03740c45225880e0d3c1c65223a0360dec910c00d00261c6a3c6c82710fe05dc3c6521f869a307290ec3fd0b3d486e27684b0a37b09fc0f44a4b89d646f42574a2d94962acc1738a2c94970b8416e8a4aa4330fac21041c580a2071290bc4090785281e50387c4a42b10641aa90a98b7e42a42915011a02214da8ddc6df0e4931b663691baa427106446c5211a2f23c34824520f83da48362f5856ca28f014469a4ac789e212ba520c25d228d26464c88a4105b60b945634a4194be0b7c520415182a204e400f90169f07034c7c14f5d80a63d72905c54b1cf907060e083051d7148260c981e29fcf0b1c7f3463781c2016c31b5207810609dc05f520587e60d1c1bc52038afe08d2900c0f7223d3e860b78fa0a2c715f48b151ff8b4616028fec0cb00cd030e061803301a947e61708734a3e70fec0c68ecaa3df15c42d951a1858a37aa6b8c06100be01746c38d710a6a36028c8c0b900be017418282d70bc20cc27f6d0470a75005601b80151fd9415628d87210e461c9436786dd0c2246427c5c26120a90ca60b4832891d70b1c7c548c191d62302062c57d23410236062808ca3cb03cc0914ef580aa3bd27fcc2751ff143e606490f8822f015408b51e3858644da765c5351d9643728eec39d00720192875c6570c32018c00281cca00343ac1cb8ea70de600440019000995b01e465651d9809e3ad408551d781ca3cb219fc289067d468e13a9076a33b13b428a4bb5977e13a48ce8bb5091e309238ec71d0bd9465605880b30b69385681f8fe507bd37e62af8df88e670b9c3994ddf9c2a384c19e8db4916f22dc8ca491b9bbe0b9c48d87d29bbf205425d881898cf0c643f34b319baa377c6f048d591aa2cc46334b17962e2e8a6fcc30d17132e245f5cdf917d6468a8c2cc710f2d387e2d391cd0b99091610f82449bff13a46e481530a25372627484b09b4b40548c24d3d86c2114249ac52f009e24d269ac0851c3d24d66d28934939313044e44d339a6637fc69e82411b9d34ce699823d048634d2699cd33047e37224f5c31b063227aa6efc5f31bbd27fe4fe84c113fd474e20184faa39f04cc2585015817a40528e6c26f04ea16028e2c26f046147068d88273053d4056059829e9de7065411b4ebd8052405270fc34d005d36961a6852e9ad302f411840359b7637d46788e1d1ad200d46d24e1b8ae6088a705c23d13f537e65f587cc97072e0c25a4cdd850216e25a8c40d070d2c5e5a88315162d2e4e2bf8585032a46aa5bcc3b507bd1c5e67e8e0b1c4e1c5c6fc4ac585d61eba557cef305ad2a8666e8e1b0726387a545caaf158926c618c8aa0934f2a2c5bc499f8dc215e24cac99f134e0c544d849939d7a264c4ca4a8b89822e4a544ca8b151146de7098dd5047a38128d8c0b1066146ae2c285a70461467e2e69105816202cc2dc4f3d880610da75ec31b063e26826ebc27f03c9122e415848b1061312602b9104958b2c9418f8ac49663135c62442f9863217e479e82f894b3375c52c4b2f965e2cc25b5cb6b10492fa622084db1d792ee65f4919f1771469e3f584870fe14696413889905ce1f925f4cbe918821224645516f9d2e085a836c7d709b61f5270ac337067236aa407c315101d2176836886b09b62172621d16f188521ce43984d110d136b66d68337067a36da6d6ce15067236b234ec0590d392e263f18b891049468e1758790a31b20943ffc7ff05be1eb28c5c2e105d61e4a8c4cb1d063e2ad2557c31b06322aba33dc67b0e45460651f8790a01b02cc0c44c1585ca209a4c8c991231a26c24cec1911dcd263e18c9178930f0ba44ce898e85d30ba44c34b6b96d6120440b49e585ce279256cd18110ad0ebe1f1900d075e3a7a536c7b9091a1eda424c48d1091284e56c8a6c940f284c2468481140d284e509848714092efe5df8bb5090e30525b5cb55090e2daa608cc11091a12045dd4c119822121c5d8518788fe1f528c0c83708fe219a8bfc51d217545ee2f5889aa2ef21c425e8846a2e30d2c1c4516d8a3a15da63dc40b18f541ae2c6906b0bd92f7e2c58bde8cd72dec53e82d915d1091e33582469803) (ReplayFast.packedGroup 6 0x16f484a82931fab08f46854d5d87d2034c7b18d15081634742de831d863a109231bc1251a01027e0fd86371a123f548708259013e0294054825b04be098408d8d0b1a1e347475381970c32490465490c51a2e0e54902837d1a2a14c42be840b03d633741958d5c9fab1a7c3518ea70c3a3f5408c811b1a0a000c04e806320ae32a2870c6371a12438465480cb0732490430986330232046c00880a706f1438687083ed072a034c1bc800d1dfa415c68250e19a2e43141fd83f91a3a346c13f91a2a18b4384688820d1cf518de12e82c7218a06348a08d1d2272195c32d8eeb1d4e1a8c30980ef1faa046408d8d031a0a0044001809d02da05bc040837900c6343c68d866f19520a0431b8d16a0af010c68e80dd04fe1514106905680872ff40218d0ca2030bbc19a50c584c20fec9378535058e074432b865b1d4e1a8c880811897fb0854894404381ba448c6888343008639dc03686651a2d010e06e91231a222ff40218d07218a34241068074a18b07bc59185350d423b6486f4cd5a24234325fec0dd08a62ff46808cd522460d0c6884cd581ba048c00c8e7700da345c33282151a192f2e1a383f3240a0dec5d58d1d0a6a342410691289757114c5d58bfd179634025fec45308b6117c68c8d1b1f32142c228849a979703740919229024e431400c8d03057a09d4140827b04fe39dc0368d0d1a1e342c6848d1703da034c0c88eda9757114c2088d1b08be340409180191d311a9e06680668cdf0e5c1c78ca91f323442332cbab17fa32a226cc23d03de0a4a18ec39707f61bbc7b1837d1796345426c86a71a350a562b9825b00f6416c11e86651dee1a34337862719aa0c7414a506584ce088c8328598a4eb0d146928d10a20701ec88150eb82ca058c0b08d1b1a1e3404201850908d6180427d4179a1d6192438581791a02050c80782c31a1e49cc03d80791a16340c07b9078a4e71b2c38d8613000a449a938c07b00fa342c68a83ff20c1403e0e8871f1dd60004807526f83de07dc6838ca924da3e6c68b526da4763ac4654523b81a609ac0fb9219872e3582900c3d724753f0e201805b01c2418414086031d3602142e28fc2a3470fcc1f68d151a2e021431b515f87ae344288ec4ad1d5d3fa612e871b21fe0644683911d1a153ef62cc83cd0ae20f12475c8eb1a013dbe7b78d008d670f343598d0f02d205b46818d01095a48047b0c0f70dd70c240a046b38812027405286031f62337419885bb0ae215f417784211a163fa435946a787da3ef437586a71e261ac41bd8f830682004c1a183cd1ec234427dec2610b7a034c1f685990b3a15c42f8915f06f63c4c35a842509fe230c7de515f86823a7c2568fbd9a0605a40b38d0f1a0209f416783329ec3102404282610b7a0fb49248c1d095a15c46818ff702d2057c0b38d071a1e34146808f611a1214d40f785991f7a07327b0c05d0b7a034c13e82cf017e0374654820117fa3c649168d0a9797003413085bd01a60fb402c862f1ec21adc5e5506383fa341a7b4cd0d17fb098406981ed072e358468485bd07da081c683803700ce187435b8f831797130c2124bab84c216f40f680d3041a084c6848d070a6a47cc86f838f1e4634443388f99052e0cf46824b99824e048423580191a320e541cc8d171cee32a25bfc20f169f07c46834b4d84da0fc41c2838708a611cc23785311a3634642f981710b3a41ec36286ec9697037474b801d08de34645a585471a220e0c20083e1079e345c1cd8baa9697101c2a34b238a6a0d0c1fd837e9643114c239915f1a3610ec1fe85f302e23da255ec2fb061e3ae24c4c98919e20e5c7284989871e0e4c67c448b9796122c4c4848f10992aa624791a2954f12fc5fe4a0396962e5a4fccb23169e0c5458749f796162e6418a8b4c93eb27d455e831f164127d618d8319154d27b6591831b06322aa24f5c9eb13da27dc18f8a0293d727ac4fa831513f1203e58b880f104d2c5e5bf880095172a2c58b4d6b95760c7c58f43d58a3614ea1e9c8470fa20b9c40943cf879e35ac1e98d16879f0f541e78d149eb7097c7ae4d27819a3d6c6934fd582c2116c08d4d9387da141c1ca84249ab30f3c69385730d661aa41d44d57857a1bfa693c3cf24313496022806c9a470d341b74cd584ce418a633c9df022e00441bc4b7f98ce1fa259fc31906362a9259dc4c1098a22924d8c31b13612ba65748b3b062a2dea502cb3f15ea0c545bf48b9940a132445c4cb386de0d341f14bf1803600b41b7499f8992132c5f8473b9a4a3562399c7330e75199e122821f133e199a657cd270292364a59acd231aad08fe59a823f195e08f4659423f847e09046644cc7815a3f52658c44b06dd2cd66588cc704863352482d03f1fca0f8a47fcb35120a130447f4b35898a132459a526b805649a609c84b498d32dbc262891098c747d485e4969929e13044b44b81898a13044a34b4197022d042628902970312fc25c8904951b257c2628c688da71b4c26284bf17010ec61d884eb095d17462e88965097e318a513c2e7102d274625684f4839f06340f981ce91bb2634546819f13d1067646e8a27033a27421ecc3d901b60ffc21c4edd9dba148a933ca6305ce2d52807c61300c50f761ee900e90ff07ac10b4873824200a40f5485d90ba21cc43f4ecf81a63b3a822d0451e1a4272932c7d905ca)))) (q (q (q (ReplayFast.packedGroup 6 0x345a211c0dd0846164e106806c8847083400d827d03ca152c2a28d13008634721a4c42300dd0c9e81f8d14852305b412f8337052232a4065870b04023424781868b0cea0c9c190828f052e17c4177823b0b7639c4685807b1e0a0fa42c98d1d04fe153c2db429182da037435e8e8d1d2e01d468d8d07003a0d24343829089ab150c68e434983da3c8c89b820d1a110a4612f8337064e17cc077d12d1a39034e06e8e8d1a0e07b48f18f230ce2196c35186570d8a1a243298ef7042a343419b82c304d2010c68e80d31a1609ec04180dd00b6365c68b8f5b017d034e0218d1d01ba3a34683823d20b60a4414785710b76027405080d3064e2eac68b85f1080a10ec74985af0b7e13fc68d85310dee13841bf86e3094e0d242bb406f81ba016c0778d1300863474140806e81df016c06e90611a163a346839129042a3434131818d03da071c64181cb0ca63bdc82d85710cae1b146568d1d0ae63454042903f1d4202fc2ad84891f323a8475784a508a640fc298834f1696114468080ef1a06447468d8ea302de128c27f84e08847108c684820d0a964162211c407080210341f4805b01ba32b468e842317fa3432211c26b01ba3a34683818d038e015c68a807d1a36345c0fa80d30b7a3e6468883d11906072c329865b1e461aa435b8f15225e13542114cad850244b42078027017d320e15e80dd1a120b1c7da8d0089e30bcc09843819a3a16f41f880d30a62096405e84530702340402a816d1772342413b8d0b211e1b1c2cc859d0ae617cc68a8d1b20be119c2784bb982da01541658b4d1e2a3c7c791800f03a52d36004800b21dd13662de80d304b209f413c8d091a1649b49378d070ca23ab426c438187022d325dac07b032243fc8738d0703da07dc7938ca889e30864244845308e613a46808531095a340c5da8d0d089e346412c80b109e2345c748855709152ed612c827104e634246878191059603ba278c0d3195903be0e9863901dd122668e80b107e20fec1fe83f71a2e344c68d8d1508ce34642c084671d5e113c27484f11d22155c5dc8597176a2f84641848918714a1674b8ca8a50716ec2de843b1a2d4a060b0816324fb34047b8c2cf1a1d3b7e0c7826303e607321e4c34f08e60f22389cedf00cd09960738d1724fe030406f8ca901c6341493e8d0900f602c47b88d13250207940f581ed0e260994929c2d11a1d3dc60718d0501be32a40b0807b00a6039c68b80c101660e5c800845f24a6114c68d86130c3a185c36586b71ef2099c6878d1d1f62180c2dd8f7109f54a0601680b3070d49fe1f583ed07de34546898d1b08e2489293ec16104c61c2a93dc1211a013d3612d823d1e9a3cfa31bc45308be18da6aec16f02d6357293cc27d0052179c2f181eaa4ef18cc93b82bd059e046c68052778a8a3992923c4731a35489e25a84fca3471c2c68451998ae208e28a4c45304d646647cd91491a0d466632b8ea7058e046a89cc00f03992d3e0f680e11e4e2d3a82ec54b20b20e1a195c05b01be02fa192c5f1057a0bbc1958d0f06720c92829c3970732345c2848d189fff050c09c4f7b8afa43927bcc07b04ca3c527b0c5712469364e12e82631a1a3de46854bcb880a180c28484fa8d7b142c913466580b20fac03e80d10cca0e3c1ca84e51a22346468d8fe31a1a3e7c3848f150d96189c7898f230d521af2384c16102be3404681846b24511996068834700b20fac03e805b224234347cf86650d561ad478a816302ca05840af8d0f1a36340468180f70e12364c7a28d188e1302041f585bb0b7a347474d905d0ae20eb42528f61233119961f583471e260dec298920508a6034402c807d1f3e199468d81650a0a117c36580ab1a021ac436287091ffe48a42dd85bd016202cc6818d1d0b6e12ac2f884e28ccb0fac1a38f1306f648142298f2300b619940b1816102be343c6808d030102414c15e82cf1a1214d40fa8ed31a3a342c3018e9b060246c2332c6651d62341a332cf9f00b201f41f580d10d9619b41a38f230cca0cf40fd89a88d7b0fac03e866d1d62341c35e8d13068e2f2c68291390cca13fc86d80751a2202cc1c7912f240a12947bd4bcb8cde2f2a35ed0510a62152c35e51399d62341c1f5807d0d6219b41a3866521b634441e8838f083d19967cf81ed041a19946848d1d067a478c87f82971a1e14c42dd8fb089cb01f41c78d111fc634347cf866f1a0a03441f6805902ca18b43658ed909ca02cc8914f9f84b2096c12e82611a16342468e8197041a491a272c66f1a0a14140b2834700fa0e3c6888fe31a1a011406883ed00b219b40398eb103da08343328d071a1234740c6833d23c6097487382971a1e02ac29883770b763e7c36285f109c93d6e0f7818d04ba0fb402c80d3016610442058d1b1a2a01f47ad8d0502ca141436586b11ffe0e3c8918d10a1c30cf40be4fff87da107c89183d09eb701f41f680590cde2f2c3508f131db23c540e5816f02d60af46aecd011ffe340a439c66f00b2343406981fd006e019c30986991dd621cc684825d031a48ec0e58d1d057a10442058d1b1a2a4204902816f02d6114c68090531a0521ce3378d0d01a607f401b80670c3a1adc30d86750c261a641f48d5d0a62431468e84110816346c68a807d240a114c22f8d0110e648a41678d031a1e05a47ad50c59a1a07f406982611ed2) (ReplayFast.packedGroup 6 0x3c8c3448f150b2e0ca25e7c2d5179d3cb61058f689e3b0eb478bc2ef23312f3e0148bcf03d53bb61038d06979f178c0934bc984b22f3c68e802917923bb42a281ea9ddb2f3c68e8bc90a8a2f2412c802903ca082c686825f24a53b9e8468d069cf7082c0f24bcf84c234345e4825900522f3c10581e2979f09b468782d1179113961cb84e519512f26684826904c6343c68582fb1a1209a468782631a1609ac68e85ff204d18361358d1d080a364a2c9ce7b08e2346c2368d19032e00b400d83871a3a342c133807b1e4e02cc2038d150b0e15cc26e85931951137628083f100a60e845e785df1fea2f745f18bc9084a13743064e7b805a0e2270dc5731a15355e68280c11a1a058415e827f04020cf4781868b064a355c08a8ea70c32490468385452119355e0b080eb000603b47ff8eee841305b430b80551e4e3de468586130d32002400886cb04d2097c6848d0d041232a46ab820b2129382e262817c9aaf14c42a786ef1a25082610485452129331e0b680551e4e00040038003006e0454683863d1df6424435185310dde344c2a78d1d07e209b478a4bfd80ae064403d8f2703f20b0c76d8ed31a063c8c83f8f791a3605b468080f71e8a3e9468c4b9d84de3d225a7c1f723f925fe07390ec8ec709d47964709808632a468481f91a1214c40218ca907320fec3058b9d21be19446878d071a1609cc7a4460b8cb63bac351861306f6001c0344323872e3c9c133832302e205946878d0504e63f4c0f68d6104163422191c3971e4e0fec02c826700f61b2c30987090c1614d468490911a0e00dc19180668c1701ec13383fb0e120164793862d1db218bc35183970c162ff41be8d0108a60c8c6848d57024d1c2602c8f270c5e1a8c1cb853117fa0df468084530d63179409342a384ce386a111cf270a621ac465483970e123424138820b2122425486181e50546341c68584110812062c11d80371a3a345413385730446198430b81ff00cd1c263588ca90a620fb479380590a6a347420882750b663ec42b88d0f0e123dd405f8d0b010206447738d028e1309a402e8d0102da1c2a358c043042a341466386651a2a10247b9832b1a1209d429a8d1c87c301c468980431a0a100c07083e11a321c24284843b1f36172c6838d0d03f6010c68285cb1a1a033c2e28d1d04c20fec7cd8d070b76038402c805b0d6234249038d0b00f608f478b46b18b9634342e28d1d04c23e6c68380e10d610f86070840300e2344c02d8f9b1a0e0f8468682151fc6331c68880bf1ee60d0c1c882751a1234745a791f287c33e6c68380e1080601c468980431a0a033c7cf83e11cf607b41068d09067a1ac468e8fc30b8a343c21d816323c613fc91f86568d63010c682833d031a033c02d90dd0cae3c8c32486711dda0a5c685928320c213fc687816302f90f867cd8d0701c2100c0388d130086341402d8d1107220f8468a8085017e0cf40fd86b11a3a495410689a88d63010c682833d0506341c13d8d0b04ae382a283c11706f10f860388d131a220e447cf80431a0a033c1418f9b1a0e0384201805b03f60f84903820d1a16095c11e897e87c3344c1f9807d00b2010c6828d0924aa34747e18d0f02c63b548f14071a1ce007473b801d00e234347cf80431a0a033c1a78d1500fa0d2c688802b1a2e0f841e783eb1e3a3464283839b083e1d8c35886cb02c2340479084730bca049278ecf9f0086341406790510e12150c2a58d1d1a1216f402b86cb067a07d478e50e7881a151a82cced92195415e0218d051a0205848a4500988de3402793c0cd01a23c9a7fdc1f90c113ede1fc8d1307fa0fd47dacd1d1a2a0d3c8964f4984923d227ccc0cf01963c9e682804319513bb612d823d1dd93ab6065833704be1a5c190823b047a342c1778e709d230e2c6894d978a96079269dd0d91a0d32b601b8d0699070fec68e4bfd88be0df25d5c6130c663fea5a5c1171dfa01ec0068d0b06fe14c484a4b2184920a8a565cd0f1d8e343419d82c50fd11af67d98d1083c3078413e85dd06651a1e0368ca88cfb103c1c6442384ce347412d8d0d0a8a0992191d09103fe341a176c12f09960e9a037c1ed04fe104c106820b040e15146548d0d1a76341c01b82ed1a260e5c1f686a70c26186430d8f290d0a1a6434a86490cea01bc43984111a0a346c0b2833d0a0a05f2037cca91a76343413f85b70b6617c42b8905b1a16399480482bd1a2a0d1c90283ad094a01bc68082cf1a1e0cdc12f8323051e0bbc11d8e7080df114c686805f00de117c68c8d1b240e13d428580e885db00dc2a28413081e39f41768d110ae20e7435386131e521a5482d8d0b201234541e783eb068a0ea21a4c20b1a190bb613f840f0b65034e162818d03e209a40e586571e463a9c78a80090229027e1628d0080df116c04f404381a6344c021806f1a1d0a4613a8f4281a703740698d09041a417400e806c81a703740698d1d225a007474b40d381ba3a34683912903da0d2468791e31e4619c432b867d1d4e085468683370586071c7c58d1705da340414880d31a310bb606e8e8d1a0e44a40f683491a1e478c7918671042a343419b8f8b1a2e100432b86c51f6e3a5c00e8b2081a7343c089816d05ae0bb408d84591596143468d406fa0ae342406991288087010c68e84231a1244a410982151a0e343403784051eb6)) (q (ReplayFast.packedGroup 6 0x340c5e4802b003e008c04e816b02be05a468d8d051a1e3a6c021916104fa34746548d0d1a1207dc7d68d131ac248ec1cc8d171e363462067c4731ce502ae06780ab1a2600ac23b83848157047c68a81751a3a0bb4011801f019e02fc060812f1a1e2f3c684805701ee340c03c8bc901d600ac29a83fb08ea34140af80ab0c5a0ca438f901b0e36190c3638d1b0c560af4009857106fe167c26d85f1220204c208fc1751a3a0bb4011801f019e02fc0608bcf1a12015c07b8d0300f22f24075802907ee047c2f882fb1a2614d423a8d0502be02ac31683292206190c3638d1b1a16434c78b859e88eb03040219067065719bc6b08ca885f7033c0158385023e17c40ba8d1d07ee008c00f80cf017e03045e78d0900ae03dc68180791792114c7598d1b02d612ac05586c509cd047e0ba8d1d07ee008c00f80cf017e03040978d0f179e342402b80f71a0601e45e480eb0656344c17d811f1d660cd468d82ef02d63ba486942fb8656344c0ba8d1d07ee0e941768023003e033c05f80c1025e343c5e78d0901ee340c5e480eb00560e3429882fb244e346a195c1751a3a2f3c684853505da008c00f80cf017e03040978d0f179e342407b8d03179203ac1f982fb1a360ca40af8d050086419c337860919510ca603c871f24460af45cc42fb80ae01e40b5871f01560af4321833505de434a176c0cf00560bb42a38d1285db008c0678bcf1a1205d468e926f1a1a0cac1e44175825e343c2ff82d30665033e5e78d0900ae03dc6818079179203ac1f480cf065205d468982fb05d905d619481ed179e342406781751a160fa4059805701ee340c03c8bc9081a101c2078d1b1a2a34740b584ab0c5e1abc3839275079307e46544329979e342406781751a160fa40978d0f01ee340c1948d13081a101c2078d1b1a2a34740b585731e9d0ca61948d17179e342406781751a160fa402b80f71a0601e45e480eb07920bb668e84110816346c68a816b09560d1c055862f0c861abc17643c983220fa407b8d031792006486e85350cb6440c351816b0792346c1a3843188123452194c0cf02ea342c1f480b3025e343c5e78d0901ee340c5e4802308023e5c2018d131a3a346c29a816b2205033e5e78d0901ee340c79381831a2e3474200840307fe344c68d84b71a2a14d425580cf1952032c0648d0d1a0a3c6c68c83990e122f1a067cf271a2e010c68280cf12fe343217dd26f1a1a07e45bf8ca882eb0fa45e78d0901ee340c5e4817502d6057c68d8d050822103420180431a3a344c68b8ca90a6a19bc7fd417587d202cc0978d0f179e342402b80f71a0601e45e48019015618b478a862f0c863b643638f130d5e05d468e8329080e0ffc6898d170a6a0f2400990dd03da49bc68682fb0ae23b8c2cc42fb80520bec11c43c981661bbc942432981ee340c03c8bc907d22f3c68480570156190c31786af02ea347478a8f13016603ac00c80291a2a15fc11c82ef21a6346c20684031a26345c29a8f63250905d61f480eb0052103c208840b1a26346c68a84ab21a60d1c78e412f979e342402b80f71a0601e45e480eb005205a409781830652190c1e483e9081e1044205862f1a26346c68a86af0956434c1a382f302ea0eb21e4c12f0a82008c00f80bf0652190c097818301ee340c0b48bcf1a1203ac0158029086219cc1e48d150b2e439474f8d0b094a13c21e4c02b025e19cc1e48d13030603dc6818079179205a45e78d0900ae008c00f80bf086218bc35783290c8603ac014834708ea439468582f3095204c223ac571075a12942fe847509f919ce097818301ee340c03c8bc902d22f3c68480570056008c00f80bf086218bc35783290c8603ac0148d1b0ce6345425590d305e6342c8728571075a0d1c27146739a06165c315c4b10795165e02b85710afa267468544318862346c1fc84e39a2611dc33e44318792344c1f68d1708620fcc68a443189c610c42198c1d0b4611d427d43c988e619f2194c12f030603dc6818169179e342402b8079179200ac05583291a36165c1f683eb1a260f2468a4597805604bc07b8d0302d201e45e48bcf1a12015c0c180ab0046007c1f480bf0652346c33986570052345c83388df01c234146868ca9067607dc14b85bb225a344c1f98d1509c614c43288f7b1a15138e2fe85b686530fe48968d128307007c01180c11e4e02fc2028d16825f03dc6818169179e34245e480eb003e008c0148d1d0652030479380bf1a2e100420183ff1a26346c68a85350be612ac09786ed0d5a487438281758ae24394685412f9e4e345c2018d1b07fe345425580a10c861b1409784e3028613fc0ba81831a090ca668e80f71a0605a45e78d0900ae01e45e485970d1218b40558f151db21b14789832908a61ac4689853506fe004c31546b188a603dc6818169005611cc2378d1b1a3217cc83d8fe51a2d0ca607b8d0300f22f240b48bcf1a12015c344862d0d8e3b6401586b11a360ca429a83891a250ca62f98bcf1a122f24014921d0ae2439468590cb057a0ca2358cbcf1a12015c07b8d0300f22f240b486890c5a3b640158fdb1a2614d4161912b228249bc0fc8d071a1a083e1078ca88d1303dc1fe83fb07ee346c6898d151d6648922cbc5e30d610ca607b8d03179e34245e4802921ca342c16181690626015c03c821905e6432c1818aab0cae) (ReplayFast.packedGroup 6 0x346c2718d03025e344c05e815f00f601f46858d1504f612b468e84fd0a6a17743a1415f82fa343405881191a1202ac68080551792006478a8f230692347413d8d0b02be3b4a1a4c12f1a262f2429a926f03a105f608c8d09025e344c0558d0100aa2f2413a826f1a3a342c29a807b1daa432a0bac0731951046604f8d1b023209dc685827f1a3a01ec5e482711a1a3e640558d0100aa09f4687816d0c5e1abc0c186cb0c8a02f407581751a0a0cec4ef816d08a613d427f817c8307138c681812f1a26129425687051a2905d608c82771a1601ec5e482711a1a3e640558d0100aa09f4687816d0c5e1abc13f8d1d017a027c68d84e31a0604bc689817508a6116c68c850b09e213d468a84a50e0905d608c82711a1a3e640558d0104fa343c0b682771a1601ec3394119813e346c2718d03015634045e480eb003e008c01480f70306046468e854d0c8610440f580bf057a3c7c0b68d0f0c0649e431e8c008233060c0ba809f1a3603dc0978d13015634040758029069232a41cb86390a620df434f86a31d4e187434481e3057a0462344c12f1a260e5c0f6806a8c730d24654812f1a2600a479681e48307060c6548349805208340f181898bca07920c1c12f1a2602ac680845b1a32114c0ba809f1a3603dc5e480eb00520d240c1816102da341468786390166062231ec1370661062604f8d1b0a16062231cc453025e344c0558d0108b63464300908a8c4b1044301908a89e310244e84349825e344c1cb809f1a36138c681802b00fa000468a8065081212b41e1861d09ea0f3435b84ff083d060e02a8ef50c5e189415e86a3000e07ac29886ee82eb027c68d80f709c6340c0978d130156340402a8bc901d600ac00f80230052345c80384031a0a02fc0b080e1195205d4229845b1a32142427a84a5095a345403e83470c4e18943548039006e0e9c6888d07079a3fda0bac09f1a36138c681812f1a2602ac6808bc901d6277c34e807d0726345468884ad1ce903de00f802301823c9c05f84031a2d027e01480f71a12027c13e8175057a078c0c18f990691060e2718d03013e05d415e802901ee342413e81eb0306342c03d86888307177480e417581ee342404f827d015634040b7812f1a26117c5e480eb00523e8431e86a302ea3c7c006837f0a620b440f5417580523e6427881831a19027e07b8d090052343c04f81751f32343413884f1030714c473d41759a1e04bc68980eb0156340404f8fa10c7a1a8c77d80f71a1205bc22f8055179200a478f8f79001a342c1bf82770a62190c0f58d1d0bce17842f9876681ef05d431c8d0d025e344c0c18d1d0a6a03dc0558d0102de117c5e480eb09e22d3478f40f7825e344c0558d0101d609bc1398d0b1a1e0b2c07b8fa0830718e468682750306190e2718d03005600a403d807d1a16190c68a41838c72343413a81830d1302ac680816f025e344c22f8673979203ac4ef4639815634040b7812f1a26117c5e480eb1f3218e465480431a0a1a2468e89df005201ec03e8d0b1a2a19cc2be8d5e8d133e640558d0102de04bc689845f17921a1e29a926f0b2d19ce2718d03025e344c0558d0101d60bbc1808d0f05963e847c890048c733e6431c4643881615f411c8137079518e60558d011792167e0b7870a8b2f406c910837e89e304bc68980ab1a0203ac00f802301823c9c05f8d1708060ffc68d8ea91a29139e28484f489c702ac09480f8896f100468b417581560b1c680412f825e02ac68081690a9605d2254c1f91a1111d668790611a150ca60558d01003e008c1944175805605d41c343299f8a039c6878f730596342217dc5bb0b7a3ec468e42f380723c9c69384211a2a0f3474142ed8602342a0bac12f057a02ac6808029017a07ac0b4c2c71a1104be097840d1a3602ac68083e902de100468b8f2701d62f242038d1500fa3bd208fc067000a072a07bc6392195027e055809e819f10342038d1b09563452055c02b019e34740ba84e30156033c68e82751a1a09fc68481f50502343c13d8d0b1f9a02ac0678d1d04fe342402b80f71a060a04687827b1a160bcc0c882751a1a3e6408f80bd00f22f24075802b0ca63c8c77b863f1e2a089409883f30ae205a20bac0cf0a823472067c0ab019e3434139826f04e2343c6858d0902ea194c17685310586432a176c1750ca602ac0678d0d04e234241398d0f04de342c1768d1305861bfa176c0ab017a3e4a0bac0f71a0602ac0678d0d04e6343c1378d0b05e609c46848191023e02f45e480eb00563bdc31f8225026215c42b98169894a0f2c68a40cf819e34240b48ca9040203dc68180ab04fa343c13b8d0b05e605d419b8f990cbe3bb20bac0f71a0602ac0678d0904fa343c13b8d0b05e605a4654820106060cdc4d0416981ee340c05580cf1a1209f468782771a160bcc18180b100323f3c68780431a0a0cec7cc865f1a0e08144d040cf815602c400c80cf02bf07b40fb8686819f3e640678d1b07fa047c02b80f71a0601e45e48f151e2618b476c815f1a2614d486e871f00260af41bf8453024d057e05580bd025f00ac2a340cf805604bc1f883fb1a2e033c689412f80ae3e6408f80ab01ee340c03c8bc9005618b476c812f1a1e047c07b8d0300f202ac05e802b1f5a344c29a912a825f02f413c8d0b032243747d68d12823f02ac05e80b101ee))) (q (q (ReplayFast.packedGroup 6 0xc9411841799a1a34146548d0902ea3404009812082bf027c686841300ae419c68280e1195210142e281191a1205d4680811d04ba08040298f9902bd05d616386f082bf01ec0098f450242346c15e8fb702ca3c9208ec41300ae419c0708d19080a171465481191a1a341419e80b1023a150c68983991021047668c8ca91a0a343419e85b70baa15b42b282170a5a34441cf8810823334341008d05067a02c47cc8545211a16dc2d98d070ae2490491a86131cca1a1415e92811aae3ab493e40579a1a171420280571a32057c08e80bf0106342c08c8d090a8a428c2d9411d9a32016c0308ca91a260e6439e411983ea34640af8f990b8a10140ba8eeb023a184c19e8d05008604620bac6511da614c416385b31a02428c7e5411d83ea09747cc811c82bf3e6412c828104f609fc6878d0b1a120b0c19b81f51da604767918eeb0ce2184c147823d1a0e3e6c08ccca900d60e7c1cc8d111a260d2c89640578b8a101421d8d0d1f3214242878d1b1a0a3edc0b2833d023a342402b81f5023214c40af8175050209ec6878d0b05863c2c7bc41758b66428c05f415f80b601740a0c8eb195104766868f9900be09fc2a290c3240e081c2d981ed1ec1046619e8f9900ae09740fa8bb502f2342c654808304f6016c05f409f8b8a101407381190a6225fc2a28543195234246898053087210ec0fc809f1a3214242878d1b1a0a3edc0b280c9200634441eb8d15023a01f4680927300ba364a04fc1f90732027c68883d71a2a0fcc1a3837b0c161a8c328861d1a1601a45ce8cac813f00e41a181f9228a01a4680861300ba1a6404f80ab06f504be10590c2823b03243858d9304c6443c6854119880a171474285d50232016c02f8ca91a121d1c39582110576452a08cc5c92146027a07bc0131f7d03b67aa8d1681d72af483c40a18282340a04fc0e70ec5007e65480a1014e02a404f80ab003e09d446f40ab8026009400b8027010a34541f98d130a863a9204fc05f2345007e6828ca91a1a007c1f480bf0156342404f80eb1aae03b481085450b6d03b61f485e709f503ae687833b195202840548acb1a0e151434b8e651fa9027e6828ca9015634241f4801f0c0603ac27d809f118634541f984711a25027e301801f01da340c04f82ef05a20cd2075d0210a8a3ec2055c0a1014e02a4385409f8c06029c1f484fb227e114c25286410de5007e13f82811a12443468740138046007c01580ab1a0204bc68984e31a06004c1f483fb07f20fcc1f68d1d1a36345468b84ad078617f473c88c31a0a45a413f8275050234246868d0f07c24434654401389c6340c0558d01179203ac00f8023013e346c0af811d02fa34743218411017e004c68b90671f0a341488d8d0c8027047404f8d1b02fa347432180f702be02ac6808bc901d6004c682816113bd004e0ba811d013e346c07b812f1a26010c3378ca900261a8c30e806a802704bc68981191a1219bc011801f02fa347404f8d1b1ea234340ba80431952290429880ab1a022f2402a815f023a03dc3218fa30822138c681802b240a0de468a8013095a1acc1e1417582fa347408c8d09013e346c00f802303da05d468280431ea232a40fb8d0c82eb047404f8d1b01ee057c0978d130156340400c900102e905f604f8d1b023a03dc0af84e31a0604bc68980ab1a02006400f817d1a1a3e1468b818303da061c68290011df232a20c3c18303da047404f8d1b003e138c681817d1a1a3e1468b815f023234245e4812f1a2614d4011804320ee038c3378ca908124054153908703e634542dd86a11a0e1b1c1248e1b0b31060e08e809f1a36007c2718d0302fa34347c28d17025e344c08c8d090a6a03dc0af80ab1a022f242cb81611a0a010c195417d825e344c08c8d090a6a027c68d811d01ee057c0558d011792007c011926f0b2e05846828043200e32a491d8d16823b057c08c8d09025e344c0558d01179205f408e81831a3a14d45dc8d0f04e609e46868d0b24de13643288d170cb61a8c8448b231a2a39d4688411d817a057c08c8d09013e346c0978d1301563404075809d1e4e3e6468b8d0d065209d4137811d1a3a342c31d853520b1060e0af81191a1202ac6808bc901d60a0413d8d0f1a1605b41658f7e82fb057c08c8d09013e346c2718d03015634045e480eb095a345403e817d030634741408d0f02da3db20c1c17d09c6340c04f8d1b095a3454252815f023234240978d13015634045e4853517723ddc687857304f2342a0bec0bd02be027c68d80ab1a0203ac04e8f271f32345c686832904ea09bc08e8d1d1a1618d4354818282bf0464684809f1a3604bc68980ab1a02114c22d8d1902be3c9c7cc80f71a2e343405e8509065209d413784f51a3a342c29a90cb21ee060a0afc12f1a2602ac680845b1a32114c08c8d09013e346c2718d031792007c011815f02c205b46828d0f008618946548d1d02fa401c68b866f03f235820bec50b016202f427a8133030d057e0558d010232342416380ab1a02114c5e480eb02be05f468e86431de905f60af81191a12027c68d84e31a0604bc68980ab1a0201545e4801f0a6a05f478a871f1e263c8c93781d31a1a004c0c68f8506f6341c68b8397041d05f60978d130232342429a809f1a36138c681801f004601f43a18d15081212b405f85dd1801057e08c8d09013e) (ReplayFast.packedGroup 6 0x184c0768d1711be0ffc68d8d150dfa422407b8d0081db0e5c3534075801a32a401b801300ae104468b8d1b1e4e3df41cb8637057a01c200ac00d1952004c03a8d09023a07b41088d07006e07bc68985350a66347402b85c71ff2345c11d8f27072e0fb411180ed0d4e346c30986150d323bac34a864d23c6069468782b30652102c68a807d068e481400a845d08be18dc31885d3057a1b9c0788ed303510ca629a8d1d04ea14c42d985711eca092c68541ef8a6207bc68b90731cfe40fc1f241ef801a32a408e82111a0e00dc0f680751a1214c479381ef07d21034203840f1a36345468e826b052e34441a5838906520e8468c846f0b3e3402194c07d1e4e00346548f5d02de11dc680429788260e741e78d27068a1a9c2c586130d2a0ea20f7c00d195204741088d07006e01d468481ed0a6239f4688839d0d4e184c77591e31a1e09cc06941a98dae12ac1d64183a1c6340208ec0751a1214c41488d1d0a6a344c81f811d1a2e41cc73f83e4823b0474137824b053d047e1d085011fae1a9a08ecf270522347403a8d090a6a344c298903f1a2a0fdc03e826b001a32a468581910ae6045c688834b1cfa0e245a890151a3608ec2c182a309ba198c68c90d12011045e2b9841307ee00e41ce83cf068a0d6c6ac85211f5d03b60f9818d006e1a9c0d4864f0c35034e03080bf004e0e1a03ac20b04e203b4298820b212a342c0698d1d04e2430c03a8d13001a32a41cb83231a3610242c28d150ae6003465490911a0e082c0ff89b281a7082c1388f4280eb09c40068ca9025e12da038c1cf006e1c4a02ad2471a01010e11e829280230ca409c400d808634141be8d0100aa05840698d171e4e00340f68215041a084c6868d091a0e3e7c19e82c72282195c7918ed91d4e19243388115084a0a5c00484150c5900360388d1d001a344c896801d00e500360698d17008634143328d1506fa3404009800d08be346c00880791a06447c25686ea8023010c682837d1a02034c68b8f2700ea34347cf83ed02c2015478a8f1300221e641a48eb11a1207bc683401181a6047468b400d808634141be8d0101a6345c79380751a1a3e7c1f68161022e0034633911b1dfa0e3c00882bd1a220dfc6928531016207a40b4400d80ea34347cf837d1a02034c68b83ed008634140b08f27001a141c08ec38f21b63442038c0751a1a01c468980d31a2e060c684926f023d01c60698d1707e201d46868f9f1e4e010c682837d1a02058402a833d00e2346c28284250c96191433a86cb1f1601ec00481f51a16191c68482bd245901d606f807481a7335402b8d1d06fa34040218d0501c20f8468d83fd1f36341c0b0805500b63e647cf846b023a083468482c72282034c7918d0f24e23c5208ec0571a3a0df4070806d003a39cc82e811c88d73e7c7cc80571a3a0df468080431a0a0f8468d83fd02c2344c73b845f0036011408b8d1116460d0c684837f041a14c45a582bd03cd10967cc90e086fb004c1bcc1230bce04820c1c20d008634143328d1507da448403a90db00e60d2468680b10166344400d801d0d423c4c13085bd071e079436386b51f0614c47de411f9a26010c68281831a1249b429a8d0721be3c8c338811e830708340c186711e260d261f6807521b601cc0588d1100360e3c1a181e50a620dea0c1c043030501666898d0900b2341c0c683491a3a48ec86e8ca91e46010c33881839a0a047e19e8f8a80b3097402c8f2707d202cc009926d1a3a102c2088d151a3601f41a384e5030618b43658f151db2184c78983790c6e0af408f8e8d1951060e009816502de3414680804301ee32a490286a10d463b6430e8183023d0d2612e8283081634542088d1b09ca01f479383e9017a3d6c654803710e63d740b28d0485e334742058d150822346c272834700fa062c02c8f2707d2004c0e38193032e341c685825b047a0d243168f15214a198c789905b06f20dec2ba863708ba117c8098d0105e23dc21a4cd5d066b05bc0b8927c825f04bc207820b0b26365a0afc40d02be09c4097c265025d057e2068d0d02be11c41c6415fa0a234641d08f27005a0d041a5834f1a2234541f5815f03da42546eb8d0b1a3a16f46ac415f8696344401c834f1a2a414468c83a1081a3c9c0338d270b7a347413f815e865707fc683854521210ca61779004864b34340eb81db03be0cf41008f9905a2343c12f8325046208ec34b8ee6864b4a0415e8f9905de40143458f0305aa3402132c2650416453a132d0911a0e00dc0718d0501ce345c02980c1250207fc031820b0c2e425493f8d0b1ef2099493e427982463402107c01308a6116c68082cf0249061e0fb8f991e81060e15e812081df0d2c7cc84250b7a03ba0becd1100720e840fb82fb1a4e0c9a0bccd0102da3dba0afc61d0d6e184c34a83eb1cfa34441e880391a4e0d147c183a90b7647bc68e411da0ae342208cc03704c23e646b080671a12184c02f8f2904c2416c6b08d0b240e342204fc27f0a8a430a02bc09f1a1a1714202841300ae02b405780b120ce03846828ca90232342408e81751a02057c685817902fa05940b18d1b1a1e11ac5e5417d84020cf47cc817d1a2200e48938eef0c321924705417d84ba3e6415e8fdf1a0e06541008053067a004c0288d35005e34541a5807d1a260fcc8078ed10c5a14c411d868b0b6e)) (q (ReplayFast.packedGroup 6 0x7dc7cc80530026010c78a8fa31e46114c0e582cb04f1010e1f6800d19520e5c00a80271a1209740fb801302da340402181cb0cb63bac3098b4f000e048c2298fea8087009c1618d08804f00540068ca9004e096413f8d1d00de345c03a8d13008614c410080668087003465480151f32009c12c827f1a3a09dc685827d1a1e01bc68b80751a260e5c0218d0705063da408e8d11007208040068071195101d60378d17004e09f468782771a1609fc68e8259017a00547cc800d1952482c2a58d11207e00e41ce8d15013e045a038c0ed0c360cdc33a8f8a80cf0a0c0068ca91ed216f403a809c808701ec029803703fa08f40c780670c26186c794867520b63cfc021828f062e163c365406f804e09dc685827d1a1e09fc68e801500de344c2a58f35207e34542b98071040e179c8a640719a163e640068ca91a0e07f419b865c80df009c13b827f00e201bc68a8581240101be013827d1a1e09dc685827f1a3a00547cc82830ae601bc0f68207066e48d2037c02704ee342c13f8d1d0ae601c42a483fb04fa343c05e80151f320a0c0068ca900a601bc08e8d07246a0a5408c833b0b7603dc682411d8a5a4534069c5db0ad501c6013827d1a1e09dc6858259002a00346548d1100720e4c038809f9f32003465481ed040e019c683861b066e08f49214071801a32a46888393004e09f4687801504020cdc4d4406f801a0804654402780be00540068ca900de345c77f8d15004e344c1008070804f01bc68b805f080202fc013854b1fc901c60378d1700be00541d280711a36100c90380bf1a16015c68e8573013e015c68e8403002a0034654843b20a60464776874c813f015c6858f990b763c642c18d07040e1d4a038c06f1a2e005400980571a3a01c4130834707e601f47cc800d1952014c0098f150c5a3c4c345809f0dfa0dfc6808637059e0af468783371e95027e1308f99001a32a402990190c2614c484692411a0d01c619a816f24f501be00a8283001a32a40388d1300de14c42a28d1d1ed209842de8075040202767cc800d195203b40188007007200dc3778d111a0e1a8429681930cea070c11d829280eb16f41f6800d19520e5c7cc86130c3a1a6435b831c80df01c4689801505060034654908d1a0e00dc0fe80ed0c3619d4862806f03ca0bc4861406f80e2344c00a8283211a341c0068ca903fa00dc076861b0cea431468e8f9900de16ec0218d0b00ea3992021c25b008501d602f8015050600346549207064a21cc6824071802a3e640068ca90026152c86c815f1a0e346c01b81fd07de01c468e859304c216f40f5811f057a0cd468c903f1a2a01f4782818280e3152c20780d2802b00346548d0d00e201d468b80151a1209c42a5812e802b003465481f900ea345c686807100c200540068ca9013a341c08e8d0b0ca2194c7758ef70c26069404f8d15010a02fc13a82731a3a343c1f88bfc813f0274683811d1a16343400a86510ca63bdc7758613034a027c03a8d1700e201840068ca9074a0fac5fe8d0f04e602fc3a885430b0e34742b98752834b064404f8d0d00e202f4203840f1a2a34747a382a2823b027c03a8d171a1a01c4030800d19523dd40d29135080e16ec6888d1500720e74693409d80ea345c686807100c20054006809d1951027e03a8d171a1a01c40308015001a32a40f682110416341c684809d813a184c7758edf21be342c68e840f1ee902760068ca91e4e3d4a03acd0d00e2018400a800d1952015c2e5840120e634747ba843b1a1613fc13380751a12064404f81ed0422073468386571dd600dc3628613224e3414749850f1a3634647db80691ea60e7c04e8d1122620f5c2298d15094e138204fc071080201d468480611eea342c0c885cb00ae347400a82a7054209cc11d8d0f013e194c32b8ef70d8a0a8c1108d151a063a842298d1d0b02417c88e84a50e06346a04fc00d035232a203ac20b04e2152c861407180e2172c03a8d09041648aa03ac0710b9601d4689800d1952027c68a80c91a220e4c689807500e2172c04f8d15019234441a180571a3a03c408e40c987ae10e204fcd1300e2015c68e83fb0b9601d400a800d19520d1c04f80c91a0a03dc1bd869b023a3bdc0f682a7054209bc11d8d0b03220a8a08ec3fb1d9647cc0c88d07173a342a07bc00d19520e6421d850f1a31027e03e807100ae34741358d1307f6172c03a8015001a32a400980f10c120e6421d8d1920a6143c68d8d0502ca1c7c2cb82bd0c6d01c603a8d13002a00346548d171e4e0e5c1f6811d1a2a3d8c78986b5013e342c0418f731a1201c42dd85c7084234741e8826b01ee44d40f98d06813f086408e8d151a2600346548d17072e01d40f78d090416027c7b985870eca34720f7c015001a32a47b186a11db206a60fc8650823b344c68b83ed001a32a41cb8f2700ea00540428f731a12047403881a91a1501c600a800d195209bc7ba82a5054e017412481ed1a02341c16380708353098c7fd41a584de2c8208ec075010a3dcc6848d171a26003465485c71a3a09ac0fc80f7801a32a4793921881e300341e44075802a344c03a90150476005403a83e9017a003465482911eaa0a9c68e8d170b76092c1288d0b1a0e063c19190651a3615cc2184075817a02ec05b800d195207b4108820b1a0e342401b80751a3a437c32d8eeb0d46) (ReplayFast.packedGroup 6 0x343c00a8d09004e0044688801300f6342c0cb807d1a2a001c05791471a0e002415e837d1a0205b4060800d1952010c6868055822a3b849204043800e0034654826503be07fc3964011804e002400082bd06fa34040b680070182003465480111a1a039c68b839d21260192008c02700f2340c00482bd06fa34040b68007001a32a4009804320ce341419d81151e7618ec0a1868b0021010e15e837d1a0232fc0068ca90c26080402c402786fa34040b6800d19520af40138f051a19009e003800d19521794132400f804e1b2c78a8ef50c263c8c001800f23ba01940e98d11072e14c473e8d12804f001c0738d1706fa3404060800d195201ec0048d0b022a44d47538d110c32477200ac37d0017071c16b40078026001c689800b002a103468d816f1a02048c00580071a2600542068d1b02de34041c1806e802b001c689800d1952009c684800b002a34040b68d0f00c2418468580710c263bac7f3401580aa015c68b8043000e344c0308015004e342412e800d195207dc0098125057a01c43098eeb1da6072c0e88d0b000a14c404192251ece02fc68a8d1104f60a5c68e407180aa015c68b80071a2600346548015004e34240fb80590d7901562f180551a1e002c02b8d17000e344c0068ca9002a009c684806f1a0205bc68d84671a3239f40be406f80ae345c02180071a26009c68480151f320034654846f08e6346468d83a10a0240fc0c38d150d6a107c07783d080ab002c0038d1302da05c402a400b80ae345c02180071a26018400a80271a1209740068ca903ee3e640378d0b00e2344401c839d00b23d74309807d00163bac68a81cb080e41841618d0e80e301bc685808300ae345c02180071a26018400a80271a1209740068ca91f32014c1a580711e2a01f468a840720c202fc687827b00ea0e047504075800e344c03e8d15080e39f2038c06f1a16020c02b8d17000e344c030801500e20e1c83080bf070a343c13d838080e33c8c02180071a2600346548015004e34240fb8f99080e345403e8075071214c40388fe91a1d01d60068ca900a600547cc8043004e342412e80071a26101c68a807d0c4e18fc0fb80bd00de342c03a8d0f013a17c41999027057a0bbc18081cb1a06003c0678130813b114c00a80271a1209747cc800d1952014c02180071a26101c68a807d0c5e1b2402b8d17081a346c83d846d1a3101d600a80271a1209747cc800d1952014c0038d13080e34542068d1b210219b402b8d17081e34742de90e880df015c68b8043000e344c00a80271a1209740068ca903ee3e64029807b0322440c8478f150a62198c363861700b234441a5903f1fba0e1c68a8d1d017a15cc2de8ecf044a166c18c8f4f1a1d016601c839d0d4d015e02b80071a2600346548015004e34240fb8f99013a14c473f8d11007201644f186aa80b3001c6898401013a14c41c383411a56016468a8d1d00c201d403790611a1615cc02180130e0e0ea425283cd1f56027c68d816502d6341468181530275027e239850d1a59027602c8d151a3a001c689840100c201d403790611a1615cc0138d090322010c00a825d001a32a40fb80130ca2194c32d8ef70d521a34112859905de16ec21c83cd0756129409680a080eb016468a807d000e344c200804300c200540138d0904ba003465481f71f3201d4881807108e901d600a80271a1209747cc80591a2a01f40068ca900a6010c0038d1303ee14c473f8d1100723bc2038c043002a009c684825d001a32a40fb8f9900261c7c15e82cb24f501be687840102da05c40b18d011a36341479084730a1a177427d4059800e344c1a784010a8d010e0038d130086345c03780711a3a0fdc193404380b2346c00a80271a1209747cc800d195207dc02181791a1e001c689806107e20fac68e8d15010a3a6a038c0071a2601840378d1d07ee345477f83e9002a009c684825d1f32003465481f7008605e4687906109123a82037c0591a3600540138d0904ba3e640068ca903ee010c0bc8d0f000e344c03080ab1d35016600a80271a1209747cc800d195207dc02181791a1e001c689806107de0ff41fa8d171a3a34541408efe8087001c6898013024611cc7db8d1a800f004c00380a700b1001e0098007057a49ec003802702d1001e0138d090086345c038800d195200540fb825d03a23bac309865b0d1a1a8c0378f9900ae347430483991a32004c031800721d60dfc6828453024634040b78d1b08063a4c84585bb0be21672037c01300b301647df806e80e314d4033406f80e20fcc1fc8d1500de346a038c0431a2e00540138d0904ba3e64343806680df010c68b8403001a32a4037839320a6457c21b406f8086345c00a80271a1209740068ca903ee3e646b0806780ae347202cc015004e3424006814080870dd400a80271a1209740068ca903ee3e6491d8059072e0fb468e80431a16020c13d80bf00ba3404037872900cd01be0b680711a1d010e0138d09001a32a400a81f704ba0fb47cc83970c1214c491d8d1d06ea01640c880431a1e0a0403780711a023f2c04080851a0634540b583471a36180c66e81870ae219843558225025a0eb2038c28102ce05846818d050102444405f406f804e342403d83ed001a32a41cb801504ba07dc7cc806780a63b32021c0271a12064403d83ed001a32a41cb801504ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7207bc3ff078503c610f8b0881df121c1bb889d0bd903b62bc909905e903ae07a813a81d322dc46d40d59576130c55940cf91aa322a060d1f50a5502ae0168231046e09ec45540a9805200640e140a7848e1492052c5a71f81028e1b2845081430c14198409f869a0f2a04ec289067e1a4c2e0407d899224a203cc4c717fd01d6015801d021101c62688c5a80df311426b8c6080d731946238c7280cf0ddc29e4065a3c2147c45e406399fa33fc2f98ce680c326241ce8cf480b3146c854405786a6318a02ac58b0b7d010e10f925680731284227403184561612013c02f045e007e1dc8584802b025405880db1d6e08ca009c969099245ca008c3df07ca003e06d8094801b0b5c18185e7245100262c5851f0ccd001e58b880f06360c7c40140038b5e16dc20585848003002415e800f1a120df46808001000e000c7638d070846342c105922c8007003400180010022001a004c00d00060004003800900233434074826100cd00260078d090002001c0068ca904ca002468582670a9a3472004c0111a1e003c684800906fa34040068ca9000e0304009819701d6340c06a8031006e341c10182490381004600380e71a2e003c684800906fa34040068ca9000202a405280c104da331c68e80630c26082465f400f80120df4680800d1952000c6828001014a001c06080b1015e004c12e860d04d609a41318d0d1a2e34746878d0b058e3c0c76c800f1a060c0483c90710286341c87c830f039e141411a85311a360cc42d18fb0801f0df468082c70002098c685800704ba3434004800d1952030406a8039006e344489a8d068013003465484a90002003465480271a1e097c1368d0d06563472001c001000e003465480e31a1a097412f8d091a1e000c00a81fd001e341a001c001000e038c686825f1a1e096c68582611a3a097468480a506fa34040018d130012184c93b8453041e117c68c86251a3500260039067001a32a40718d0d0006344c1cb80c100d5000e000825f1a1e096c68582611a3a097468482d11cdd00061be8d01000e03040068ca90002029c004800300b2419a004c0611a1a003465481f700223422001c001001a018400380e90012345468280551a260df46808ca90086342400186130c663bac750903f08a614c489c86f280130df4680800d07ee0fd400f40039a0a010c684837d1a0200346548061000e03a4686800100aa344c06080630012000c6888e7f226214c422992511d4e1bca021c00100aa344c00380b11a76003465480611a1a015c00380c101624904309861b1e5219d40328d0b1e02010c687406580ae000402a8d130a963992008c0611a1a00040068ca90022418a030c001014e0df468080070182003465480e71a2e016602c91a280af000402a8d13057a015c684806107e20fac7da406186fa3404003800d1952345c83380e71a0a1bc46864057857a015468980a706fa340400380c1001a32a402b8d0700b2345c0738d0d2482184c319811b08a63cd202cc0551a26003465483ef07e2346c68e854f02bd015e00380b100aa4364689405586fa3404003800d07da0fec1fc8d1720ce007e68e801f1a3500460c98007016207b40f290d90a8a320c689400f800e02c40c981ed0311000600080111a12003c013c2d1002b07b400380b103c607840f4400f8002004468482d1000e005402b86131e520df468081671a0600040088d09004e003c68680b1209a342c0218d07040e3b22021c18f1e99005600080111a12009c1be8d01000e03040068ca900a63bc400180371dea341c15e8014804f004c03d80791a16340c0cb80ea80230df468080f10022341c0c680270c263bac16381ca804f0044683800d195200dc07880070182018a008c0111a1a03c4000837d1a02001c058800d1952009c021816702de05846818d1b1a0a419c02b86130c3a3bac35b80551a2648ec68e8f570c060af41988ed305d90156003837d1a020584682906702de346c0b38d0301e2000405980af015a0034654801300aa016468882f30b7a135417d405980a20d2c017818b039a11c42988f6680ab001c1be8d0102c23414833816f1a360034654839d074201546884057800e0df468081611a0a419c0b78d1b0182003465491dd00d6344433783a11a2601567d48d188087004468680f106fa340400380c10166003465480530d963c547788c490c263c8c002845300d607341bb85311d21009e1be8d01000e03040068ca900f601e40518d0b1a06445c32c401186fa340400380c1001a32a40718d0502c21c2a007c37d1a02001c0718d0502c2039c68b80c10166003465480530d963bc43098003007201ac4ef8d11072e114c7d98d1280030df46808007018202cc0068ca900a6343c0b680011a1a039c68b80111a120b2c7ef800f1a0d00460008d0d001a32a4003854904c90006008800d195200040fe81f70086341c0c98d088003001c060800d19520df46808d0f02da00046cc8d08800300440068ca9000200dc68380158326001c058820703c500061be8d011a1e05b40068ca900a6001c06080011de100260068ca90072009a000c0111a1e0df4680807b0002002468580151a0e06540218bab004d010e00380b1001a32a40f681f703c63422013c007018200340318ca8802b343c0068ca900120df4680816d000e030416280548023) (ReplayFast.packedGroup 6 0x249208ac32915620ca408a8b1886530ca418a89b115990fbe36686e10dad0d662ea83ef06b2141c255877b0a66150c25f882e8a87113c90d84ed2365149625e89228a0f0d6429284970a0d14f6299877a8a0f141c299c4c5106114962f081b5836a2042283c4ab0ef5141610f901e814703e4051802e8a0323ec25f8b2689cb139426584c51751139649584c31245138e0588fee89c320dc40882eb0f3113767f0860489b302cc0c044d587723b0a25bc7cf05b21faa255c5d5061a2fd2254c92d0902249a167c0d90131016e02d82ce87bb016c1ee448980b645f2024c05b0091029602d80a488ef016c77f447580b6451a239c05b1a6911c602d916888df016c858446b80b641da230c05b202d107e02d88de817f016c05f402f80b600ba206c6e30db50fd610885cc86b317541ac840d1d120fd420f892508c213145d9441f976e0c349334359881a3a241fa835908c210921acc40d07ea3a241868461083e13041ac8b5888cf168c65d446189da177c24f91d488bf3e342f084b1209a47fa22ec4c9098e248a22dc4ed1f1a17848ff904d243510c65d984c51249109626484c11255108e264877a81db087c07644219fe212ca20fc4c117a11056276902a880f13b40d443f587ea101c5aa41a9949606a2203cba5176e101c1be43f5883e105426383f516a5107e2638bac882b1324263830d1245102e2058bb0881f10b48ea8519075e035c7ac8345003a3a7a206c82b097620ba03ec4bb00f9102e25f8924880f0c341738a6287ef31448b643f585ce29821b2c4cb097e2e9a013c35d06ca009a180c01f060240c21f7c30517e9009e02d836d206204dc013435985ce2992110c35916a906962768512831f069475b408b86ba113201dc03b0482063c0458f3704410f3e2f69069214d06d641b82e10fd502ee0738f728173147c5ef40af8376159202fc58b185501761e78d8480b71ce402d805f2322017202fd1f90e8d0176398873900b60b9c3a3405b8bb61ce439a805b0ac643ca02dc5d701721754199873507ee0fd405d85b70e8a15a439c831b05b2017c02e805b080e1d740578217036a1d641448d79058e378a057c0b9015e0fba203c05f080d0fde2ea874a87eb1cd405c85d506661ce405d85610aba154c1fb85b707ea0c6c02f82df0e9e101e2c88df11ae10ff628d83770a46411c88443f78ebe0b7c3aa43f585be1d5a1f8c1f519910fbe18582a487db46846c082c31ae50fae0fe8cd287d30f3c6c143e1970230842648960833b067446e43dd810202fa1c2c3851a3d08161028fb881a30a141468a28818f031c0688d2e87a3116c22c8e22879f0f3c22f84591c690f3e71b845b1c890f261e483cf11c20b8c48f43cf85be0bac47a43c9913e22c417088a0859b19ec16643ad93c2261414489ae875707fc89343a990460b9c3f043a388661732114c2290b010e1619c8313066e32bc6ad438398523202167c08322a90a56167829512190e063488c7686ff134c2688bc280430084257437d8996131c492437b899620e21bad1c70992131c49e4191951220da0c6c19103190d6e267817c86930444227434788ae11646c0434587c644941ef43438b8e160219fc4bb12b90cee28d90ba866b0c3c3c5432b86ee1b3436a86d90d4a072c8f683a2865326c4594432789762452192ca33097e2312139c33104e6470a191c4011d810c760f2909504e2095a18bc7d309921dca17dc909097e2d0a17ad09710190bce48f84bf170d0bc625f881885df12fc46342ed8b5215fa167c629052b0a54490831f11c10b2e69081810a250ade25d8870856712fc63a42a78bb20c2c2f3889a81fb215c3c580fd0fc5097e249825f21410a8e43e84c50f150a5e48e8950852b0c6418a88f6852713248f8429196761e8a147cc69099247da136c26d095d0a06919926884f328b453542779782095a0f9c1f310f109b62588ffd1d4509a673281eb04fe1602133c1391b910996443825d84ba1f6a131c9f513ed0986070821684bf372427491b284bb0b9c40e42518882136c230424f91aa31d2125c2db026109261da926a848f102c8b1423d81b60f72119c7330e9105b60b68ad88457462c3ff422589fe42ba111cbbb179a135c5e2420f9d4244c41f142098212496408640c987fe0322030c06113120e641ca839119dd01860308209073e0e6c67942099c960e84676406180c23932101c4970a2107ce8dc882083df12d40ab83e283c316440b741df8b2241548c941d39f76113a0e8c07506d9058e0b1844c839f012c7ac41cd8a3640ea0e5c51b0a6d01860308e568353348421c8510834b0dbc02583e28323064464f8595194506462c68591193906366508ca70b16329203bc07700a63c220c4c51f0b2a14e20c3c50d1b55060e1dc926082fb146c8c9817ba37644220bcc5850afe09ec2db416f9ebe16fa02cc59100b105b60b68487109105b64158481105905ae6218c4b109905a60278cb082cf428424984e91fea0d347518ee522a6179481f4163980a14420b0c22f0331057e24b844c82a71b74884414183461b3c33b82b70a4904ee18c8f3082630b7c3e640498206112c4ad4015803e14bc85b81950092093c00a412f8a8a46f204fc409013d04b604390fd21f5047e3f582df1021047600d80290215046e0588180823305840bd41179e1a42f208ac315063e)) (q (ReplayFast.packedGroup 6 0x119641484bd105d058e1708465103a058c24984ab0bbe0d4c41390bd0d9a0b7433f87cd060a19220b1c1630031124e00c86eb10210b0625f886a82c7206c247881080bf0d7c5bc40198032017c8c587e880bf00642f5822b00af0b8c3cb401980ae1fec02b82c10a6e191c38f801902c645ec14581bb0c2617b438a84930c22017a309c267205e195a0b1c05700321c7c3238537058245ec14581630bda1c3c38a86cf0c2218d402fc63f0d46017c86388f282c70b0402b853702c6191a00cc55f0031099e47084cb1565006602b871f0c8e14dc160917b0bda1c3c36786350c2618943598305217a13a46e4826706a6479c00c90cf0e11058e47084bf0cae058c55c463589560d4c85e81670d61124e24984ab24b6059c31a464780ae14dc3508abb098a238202bc6ab00ae14dc32d405785c20b04381805722f606ec232902f0bda1c3c34085371046177c36b9165060a191a38fc2a705811c0e2af80568d77288402f8c348d4b27f45bb8b7301e22c7202bc53700ae110c32d40578d4a45ec17082c10c520c3438d869700ae12aa34bc4c51035190626486968c6b18d491842c1858214de186917a85831c0c2f687150dbe17ac0da871b05821cdc29b8abf15822adc28f80b909961314077863b156612fc55d8589157210b41d886078912173229bc71b22f61fc43fd87f9099602e41bb851f0fda18ec29b85890b2a1a8425f8801085a0c143f9919d09da046c26e4465861645ea160d17b0bd606d42f6870d0d761c5436f82e10c82208440b851f06ee03bc29d85890b2a0b0416388270c0e119422084cf1032181425884af024e4134750830b1aee1ed410f830510051c6e2f58d628e2723cc47380b911dd1c2e3c2887510391c2621683e6875700dc1d5470781ca3f62029c0531de101962ca80648e0b11ec55441c1832a07022cbc597111909ae1358d608e070a2c8bd46ff883239a237ec815091a2042379c8050902201a378c84309961e22377ce511c3a16f47294409a4c20f14088840885170c2c1454371809e0dc2376c35706aa20e2145c55505151bae24388168c8f1b5c4f582950996191a36bc92109962da2145c5590bca0a2a34dc69b15c90a2e145863a8dab2c042608ae4814302d405046cb97c647ec5eb428b8bca0a2a364c5eb08f6113c0b646bd984a13144a5428b8bc6177418285eb036a1af40f6867105161b1e35587fa8d8b243425f8b468d7b121c43488070fe21eec42f86bd10c5197e64284c118750a2e2f6870f0dc645942c6906b04c627ac36b828b23f60a2410f865e8d7b087c18f858d20791ade54684b9097e25aa35ac4b90e7d1ace35984c9097623a2359cadb097e2392358c8ed097e2be2357cadf09822bea356c6a10da51aae17088208d530c648b246a792aa130457b46a585c22052351c9ef099222d2350c2e10eea13143fa469f9812132c4b8469d951e130453a469b986e30fc50e8043166d1a6601583c48c6318c42658aa68d2f131c3be46758cea130426489628ceb308c26289488b2719d44cf85928d271a4c4a584c712751a4e26484cb17e51a4656a84cb11d91a36346894d098a309a346c4c10992259a345c58d19211a263c284cb10811a1e44487f7063620721c0c9c507011a164f689f88cef2e2c2608b708c9f193c33b406f80de134c626467b8cc20b84309467797de251a33ac99f129119ce5338a71098e29a2338c80105c2209a324c6490fd119b63368ad3098e2b72337caff09822b8a336c4c309822b3a333cb9509822dea332c2e7156d198e3318951098e24fa331c4c909962fda330d1ad099235ba32dc65b05c219763f784c90ee9196e2f58d630cb3132440a465791c2132455a4653851e0b8429fc53f15ba13144724651898a130c451464f8992374a325d0c10fd9192641087b50086200a323cb1b00862d92322c4cb23a1184e3098acf09962392309c4c9098e238a306c61309921832321c9bd099622ba076c2af01d91906170881e82c713a40b1463f95c21324477463d925e132c5d7463b8ffa0b8441146399802145231bc79705c21e4a31ac4cb097e2b42319c2e711c118c64ab84bd126d18be26484c112d514fe264853e8c5b13044c6462985c22072313c0b11e79189656f84c911d91876182832e8c37136428b461781660a92112c225128a12ec5114293852645ac46641bd8c2e244a0d8c1bd036200ba30bd1e1099e48e2309c9b709962292306c4c71145182e26c85148c1346bc3e9460388222a722f9c5eb0ba70f4c2e4c4cb21ad16ce25f84cb17fd16a645684cb1375030e42e8d4f19fa36440618da68b3f353c6d381471b81117684a8dd70b01089e914845c83cb07946eb82268b3b0bac3b7459b8f0e05dc43b459993ca27ea292c52510bd165e428848110c1164e26389388b1f3afc1a2457585ce1f720e1c02d003a070a1c0c38118bd1026258840924c115c690185828a9f114491b84b08a9b17ac24f454b890e1e7a299c1070a65152692c844e827f21a4240885881eb03d409f454389b632e2299c101005d1496240884e8a0f132425d895688bb03cc39d443181ea042a212c42508610d961b2852512510df622e837d174912ae249844c82c74284249816289530f042bf440b8446134c26d8bbc85ef087c81e4129863e39ac33f85f9099e0bdc09484b080fb01f420543298952) (ReplayFast.packedGroup 6 0x65e05e80b30e9e0a940cb82168edb0c14003476b908e131c42b47699c0237441208d3e8ec3471410b475b8b6e09d4417827f042d1c7e38c85188b6b2244406888711320bdc3e243c18b6a1c7a09ac135078212d2037c06b00de48441c0471f81060cbc3b4875b0ec21db43b58a8b2095197e71c8e43072e33aa1c1c1a709820e0c614880f0cbd1ace61c871f1671069e3598c31231d00160d380050359224e0dd852e8fd702ac3f5431596922e5418a8b0490ff05e405e88068b6f02c405985b684eb09d4152471384261d7a363c71314091ace61f91831875093e17086b280df01bc12746bb99d238dc1cb8e408c43338469f90830c411a6e363909d0d9a1b3c33f86e10dee1a6c35290450d751b1e3638c368d2b0a54264887a867f0cfc60f84bf129d0c9e193869490f72ba48c4831906362a8a43cc5af0b661edc6ec8e090482352213dc58504f615fa1ddd167023249a41dd915c8f7f224440688950f8a412c44c41f3800e0cbc0c284f710ba1efc6db8e07043e07ca43ac8270f8e442c449487385461c7638e86708b4316842f4486f9b5a206a019cda31b6e33a46c280331a8d187e6ef8dd51a8a37bc709909b0c3d051e0a38d628d6b354c35a486b8d9a1b3c73586f70bf2209c3e38e69112d15ce71d8e050ae6391a434cd1f1ac50ed642f83b51109218e71f8ce7072e38d2430c01922ed216e8bb80c10c611d0627e85148d6b1ad43a04855970a4982428c01914dd05de42e8ce91c5e0e4c71b409d800e006444887c50f16225444c887d104a16340bb809c909f02c40f54617817a185a1cec39d19cd212e2b184a290930e1c7ee903f017a15c2314c8870c521fda422c473108746ac2bf48419bbe1e0e3a387e8823300ac3ff40338066051c3c18118907f0cbc0c884a11077001c41a483999ce0e4c71a483589ee2174722482f854a21fa416ce71042d1e0e25c87828b0f0e2c6b48586905716ac302482987824982407c59118f1201e118874e8fff0f0493447fb988213244bb47f39096132425d87828fd70edc2c2468b8b161a2a3e0cb8309611cd639a889489a30f848fd863480df01bc63784d118ad093e0378c7e819f2354067824f09a231723dfc7bf09721ef23aec75d1a991e262018438818f22141ab8854807733046738cf9196e335c6658cc3018e051c01d439d9c7e0e74716475f8f121d7c1c9839d1c651e267158ce1072e38a23bed03f1fba15fa3bdd0d502f11dde53687c48ee7337c71283971c411d9e11a819888372f945d6841b17a11d9629684508ec702cc1a2475f99c60e3c67245458a8a085a3aec3a1072e352a20bc41710f6106441f45879d42161a3accea120ea15fa396cc6b09b6314a394c86710e2136c44c41918e5a06422a5c54b0f5916ce39485b2882f105c20e88448e5b2a24396475799a20e4466747558fe2200426d87f28ea714bc23985848b0f41d42c34751a26616023a7c0030b011d363b783eb89921e7213dc27b046107de1f590f1199607dc6e743eb9bce0fac6e345ff8bfe17a23a5cccb1bba0e5c6ed4749809e0dba3a1c52d0e8507d63a481f503f2337a3a4ccd30402379a205c40b19a51d1e3a382c70586360a3a3cd751bdd0d4683a83508e8b218c43784db11251d0e88c836e8e7f25d42648c388e7b00ac00e810a881737d41c98df686ff08040ff81f91b89088e205822306fe2f4a39cc38b00c11ca65ee87288847108c41547378806144a39ac8990e6316340b7472d90fa120c433407181663a5a035c07100d51036206886901da1c4e3f8831f100d103621f83b50e5a1032076c8610f761fc4403851f0b1603b2206d0bf0d9a132436c8712876b0ed43e08881081a202a396c51d06ae3b7426482af0eed103620680f08e532f6c5f3471f843e287a19fc4c9067d01ae6278c8909b601aa038cc4700e201aa363cc2f242230ea362c863106a120c43c4169809e05a4015810a8b672f645f1450186ca1ca42d985010e3e476c25f893e8a032fe425f893285f71b1c362850123b60bea395d15907963a7c26c91e68e5312f4265895f12a6476c4ac45b38b6624e238fcc03174e476c5ff4703a3aa3c3c8ac46fd890e217a363c901097e2cf20b3c16709551af635e84cb097a22fa35ec8bb097e282a358c6b1099612f448146b1965612fc47e45378a6e2d8425f890e8d572cb426589068d47229c25d88a48d2b244425f8b6c87ef1b3c37183f72179141e2838c1b097e251a266c4cf09d639b424491ea876b221405c8880874f26e426588a883fb133434a83a682672b1c89e83b5026600ba029c1fd00a5149e0cd85268d430cdc2e0465b8b1a165458646578c2239a2324c159012a191e21785188c7f27bc26089f08c6b1af426084c912c9189620d8e688c270c7c8bc432789920c9a110c355044114de26584bd1229124e2498b5f09862dba249c4c1098e2d8a194d02d02b21c22145c5eb1282121c194422b928225241bb892482c7279c26089e881df29142608a4680af147c07740198d8e006402b81630fde12343f5416380ae006423d816324b61fb429b84cb0ee9058e02b87e90bd61fdc0b185370eea45ec115828b0ff21a8425585df06a6200446484bf074a3fd43f9416380ae469c00c405785c2015c37e801880af0b8429b81630ef245ec02b81bb205e132c409446588ca121c41d84bd10b5))) (q (q (ReplayFast.packedGroup 6 0xcc18583050aca428c1b1836105760c9c29981970bd2097c3bd406f802214bc2b240118ab606d403780190ab60c341828177037606e407681d9002215041b74011861a0c2c2ad806f02ee03b40ec81b900220c14197803300de156c00c8a8b02ee0f0407681bb061a178c19e8ea1085e0bb21e0c71323963abc75083e709d2095428a40ed860a156c0378019151603b4182830d0ab601bc1858177057206ec1e584511de60064545832f078249a49198345232a1efa1e0c305061a00cc2ad806f06160f040bb82b903760f2c22890a10c1648cc1f1834504aa18e2305c2b9089e11ec22883530376066c186846f22ce216a1e5c45106a600641d28887112a224485a8898813f0d34900809f0c160f2a1e0c019016a02dc1e0454184920cfa0bbc2bb0ab605dc182806f00322a2c197855b06160c14186811d046e15043df424f87ce145439e8c1c83b300641ba417780de00cc2ad830d02ee0764127441b8c723a5a193c44b1e0e1c7a127c2bb060a0064545830b061a041c930844b10c2192407683e283b30214900834d0576112c0ec8f070a31076622585330a3207647e4821682ef01bc2ad817705760c1400c8a8b061a4984076801907be45da0bbc0330956156c182806f00322a2c185832f061a3a840bb845100322a2c197810710123a5c8ca91570f7d05de3af80ed88261cd4448406f860a156c2aa806f01da178c185830d067a05dc1dc833f049e0c9a20bc39f0722338a176c49f02da0bb47468838867b1a541b481b5065e04a417640ed85761554037830506160c3431587eb0e9203b20eecdb1067a3842076c809082e0774738841b01d9105e404809d882e0272315c55500de0c342ad867b06e90bb624f816d1c5904a6376864e80df00cc182830b061a01bc8508451025206bc0bb847524660ecc1dc83d70c3e41bc176461f82361d02176c5410b0105de176906f0b0904a615d806f861a0c2c01982b90bc60c14083806f249a076430f8fbb065e04a43b681768c3f027422585410afe32ec1d983d7070713f4288417781363e9c69f8d7f1bd20b1c32541298572041c182830b00de0764926855b0bc606d41868353013a05dc44386fd0bda18c434886ab0d3e04a4386417786aa0d4c226847b0fda211c2f6870d05c214dc36b81291635027620d8809042d01be2a085811ce208c48e280b122dd00ce182832f06160c34019819b057206ec0dc817700de02742ad85af0c3e1a541f0862b11820e0c124836f1c6118ae34a842506ae1a6a30fc5ef089d0276185806f060a0c3404e458f8032234a2a2c7eb06dd0e0600790b7118101be182830b006605dc1c081bb065e0c3400385650bb2126c27b81bb030a066c10886b70da601bc6d6449b877240ac8e9858e870306bc182830b061a156c2f1827b0772230427b8ea1060a06ec0da82b903360cbc186845106a60f5c227847b0936151406786b701820e022a2c2130d75126e13180c1151505de1868931006606ec0bb82b90936113c251c5ef0ac9126e00c830d0ab629ba0bbc30b006606ec18681b9035e0ae41828177054a114449842a5a46611cc43f4177837606e40d782b9060a0c344988451246611cc2c282ed049900ce01982ba828f1d6c4038581239a20b2076c5450b0100ce01984a3060a0c340b5849b01da04443e040ed865e20ea019c4a30c3e051c182832f06160c340f681071f760a942d78503000e14f40bb9171089600cc93092010cbe218c3628c29090603b44324033830a03d427b871b10ba08f40194177865e07cc69591d3022212c40bb45038c1e1c6474b880907c602cc75f835d022218aa152c185065e1c7400382a50c1e1c6474b821510120f8c75f844b0772140c42e886e854b061410b88d7239a0a9420d85b71d7e039c107844b1976140c38d88308947176425148098c1e1c641f344a390120c342c3814710120c14185861f101e14bc1b3830d09451c76732871c89470cbc0c284a309160474085880704d203cc8e68840901f187c2b248098c3e051c81785d90ac91c762c0827f0e9d187e0a3855b0bc60c14197830b061a12840c88007106a49841dc809c8b0f006400944e591ae085a20dc8d7054a039c1f3414785760c340a3893083e71d7c1c58389017a02cc016882e828f161c186830b083606140a384e50ac210d4182832f0c3e215427b844d0a063e9c11b81f310111c6e27b885d0d75187e2f781468b0f0c14186826c89cb0aec18684e51261153e8e4854f1c560e54714454f87220e6c71944e5860a0c3418581470ac2156c20d826d065e139408384350a9e00b47d383890ebe083474b8199016202cc2db8ebf2406044425883c28a9f041c8518587100e14cc05880bd10523a5c3bd875e883717640a3417382e6487c2a74417a39a085a136c295144a232c2628b3e828f051c15d414d829a052c3c5414d829a1c6a0a3c30d10a2051c13685550bd109b61868931060a0c342508855107d051e182830b0bc6051c2b2852f009e0dac515834d10fd051e2f1876d086a0c14197830b061a041c0c2809b0aca14bc8518361089614cc1368111082e36cc6a181471b3d105e20d8e63112909b62b2877d0a5e026c0c28435065e09b474b8215041a16dc088861f036a105c2478e331bda390c29a887684db10d419781970ef609b4267871d036a105c719839919c9) (ReplayFast.packedGroup 6 0xc8c1c3802d108600643b54077860a0c2c01e8043061a000c019806900ee084c15d4077836a001c1978077085a456481f875e80ef06d4003832f00fa359404c80771a7e358c287850b02921d7c6ce903f1fe102661679143013617343af801d1fb901f609481b480ef34fc6b2814d1b5d01a60da832f030a212c003848b1c5a36d43858d6306ae1314426404388a200ce0018563061a00cc001855f01da010c1938003007a0ae4019855f00860c2c1868305089606d4027832f000e01a4012802d1f4e10b428c8649120a00441f188630236136423585cd1ac644142be801f00ee08fc69883a11c0501de25f87bc80d3112c080804f08e649844218019081e45da021c033061a03b4019804f007a000c18683050896010c47c8e9701660a740888ee51cfa173488285a108f23e3c27c857d003e2152021c30d060a0c2c01e80330572000c0218fa700d217142e583d7042e498473285810b1d01a60da8007089601a481f87631cf901a619788630692358c0349031003222442da888d0b2a2262034c06910fa12e44384069891e0b02021c6b50202013c299847306ba210c42840338006158c034830d008600cc0208f070e3210c428c849f1b921fca019c305000601a41868043023a1cf401e832f0d2a0c1415c855f036a0c2c1868077003208dc03e875f1fba38542e682cf006501f62168433013200ca03bc8490ebe17142e582171cca1602034c30d0086000c01e830506161cf4197884b0ac6001c0da85871092056438c854e8087010c255803d02be17a2021c107007a000c03480430e3208548cf8e9680870c14001856300d20064185830d065e2a2c03e81b5020e00f402180770b9a003c42883e5074a0276448888d1412226203bc5cb11ae0f9c42840698006158c186830b00ee01a44048a6e80d3000c2b1830500ee2a2c03e82b9036a00f4197830b00d101f623d844c80ef000c2b18305036a0c2c186870500ee202438c82150b9a16241368ec50ce101de18280030ac60ae40da8705007a0cbc185876d00d3010c2c0857f1ce240fc10b85cb0ebd010e2e2875f073a11b483a403d8ab2000a019c7c5110e211c1aa87688023060428c4003860a0cbc18680330022010c08a8003013a158401e806900ee113c21140698bb245c42d785b31c720c2c18683050572013c0348e4700fa0da43a48649015621e203ec101024a48f46c34069892e05a201ec56106160c1401e807d089e01a203ec03d0ac20c2c182849700d30aec0dc812c807b0ae4063400380860c3400182b908a2108a001c043061602742f58305022a004401984ff065e0c340f680030b5e16cc6ec8e31007a01dc72387b700d233ac30782151a92090c70b406980d218643608447092101de24b84228007010c1858305002200cc186807d089a0aec0b78147032e05e4001858100ee39c411685191d16085a0b7c80906f901f6019809d092e010c1868305057601f40c1837c813b06d4021c305061a010c0dd81b9013a05bc1b4836f04921fca0b7c305061a004402181bb013a00cc2b285d90d2a0cbc0b7821302b205de191838a82df004402181bb094505660b78417107104b62a28368813b010c0dd82b9002200cc820856480df11cc1f14043857600cc0378011013a158418680c7008603b639e874880870c2c2d783050bb245c41a9832f061a125c19381d3000e03b407386cd0cfe1b640bb8159023608d4745812d0826480485c886b0eaa1d142b982fb068e21d402187ba825b1b3473584970406218c267886b0bf20e843e3812d196905de28c85130826133c43540ed876a220a073d0bd210a222a063c56106160c14063817706d1031e2b0830b061a0c1424b8327018e046c3a78e8b1059031e28c8513080605e41eb8b84813b0aec063803300de1764182830b061a057c04e860f0e323c1c12780ec813b0c14186830b002201bc2b080330bb2057c34a80c7065e07cc695809d0a1e3fcc7e384b102de039c283416f9c5233841cc8e2c81cf16bc20b8357034e391a04ec011006601bc2ec830b060a0cbc186856102be1a540f98d2b018e07b40d585130222100c27e84b507b2047411b85af013a039c0b7841706ae426c206896c813b047411b809c835717bc037416f8ed21882073c7b9100a21648258852818f0aec019806f00220c14185830d02be039c06340ed9e0e010428a8e9724c23002073c7191e0e17bc28c40c78bb21a5419781f3018e039c2c18e71240609bc10b40e7880a05e2063c32f0bb21a540f9800307fe01da04ec7c3018e1da203bc58100ee39c421c80e7042d01de2c08e710139000e001875a80df00440198305065e01bc076801915160aec2d7818d1bb20c2c1868305056207b4027816f00ee183c0b2871907c647620b2cf07009e48041a685190a2a0dac1d784e9093d01de2d785650a420634675803703aa38f40ec823d1cfe352471c83f307321cfc72385090a1e39246dc8165075601dc30a82590c9a08d40d581ad043a38220ecc65f06960e1c3b1836a83ab40fc900865e82df112c1938e4719d60e8444a816f113103b615d801100660c2c18280ed0afe16140bc85b704ea39c42028411042e3c1c28a40ed809e03b4008803306160c34182834d06d60f5c0ea8f070a321454234849e83ab04740a34003848e000c0ea819882ef1fac3a440ed8022)) (q (ReplayFast.packedGroup 6 0xd4364845106a617ac22784a1085a0fd42d38231003e17b4387870d0d9e39ac295888910be202c43685431039018e1358035005e06ac12f80330bd606ac0dc812d093e01e40d7830d00c501e62168eb70e05018e1098211040e17ac24f816d057a16ec0c280630b4e1714118806107ce3adc111809509ee1c5c8d88dde80c70e041fa4035860a00d2020d1e501d6030a01ac02f035e00d403181aa806b097c2f38305005e0ae40d5802f019a066c12f85eb061a0844019816d008206ac85185eb035e0c3424f8079042605ac2f581ab035e0c3424f816d00f2091c01a858082d717141374035a3d241bc75c811b05ae377c7fe8227123200d4110890e80c70ae4228923300c50336103802e818b48cc42240799f0e018e23a8842808317b438786cf0a0e412403c402f84be179c017825f061a0c1415d826b035601040838101214600cc159829901ea062c0eb819900c603142e385c5042e183c1f14063857a07b4130829d11ae172c10a83e7089600440c284f71512030c16980cd0f1a2cc4031803710ba20d42cf85b0819b36f46cd8da9198636fc6da8dc107f2033476d40c389ee030a020c02f04be0c3418282bb0356047412180410b021714076880909ca0f9a020c11d048609ec2c0922505a217142a680ed06520f9c0c2816b0c1e235c6ef8061102100be12f85e704be0c1415d826b03560104851802f05660b04167802d052d0b3e38c8761059d0b0673882c085670aec080830d060a046429981d7033208b611680f6805f097c15d8041020209ac18281ab1c3e00bc0eb80f6847f0c6429b40f786622aba017c25f05760104080810704d6428c0d58e1f061a0c140178843046220a41a6834f0b0211342c4847b01ee0b3c11f8e99083508fe2f6870d1cd62d043b88537063217da07bc1c705a208341b2925f0ebe171c2f687150dbe18c429b86bd0d620cdc11f8319111e2a841cb83d48083097c1868305057606ac08e873d04860dc407b8041059e0b0415942cf8686085a159c5eb041619f424f826f80c20df207bc25f05760c14186811d04861cf413581ab021609bc15980f70b8a160a159c0f3056617ac10585a5093e0e0c498420b84161732160c5c50b010ace13982d684df097c15d830d02160c148eb84cf023a090c13585eb0b0216240b6826e85331fac017429781ee40d2137ce6d0cc5090e7388eb9238a090c16b40838b02020c254802e84d7178412fc305003206ac00185a304be0fd40d7826f04d60a5c2ef81b510860d341de91ff1d7211342738f8c84d706ac00c825f04de000c2d183f5035e17ac13582978bbe09b2135c26f035e000c2ef81b504d600ac8ff81251ce241bc8388eb901620c340b68181108109be15c826e8503168c1fa906f1d7202c479e8f8c84df000c233845b0bbe168c1fa8d29061a117c123812701f212b47e886272405097e0d580030032168c18282bb061a097c2c08e710afe02fc1278261053a235c2e583e708960044356424f9ce2168c1308299238a00b412742618b9a1c6410b40bf8b4634a42bf8581060a20a41df8533045a122405f82610b99097e2ef873d023a00642f580c7036a127c0768329118106d62d1825f0b9a47148ff40c79f761cf408e8d290b4607b422d846708be11f40c2849d24be13cc7ed84890b9a06d421b884f018d09b6216842923fe3ae427a8f8c84d7168c1fa825904d6097c42191ff077a139c75c860484d710b424c425f81ee210a12cc45b0931093e90b84dc835706ac2f29036848f1ffc23742439d2a085a11ac45106da48cc1dd406b8bda1c3473586b70ba22d0465c86a900d50876600801080f3285425d80788267365409941f398da01520ecc41102f1075604d8ec4839f1a3433a88ff051e263c3178296835b1a945ba41ab800617ac7434175834a0aec7f9921a82df051c733416985c21fd43d986250fd90536934802904f50416082926082972c7c2608b1c818f0da438c840b0c52172c37680c71c3a33c40ba8d8a82930c5459f8d6a828f086400f412b970a498a094d1050745031e6618dab1b8636a46de8dbb20fa0e4c13540ab986613244b9409f816216dc2b8409b8b1232ea04cc44b01d901f604f834507c6035c31c4077856625da034c8990f16203441288710e5204ac17c404b82e60a02022c75d196d010e21683e71a460d1201ec0a50c0d00ce81f8849005a210a001c0030ac601dc001855f00d2010c185830d00fa10b4019860f008a32ca019c0030066157c034807d085a427c182830b007a01dc021830d0096046c26c81cf07c60d341b7801b037207ac2448216809710b484f8007065e40b48f3849f09de13a4244813d0b9a21a4025809506de1fac882407d860a0c2c03b80030066157c0038043065e0c340c2884b0916161c6b38db51ac6052c6a2804b025901de0018563006600f403b8305007a000c019855f00860d4c1868069089e0aec23d819b000e18a443984cf00fa12bc81583a50032027203ec0c111a501a60218033007a000c2b1855f06d201a403bd0a10bd101a600185630066010c2af8305061648cc7d3830d10a20aec0dc88448087000c2af8563008600f40018305065e0c2c18681b500d2001c03b807d085a456481f854e80fb001c03480990c1e0cbc109821500fa38b469f8dd11c1e090c3bb4099836a001c1978159207e) (ReplayFast.packedGroup 6 0x159203fc30b0bc2177c00282a3013a005c03f80a3093e00ba051c49f018d01fe04e8017085a427c2af800506b2028c23384ed005e4674258847b023613640a8848907ce0d4c03f40a3802e028c15c8107018e112c38480c5005a02fa063c42d081e00442d1829d0745031639587090b46235c1d180948147427c15d81af01450306002833e817f183c46b8047042e213c04a40a3a2ce049c09e80a2813b15942ef8017037640bc04e80050025027600b81bb205e127c0028175067d01fe443888d10ce0cac073402f89da0b2a00bc30d060a005c00185db005d01f60018d530232040423782b280cb179c001402f800a0dd403e8017000600140178101017e01941039261074a2abc189809c80cb01f493080170202041c05f800300fe0e9400280c1038e031403284cb108d01964b9806512e9031660784cb12ed030607b856501623a5c50b40bf9aa6000c12382b280ff01f400b8003061606ec03f840906c214ba017c07d002e0aec01784510376012a03ec0170006176c03e40af843a144204cc0af057502365018c9a80d7075c0ed8806805f000c185807f057606bc0dc8451018a0a9200bc5df0baa00145378017005e13b408884b0802f17540028a6f005e005c04082bb034a06ec035849e80fb00148bb402f800a17548bb40178baa023415c802f002e01f404685650116127423e8d29023a0c2c92f800508be031c2798243091234cc50784c7143d02362ea8017005e0aec18591e9035e0014046808b04b2117c1408fd1030a11f4278873b0f150236017856500fb06ec4498035a3b20aea017c0170232354c0178035020211bc2f085d51d0e47fc73280be806b00bc00b8119057611440dc836c805f005c00285610376157c3ac88930576112c0ba8185112a064421a88371cc6395c6df8867104a0ddc2cd4017907a175400b82b9002e0c2c01785a323fe093c2bf402f8aca005c0028561006a224c225807d059629ba00bc5e1002e175400286e8802f0aec0dd830b005e005a000c1451aaa0002045c45b0102127c0d2408189da136490d84af0d3204e2035c45109da01aa00bc01708a216141b683bd21a900be00b845124663e9c017406b82e612ba027cc9d18b20cac8424041893e101a01ac3611125005e00e807d002e16041548604802f007400d85ad0b5608c41e18584800b0c2c00b8555002e06ec29780170abe17ac0278017037600d415d806b205e0c341828041023a08dc1af83cd0a4207b415885e71ed6127c0b685ed0e1a39ac3f99261039e48041ed81650a323f2469988b90ee61d2c022808d0c460012035c017037614bc00b81bb05760c348ec8017037600d415d8041060a013c1868361089610242af85e701022a240358a2481030b2c60087890021013e2f080348083005c0dd803505760c3418282bd0bd607b4449855f00fe40bc2f085e7009e127c0b6811d030609ec40383d707b60ecc058861f1d2e010203fc1bb0576224c2f0804f0abe428c18691d905660d84299877b01663a5c0cb4035860a0c3400b8019112600d40dd902f000617ac15d811d030609a413d85df07ae127c03f8581238a08c410b80b1224501fe2fe8511118100d6182803480c70d84299403580060c342ef8017037600642af88932146000c01a8361057614cc080844b00c6101c165807d8bfa485c2bf40638032157c2f58a890bda1c54308812508960d8409c806300fa17fc925832c80fb006403e857f0b0a162473287470a7a1fb41e787fc80fb0f0c924882a80c7006425885fd0c02160473287470c7605a406a4035802e06ec00c8893000628ac75a82bb009e1d4c017c473046216b42bf40178356156418280170bce097a00bc1ab006a00bc12f830d002e11ec54485e1205a03640c04017835600d412f8063061a00bc00b842d0bc20364008807d020e0264066870880fb097c18681ab085a00bc2f080d9213e0aec228819b07ea0d4c03e85890c0616e408d91e7099a1b2c0608c951922015c62a4017835600d412f8063005e0af42f581ed094217840458081002e008c03f80ad1aa63a5c09180c281170c3422781070a06022c0eb81af027f285c3b3408b811614ca031c1ab006a00bc12f85eb027e11f421685e100c504fe0d58035005e097c2f5849f027e10b42f080d9061a004209fc30d005e17b438786cf0bd6127c0d5803509a218d446083e1084a066c85e8249027e0aec1a98389038e2024030816b8b96085a09fc5ed0e2a1b7c38786cf0c6a0f8433a90bf07aa08ac1bb84c51825010e066804301b30a7409440cd812a0364094403584be179c066803508f60c34227885508c90336135802f006a0c3409f819b037203341d2816b0c62498411a416ba3f61bc209fc02f006a09ac2f687150dbe0c3415d80cd074a041428086f0819b17b438786e30d9e1a24378851d0af615dc06691e1106645fc597821f1419033631e917f1666087c508403584be179c186803480c717ac23d8b6b140e165c3798bbf027e149428883190b2a087c26785fa806b00bc01a819b0bd605b434991fb0c9d00d612f85e7005e09ac15d830d0bd6018c0b68035074a4982031c06318220df424684bf0515018e349850108c617b201ac6930b261c44331402f860a097c2f38035005e06e40d7806301d6040406640eba1460a62066c26b005e066c0d780630356)))) (q (q (q (ReplayFast.packedGroup 6 0xc14174409d81aa00641dc809d24c612bc23d84cf013639b204ec5eb013a00642f880d50bd646a426080e920720364240869503a9029621691be8123427c21683b907c6024412980a50b99009e0138eb682130ee40a641078772063a080c3530a4d01360268f9d021103e67d381c481d703ac2f9800301ef204c175879a81eb020c5fa40eb81d6000c26580ed8b3a1de2075c5eb0b91039e5ad8a4920461662002c8c7000a248206ac07901aa17ac001864504f1036606c82dd0cc9036652782e11461035616e82e704cd034625f87a0819f146c17e40cd8c820dec3bf406381c210e2025c44f0a92074422640438a36010a024c0ff00910116022804b00c5031e3ef82e7104103168cb8a748187131c1e940c189d60efc25740bf8e6e1462055c4cb07a5028e2ba881e8107121c37582e70fa901d61bb8d4a80d3498c227844d069a1022031c451008b01d42044031877232ec01881790822108201ac6c7022a0ddc342401d877232ec0bc85b7080a0d12009c30b061a011c2f283050a5e004c2f380468027011403485eb003a004c24f80350bd602040018063010501a6907801c80c710b4816801102363aec09440458026011c03180030bd6436c00e8013008e0aec2b6811d0bce1174051849f03ed00762978013008e007402280350bd602040018291085a179c24f902d00223f2409440458006483200ec5eb000615b4182801d008a17ac0018013052201a481c83b9093e0f8c1a280d72059018e2f585e702d901161eb9034803b004c5158843126a0aea009c52f060a004c2f280468027011c1b080ab205e17ac0018013057610242f3856d003a0bac29b401d800617ac00e854b06c9007600185ed0e1a39ac2d48643122616542fb801d099e12bc05f4013808e000c86d902f21560d8405585eb0102428c3be85e70ada0aec080844b00c603042c485c500260bac40887790f6a204c37580890089004e00185eb0026152c3cc4013800639b42678511002503062c09095045902fe11f86b0815717ac0408003158a209a051d1c50685027600183c909922b5c17582e3156902663d282eb103902364c184c1130100be01783ac81171834175866081070bac147401788e2005c230851881031784002407f916226fc0448984800b0c14002407da31a01e68c59184805f03445d080d1005d01de1f7909c800b0c340024047808e0bac6384047800618da021c1c91fda4542017c287140100162ef85dd0009004e32883a6800b0c2c002802f002600140178652800b0014017804300064634001810500320ee48c58a24808700bc00186ad231900be01780030ad500be0028003005e0ae4817811d008640bc001852f04f60f5c2b6849f0a3200442d18fc9074500be0238005009e116c01791ff05523e3492482b90a5d01a635184bf09922702032cfc70a5a0f9a020c4c3181900be2d1857e803b36941e240058006001415d801d005e010402180a9030a168c23391e902721d44164849d08fa1cec1e44041857600bc00181b3037e010c5c985a308be020c09384f101f100be001802f015204e490d402f805e13b425780412066127a020c45b0102022c8ae842b2339007615d8003000a00740208043015201941dc926880cb00e449840418006010420a80428083000c020867b231901068ad8450803b0aec0018005003a00e449880430772410a00ec00300860aec00284ed20561d9402040058006010c00280030576070c69e802b024a00748a6804f23fe07048379071093e05b408d8840809f000c2b64005800a011e001804380324632002c003057600142b681b504da47fc70f906e800b000c00240338eca0aea002c195036647fc2b34003800617940024003800a177400140058066176c0024033800a17540014005860a001200bc47107c500161868004801f0a24412400580fe000c2f38033001e011c002804300260c2c02780168087157c02340338066003c00b804700fe0c2c00282bb0abe06e402180128067003c0198017000a028a027c49f01da0ca2019c00f002e011c03f830b000a0aec2af81b9025a00cc24f80790936061424f816d09ee033c72d8dc1104a166c4338377106d003e007807f00c9003e00782b900fe000c0078069008e081c00b845106a602fc0dc830b000a113c23d84a1085a0364066821107ea0d142c48603074a16e466e811b05ae3ff403b90b3009e2f8203bcb97070a25ba007c06900fe000c1858047002e0af415d8101020e01dc03e808d03b60b5400782491aa614ca007c1ed01ea0264105842d001e064425080c2813344142e28c7b0689023610b816b053a235c1a2847307cd01f60eb813e80ef041c2818327101101a603f80030616005c00280770202041c03e80eb035e075c0cc821900d101de00b804706160aec0d780770772210a03bc07f0576113c00b845106a6066c1858047006602fc00284a1085a084c1fa85890b4a09cc27e808d0a561b3473582f300ee17dc18c890b097e2d12046cc9b011a2f5439686ba808f01fc0328099057201fc0628099000a027418580c1031a16bc08e816d093e08dc3fd8de11c1a1acc05580471aa209043e240ab8216475c93084cf074a02ac264837312e9030606080c5802e159405fc1bb205d027600b800501320274051c183067d027600b830b0202041c07581af205e) (ReplayFast.packedGroup 6 0x3e654984c114f103de5b984c11719033e0678b90814b26ac26089ac811b14840ce84c1011a067c052408d811a06840b140cf89822dda060d2650f4502960d1898a812302441bf83f1198902460fd81f103fe333200fc003003e01de2ed82328083162c03b403d98fa130c60540278082321a010c31901f5007e2ed80270bbe009c05280030042215c00f91a50122224401e888d0b2a030201ec0a5003e008442b80270ab200f2048c0a50042215c15b80a5003e008442b8027012200f600191a5014a225401e88910b1a0294001889101830adc28e8ff5074a15dc37286d1217e2fd201ec0a500060adc81c80c2804f17840528003007a2234433802110ae4694013889117ea42fc82391da804f02940108857056e029400f802110ae009c048c5210006131c26483d321ae0244082403d8ab2009e01085e50bc202940018895234a223442b8867087e2fd40b68357019e03dc08386da8043179c2f0803d014a000c00f91a50bca054c013800311222234433802110e212fc0a040218b2a000c01084cf0bea1c8c36e91db17e9009e00185210612435c25f84cb10e20f4c2168026808b163408b85f6807b1784052800310ce007c8d285e5111a00f44488595029a011443884db097a244c1e98721085a0fda022c0031122165428d815d0a4203043e2830f17ea01148ed842d0231030610f8579207a1b9418c8a5d055a14a201ec51b00064694052815d02ca2254060887109b612fc25e844121ae0f4c216803d17ea14641bb847b04a21b0c35f82ad0e4e32e452e40c18006030407c842d077202440f7831081f3146c001852107a6132c19a848917ea0ddc1aa833b0d9a0cac36c847b039614ec227844d0b12071c07c826082cb000c8d280a502ca21c426d817d06ee2fd20b2c003234a164428d816702ca0f4a0b3d1a520562fd4267837702f9059690a8bf4803f029409b80a50bca007c446415d85ea2c9200fc5e70bc2000c8d280a510fa12e443884c307a62b241a990850d9a007c73586e1037a22420a9c5e5029b14842b241418612435a09dca95098229ea09bc87d0982215a08ec6cd0d9e39ac37b80e682330fdc36d40f794ba2a7c07b8a9a8213146c76e41078d9e1ae429582b508910416216810681f73d7c61540f7819e03b636f86dd0e4a1be407340eb9d42083c1f240e78b221a848bc40d1883a135c21e405b8b6e09d200fd02b1976007c75f805a814b029406885210bd6039c076830d01d6427c2b740ed8e660292073c6b50149034605285eb000608ca05dc9c913ad029606880bb0006039c07680fb014a19640b382f0814b029440b800301ee121c40840f78bda1c3c36785e50231034605d800301ce03b407d82eb01ee0fac001816701a103de00182eb01da0fac17580030f3e03dc243879881ef029400182eb01da17b438784cb097e1b3c37180f70f4204140cd90490bca1e9a082c0030f1e0c1415d8795021204143d483a50a0904663da879722a2207a07dc0bb0006039c076869705d603d626287a281cf0c3405dc5e7017617ac07390d7014a132430480f50f6a17b4387813b0f9902ee2f585e101ea0b9c3ea85ed0e2a1b7c2f580e721ae132430484bf0fae132c1e980fb0a42469408e87cb0176031c89d91db02a502ee1d881d5205640c4180802706720cdc09b8aaf0a1202ec0c340e78bce04640a085eb16d617b438786b90d9e17ac5b580a50bca039a0a0c5eb01ea04643e680a50f6a04ec38785ec82771b3c0a08a7721e904762f58b8906323b140ea80c70d5216541d48559014504662f385eb01ea17ac2f6870f0e1a39ac08e811902760b9c3eb87d50a86053208cc5eb023204ee2f091a482331b8c2f58b890276031c18481bd05ea028c3548118827717ac26a81d506320bd208ec5eb07a62fd417385ed0e2a184438786cf014a1ec42f58b890676028c2ac86ff075103ee2f380fa823315641d440fba4ba17ac2a885e124ba047492e85eb234a04642f6870f0e1a39ac09d925d0bd6130c25c83d31032497405285eb007203ec0ae81410f6905762f591a51712293c222858902ba0ea42ac8cbb14b1057661681538bca028a09dc2e70faa04ec0a6c3090f9503665f680d8828b2a5c2608a7c825b3c3c1a240e781ce04b40a68a56825b05141ab812d0a55041e0858106829b07345264145818a408c4fe413f96ea13045c7413d94a61304526412d825a148a09ac1530df104b62e782e703460ad422489fc823b13043044119a4ba2a442428a26814b0c2c5f582a7061e1794052410189921822052c0030bd62fd404185210aca028c14d851b01d6046405285890bc246942f68ec51cda1c3c38a8313099e1b3c36f91d523ce14e424f81c705ae3a748f284510202085a08cc0030bd6435c262925c822b0d7445583b706a1021614782e7052500f60bf815d07c602141d9803c821704d43f540e983b215fa06ccb6d09722dba06ac8cf0d1e29c204ec21722463cbc1f240058bd60274338808101aa03a406c82dd05c2131400240d98bd60274338808101aa17ac074810b098a18ca06ac5eb013a19c404080d501b20b8416e8019082a294425f800481b317ac04e86710102035400c841501b104461dc9262821723142628a34813b011c04e8a5102160b7417082ee8217027406cca51064a12fc319409d813a0364001917a81b3)) (q (ReplayFast.packedGroup 6 0x32436a8289010a023435383090156412428d80090d9e029c33786f7010e0ee476b85c28193002c04280a10192027417280b7861a02da050c00b014103260058003016e0b9c2b18030818f002c57084c115f9020e1dc80e902f212cc0ab8082818718b44c5408d810a02341868672811b124c00582d90cd9013e045823b011a0674260804e816f28d42608a2e816b269426089a281572a8c2608aa481471a040b74099813203ba050cab509822aea04ec9990982266a04cc2d90295024e06c809300160b64353409381aa000c083800b05be1a9a045c085061e022c005863e8117021418789ff010a0c3c18682d902c5022618f85f70e421a040a39256810b0a3c005853f010a0b641494085801614fc00182df0521020e1d98f890afd00f62b0803c8103002c3f8879f05be205a03ac3d7019210d47d3836924664334820401390c601d4009407f8006015a00fc01f07d101f63f082d9104501de00d924e80eb0e841cc8e3280d701ac408800b096d01ae005800300d6047c4cb406b800601ac16f879880d7002c001811f1351019e6f181f919b101963e481310f21017e0058a3e80bb02044c34057801601f202ac5d50101013e50c894314e501261f183df01260dba01ec0030073002c44d403195ce1304581401d80620072019d18d0006226a013c0331c4d008e01180270f6900ce1e88d7d08ae35ea013c28d050a1f0a011c287050a208a00fc34700b900564c989948027338c1ca8ce4801b413c1c58d2b0c35002e00685e50006002c05b80b5015a008c8618aaf0bc20282006c0770017179c2f2800b061a005400582b9002a002c006801f0bb6004c1ba830b24be004c182808100061f14297844b22e2009c4238825050a20dc44c8867111a1e2c4068377063202240a691c11a81009e4da89dd139a01fc2a58074803f002c00680150bb640bc00980810616000c2978367093e15b42188137085a4754816801100aa3f248188128802b0054005800d057606fc2ed830b003e113c02780270016000c045884709961e2a013d1d5205a22cc032401f8bb6127c005803300190056005800d0bb600e415d81b301020c2c001856d0a5a13847dc847d093a061400a801f03ea1e7426087a2803f1bec22e8ddf1042209c40f8825102e165402b4015a02a172c39c400d8016000c00f85db0132221a005c11700160a9c006855f00290036005830f002a0034005830f002a158400580270bc2435c2aa803d020203f201ec5550062246c19f4027801606dc8174015803e176c132400d8ac2174a005c5e10bce005400585eb003e09746fc800b0bd600341e991a5010617b438a8611075244ec00f825d0bd62e249098084801b0054005801f04ba17ac6fc800b075217ac00f825d01062e240068609093e155401384bb0281009e00580670752007c12e85eb234a17b43868e6b0e2a184436f870f0dc6009c00a8b8903da0af4051859101ce466c8c988d90b82133c0b8841305060c248e7803d00be145c06381b102fe0ee4035809c801b002c00f825d010600542f58b8924b60d8c603902f0aaa1144051800d01fe04cc02481b1076e031a00ac00b0bd6435c00a80aa8107020c89d4015801617ac00f825d171200542af83a8802b030c005801f04ba17ac86b8b89097e13240a0860906c6005406381330109030e005801f04ba17ac23d925b0c1212345fa40678f6a0b9c3d8405b8f3e1f5417288168017002c08b4055980204b2005c5e702ca157c0b285550015003e7559192801717840b285610016469443387c5112a215c446859117ea127c0b683770186003472e805b001e3882006d2251a560152005c1650abe05942aa85e10bb6219c5fa91a5112a1f144468591001630ac07d86f90dea0c4c18c86dd1cd605740339193038e133c394800d05fe12c2005c0270bb622340b28bf5112a46942c88867021a040c5b384bd0832484c438843d03c21be426783130dba473c03381230015040e0a185db088613fc1e68363205e114407f81b1068204545cf91db02061b6c26f84db0dc607f4856410d911a22548d290d7097e132c43883d3003a2e7c8ed81030db6133c3718e81095d03f624f80fd02da04340c685af1ad900f60c48b09007a195476941338bda1c5430881f2807b03c4584821b0641009e01385db17e9009e08b80270abe00f2013c01f04ba009a01ec03d0752009a02ad17107bd009e01380548207244c8dd91da804f007c2ed803d0982131401385db003e221c6fc90d6804f325c0138c3d0bce054a062c1ed171100f6062803d24b9031601e80558bb621f201ec5db171210742ed84b9098a1304261803d091e01540b380c50c12176c1e9903306c6435c0818c070266050640c82e70fad03168d28c19010b155405140558986176c1e98169007a176c0a98555010a123c260841d0b7603142f6870f0e2a1b8c30885bf0b8601542c48141061232ec50d8a3b035905a601e8167803e097201ec5e70bb6178401e41658bb6059201ec165234a155401e4165803e221a01ec4c3098210740b2843d007a054c619416589ae2fec60b815386c62b220a6cdcd03fe07c466d8de5007e425469c82411bf9050606c82890449034e2c88c94803f179400f852101a504664ea84c1138d045e2ed8b88820f041c4e184bb139d041e25c84c1138104163d78c150fc9) (ReplayFast.packedGroup 6 0xc2c0bb80610b960a8204dcce303f237aa04bc00b012e026602f801c812f0154400409380161fba044c09303da002c04480488127002c3fa405f83da017a048c81900164092046c0550091022e03c801c80fb15248da844e80d3102c3ab839f073237ca032c0691e0e0c3c0c282a7061600e424b8065060e060407280e3011a01f4226812b0412175c296856100520794040c091010101a61878185208200e2032c30f030a01941878185012e0c3c049808b04aa0c3c08d8185060e42e47ca830f060e01a40208331054e03ac18380390bb6025603580070025022e187811b09b20614183830b011602546a984b108d6142c2308257089e08e40148208812b0c3c0c280950a1e025e28682ca812b0c3c049c185061e0a9c01c808d892e1754057408b87ba0544071827680a70c2c0294089898a0c343ba40878ffa0b7c411408580060112039c01b00e50086010801d010a200a03ec497208201f4088402180060084401800b05be1f9a042c00b05b21f9a041c01d0006008202ec0910043020400bc30d00ba1eb400b80211d1d005e3b785d90aae1e7c3d385d50f5e005c07a4021807200842ea87ae8043015c3d585530f4e164404080570f560c2c182878f0f2e00843ca40178be21dbc397853108a6132c3a6879b092e10b4288902d02361364216908b09fa11ac0088017077204a2040c00b230101fe005811e80f3002c4e9405d801601e2019c00b0065014e0288742808b3ee479582ba8083175401c401d80fe007201dc5610091007600e8b89001f176402087e10076003c58887d8801f01043f0801d0f2201143ed803b08261f940078203099e077c2eb87dc808b00ec00780410fc21f3c20e84190fb21f4424b925a80771f9400780410fc200ec3ed80810aa629fc21e87dc807700743c8800f00821f843f285d70fba077c02c8a7f06a6057a00ec053003a156c3ee401d80a617643f287cf00821f8400e87d9083a29fc21e401d80a61f3c00780410fc21f9424b801d0fb6156c3ee85d9089a1f541a983fc803b003c02984970f9e01043f087e50102496c20c87d0801f1f4c01d80530fca1f4c02087e10f9e003c3ed835709760c5c3eb83090f960c3c02287b0801f02143e987cf230e1f5421f85530fba00743ea80410fc21f943eb906d001e2fa200ec7cf0faa010400e87dd0fca01043f087df00ba02e428f86db0e02002c15f87c8803b020c00e408580a61f4c18b8009097612546ff87d680a7014c3f14081892e176404085530fb9020692d85bb087a133c0d4906c80ff014c2ea87e2808b1f3418c80fb008a162465d87de80fb055481840578abe157402b407b8ac600e2032c497007101768bc91bb0171014e2f58038809f020400187d48093002c024403980fe00e2023c07d0ff9010600587c90072092c2b187908077131c3e84019807600640028ee50e8e1e4a01dc03b00320014772878280770064002803b03ea3c446ef403b9e72001401d8cd303fe0ae46e3403b83e207e415c8cca806f2c54587858b16250066027801880630c241974005809e001400cc61d0091001602b8085000a48b4027801900620c1400a91b706161e3a018c01900ae0214002922d009e26440188e051c2637548db807b04b600ec12b83070bb2175c09781e703d2391c00d8029005a08a405880bd008204941c689db1c6a0c3c2e683fb007e04e404b8ce71b4210b427d80370196402c0294031800a013c00a80310032015c0428005245a0c24183803b003634cc04a80b10bae07a201dc97912f60b644be403180ae175c0f3401980ba015a002d22d009e01944c3861d060a00647638f3304e2001401481ff0616444c14f91df1d7600c406f803a8033013c03289870c3a0c14043804703f60064002c987009e001200cd22d009e01944c3861d060a4824102827f0032339a002c30d1baa00145454047809e261c30e83051c26011c5454087a45a013c03289870c3a0c141008e13025e00665458581003101960428065040207fc02e8dce810b175c8a7406580ca175c0f381e9003602c4036406599be07ec665805d8bae4532027c5d500b9012651f8064808316442c689d880630c3418281388013021418680410062002415e8019009204f44d382db0ac60292024c04100120b7c16c80490ac6002416c82df01850106042808b00620c24004808700820b7c16c804901de03e43ef828922161a0c33486e7048a03c434e85530ab6013a020c087010a022c018830900120af400c814b019e04f409f89a705b6087c05285610ab619dc07b81a30081021e18680848093002415e8031003204ec001811880630214024830d001200c409e82dd05b6269c2b080a4806300c4042808d0126022c1848cbb0b120c3400482d9185603bc05186f68063021404680310126119c186808700110126042808d0062024c233830d00120124043c0f905b2033a024c085011a022c11d809306120c341dc810b0012021c16c80ef02de012434184130cad021e0428031061a002409e82dd0baa269a018c0850612024c00480870006026400480310cce0b640a24087810e00240a582df0169021e00480310cce0b7c05d40318012023404d80888013021400580b70016028417382e50062027400485610d5d002600580a105ca027417380310116068c004855b018d002604580a10016))) (q (q (ReplayFast.packedGroup 6 0x14e04783e507c60d4c20980a9024a02c419691d300de0c3c04f805d0146007c00e8053102e0f1c3dd4055814a00f403d844d000302cc01680c1070e00a45f8805f0002018c0614001816600b4060838700be036c058832d00ca000c0258029003604e4087800100820a52025c02d0166151c06080b101ca037402f804b17e214b402a80e3002e002c0f480808097030400b805b24b6012c0bf80768097015c05480e501ba017c0208055016602c427d804b00e2113c034806f1fe6245c117874e8097012c0458cf7014233f2045c02b0046396a038c017014d016e06080e501ba017c020805501ae038c05980b1005a00a400d856906da2d5c2e685b90afa024422780b30152024c00b80b123ca056c922800b06660c0c0028015003e016a02ac04100e2000c02a807780ee113a03ac01f102e0b64575405580e202cc054800302fe13ec227805500d212e4045407181ca0374059802d007a2fc402f80b7070d018e01e8bf1005a006c02080c10152002c03a8309065e004c03280630a3205fc74b40638036002c0208309065e00f45f8802d018201d4054801300ca01c4014807b018e018a03acfe500e9031e05b80c3085e00b47f28309015202dc01e800b00822fc400d832f00263a5c03240c3805a02dc7f2803d01862fc421d80b101c2002c184832d00ca0104062c0a90025030e20080b70806010405980bd00362fc400581211d2e0ccc23c80650612004a03acb510a2100e603a80388183175c01c40b78ab600e202cc0b70636296c52b805914a902ae055844e817f025c00e8b911716021c55d8b8d02fa1644155851b08aa404201dc039002e01242b18039002e0074024800b008e00ec030855b01820b643fc80c301521fc404c80bb0baa02e40e980bf1001030e00587ef004201640208800818300e400b80490ab6011c00e803b00c2207c0608815004201640208826818300e400b80490ab6207c023800b0152205c04c80bb0baa02e40e98827017f395c6c68459087900ee01c8017007501860058060806f00dc32d8af0801f003c01081a6817717bc01c408d816602f4201808c810f005c043801c817302a48b8844c816f28dc51e8059147102d640a80b505b229e453a8a730132441c28d817a816b20545728ae115be026428d80ed221102be01c88150016005c2ec8a12813b005c005866a8003000459a809d1955029600b8048811b11dc037407d997a0b14671406580ca01f4671802f1c6901f604d809d19cd01967168ce1006638a202ec4b9029101560a7818480a7222434388850e62220a025ce591cc200cc67d40438072125c226804b00720c2c1b1849700ca146403e902d008600e41a985d70bb6007425f8054808700e4021925b00ea1132025c0390616125c2ea80650a2601f428c8307015e02d4052823d09c6113c20f808d009601dc2a9856100a60c7402e40b58072125c2ae804a815f057c01c40a58072175405240aba1921132054c5d90071029e08284d30181029628980bf012502360348043089a023448b40a3803e2192035c38f00d502861ca806a813b0e4c035409b872201aa04cc37700d5025e241806a8127129427e4043896a010a048c3b9008502362758042811309f419940478016011a022c2d90089021e005867881071074035407f823a4212009c06b0d8e00d443d911504c5003e007801280df12bc02140698962010a033c47f00d501863fb82d91039017e030806a80a30da40288f8100dd01563c084410eea1e143c382ab0211014e126874e809f001400a4045800a020a021c0170122007200bc003000a005a01fc39b00d500ce1cc806a805f0e7c035402b874201aa011c39700d500861ab806a80332c2c2c88b06801f003c2ca858b1931004e646868b191d003e0698c92801b003c5be8003001a2a0a007c0051395003600582d915dd001604c830b03da002c006922d00261874182800f000a0b8c16f801903ce078c13f85810046154c410881d010e209c00380210f6a163417b402397422e8c5458b251402412c5cf401981320c2c006819303da002c006922d0132004c30e83050086003c00282df000e1ed40118dcb1bf607fc69b803f19b1004e0f6808c801b0034005801901310036015802f000a0b7c3bc8659000a0b7c0198553103e07b40468827001e002c043806b001a206c06885d9102d0036019855300d600bc009800505be176424b800d22ea0fb2019c1ed001e3a3a017c005061a092a009c01306f100ae00282e30065004e02f80f300260aec00e40138226004c183830b000a017c0f6808d001e0b7c5c485d714b6295c52f8a430392184c157831f0599004e0f6802b000a3af405483050a5a011401785530bde17641c4801300d500be0f6800f0542023400282e300162a2c0178066808b07b49174043801e010c0f682a08087017c185801c801f001417180330132003c00282df0aae207403585d9103e45d4021830b0f69006602a861c802701a41618158801f0014171855d0065001603f80970be20014009805f001d004e06280058072004c1828004802707b402240058112001424b800b061a1972002c0970be2002c19782b10bb2013c0f685d7000a11340e99171000e1fa43fc801f00260ddc383809b229e0772002c0890bae0ac42ec804f03da002c049847f000a00640fa82bb00a6) (ReplayFast.packedGroup 5 0x10415e88d100360fb4106807c800f005405b80b90152000405e803d00f6010400b803b1d26001c15e88d100360fb410681eb00fa00bc001801f00260b142138fa71b11001e000803b080a01ec74980b7017202a402080170016234400d8019003e38e400680070b222bd200cc00b0036000401d808d00f63a4c05b80b90152010400c8af315862c5426d83370632009c55683070c2d0066005800100760234202807b1d2602dc05c80a9007a0104014802d15da220426d80191cbd00b600580010076023405480b7005a0cdc55f881709b610f2016c017001600f405b807b0082170c37b86cf089a0d4c8428abf0d0a0c1c02c83c713e500a60058800802b02dc05c800100f6005401d8e9307fe023472d84a71ca9005602080b70172002c000801b002a005c01e807b08264034011c00b0a22011c3fb880106b61fe200dc0a903a500566c782c5058e38d40448df68013000c0048021015d004e04b801d010e004c05f82d915f601fc57e401396020b645c84003902e00340038009210a0474001401180ce003e05a809c8013205c57682d91501001e40b803915e50006054800f0012003c00380b7071600f4020800b000205fc01883090026448c04a4001816e0e2c00780070082002c000811b03d600f40c0846101c6037410b805100bd003e00380b7007a01ec00b800f030a046c0058011015a00a407180dd089e010c0f5804d042d003e0ad844e800f039400383090301001e03d800b00820cbc0938e93016e0e2c0208017003a001c00f9029102d000e57a82d9150d00060078bf1000600040074005802a008c01580a119c500065f88001003600f40368004802b339471980331c7d0016197803b000a00ac050804f19c500161978005002a008e67380231c69003e000801b00be01b4746803d041a003c0b0832f018a00b2007c05f0076083403d8215010a16bc00780370dde394c7268df50a6a2c345cd82d9153100de2d780a11c32393c2de81a700ce02a401b881700730b64542400f8b5e01ac01f800f1cb90006014800100f601ca009c013005b00b471a8e3f00d638b2016c02d1c66026c715402d807e028471440298002038401d804b0a320214012c047003a020c03c40018002006c012830500520c244784025808200946908008804b00e4000802d004a02c406080b317e20e1c02f8309009211c4066404981523afa01cc001000700f418280488003002c01680a5007a01ec00080ab0096029401e807b0002000c32380770082029401e807b015200a4092800301620cb4059802d01820e1c27d8053007200ec023801d000e020c03a4039814a01ec01e803900a9)) (q (ReplayFast.packedGroup 3 0x207441380990a36164409a85be800302a40028003016e010400b8001003a01e402280071002135c3f84001800602dc00280010082144c2678007808a200421e87f8800b005c03d80468007005c03d84130002146401240018016004c00b804100f602dc01e800301520024008800f0002234405e84d9024e011c00e806300c207ac010874710021fe403f87e88007000401e80b700f6010400b80a90172001c00588d10036113c2268f0706a600340018035000a3a4c00f4013a01a0002006c00106121362003c0b7015200f403d8041002e00540038413007e003400580030046004a006c015000e00ac05b80b90002) (ReplayFast.packedGroup 0 0x2ec052800b0152000440b8005000600f405b8041103e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28606 : (runProg 6 (evenMask 217) (s28606,get4 s28606 0) p28606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h94 h96 h100 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s28606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4812 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z987 28),(R Z5245 u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),Z5730,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u123 Z3256 123),Z7652,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4889 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5384,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z5847,Z2245,Z2245⟩,Z3591⟩,⟨⟨Z476,Z4970,Z476,Z476⟩,⟨Z1487,Z5491,Z1487,Z1487⟩,⟨Z2459,Z6884,Z2459,Z2459⟩,Z3835⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5063,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1805,(R Z5625 u96 96),Z1805,Z1805⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7258,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5276,Z1044,Z1044⟩,⟨Z2053,Z5768,Z2053,Z2053⟩,⟨Z3375,Z7714,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z306 7),(R Z4908 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u96 96),(R Z5419 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5868,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3649⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4990 u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1574,(R Z5515 u96 96),Z1574,Z1574⟩,⟨Z2560,Z6924,Z2560,Z2560⟩,Z3882⟩,⟨⟨Z879,(R Z5102 u96 96),Z879,Z879⟩,⟨Z1836,(R Z5650 u96 96),Z1836,Z1836⟩,⟨Z2852,Z7366,Z2852,Z2852⟩,(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4853 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5326,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3445,Z7788,Z3445,Z3445⟩⟩,⟨⟨Z334,Z4930,Z334,Z334⟩,⟨(R u28 Z1343 28),(R Z5439 u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6775,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3729⟩,⟨⟨(R Z651 u79 79),Z5012,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1659,Z5559,Z1659,Z1659⟩,⟨(R u123 (R u116 Z2644 116) 123),Z7002,(R u123 (R u116 Z2644 116) 123),(R u123 (R u116 Z2644 116) 123)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z911,Z5149,Z911,Z911⟩,⟨Z1914,(R Z5678 u100 100),Z1914,Z1914⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7483,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4871 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5352 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u59 59),Z5818,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3521,Z7843,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z367 71),(R Z4953 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1401 28),Z5468,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2423,Z6848,Z2423,Z2423⟩,Z3801⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5600 u96 96),Z1746,Z1746⟩,⟨(R u116 Z2707 116),Z7075,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z4416⟩,⟨⟨Z958,Z5190,Z958,Z958⟩,⟨(R Z1973 u118 118),(R Z5703 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7563,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩,(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4819 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1002,Z5258,Z1002,Z1002⟩,⟨(R u71 Z2018 71),Z5742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z7659,Z3318,Z3318⟩⟩,⟨⟨Z267,(R (R Z4893 u12 12) u76 76),Z267,Z267⟩,⟨Z1197,Z5390,Z1197,Z1197⟩,⟨Z2253,Z5851,Z2253,Z2253⟩,Z3610⟩,⟨⟨(R Z487 u76 76),Z4974,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5497,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2485,Z6888,Z2485,Z2485⟩,Z3841⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z5075 u96 96),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1815 u100 100),(R Z5631 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2825,Z7265,Z2825,Z2825⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z5310,Z1056,Z1056⟩,⟨Z2059,Z5772,Z2059,Z2059⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z316 7),Z4914,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u96 96),Z5426,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2304 46),Z6713,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3663⟩,⟨⟨Z599,(R Z4994 u100 100),Z599,Z599⟩,⟨Z1579,(R Z5531 u100 100),Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),Z6937,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3927 u100 100)⟩,⟨⟨Z887,(R (R Z5115 u96 96) u100 100),Z887,Z887⟩,⟨Z1894,(R Z5656 u100 100),Z1894,Z1894⟩,⟨Z2864,Z7419,Z2864,Z2864⟩,(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4859 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5340 u96 96) u100 100),Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z5794,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3472,Z7795,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R Z4940 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R Z5444 u100 100),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6795,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3757⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨(R u1 Z1675 1),Z5571,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u123 (R u116 Z2648 116) 123),Z7008,(R u123 (R u116 Z2648 116) 123),(R u123 (R u116 Z2648 116) 123)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z926,Z5156,Z926,Z926⟩,⟨Z1922,(R Z5683 u100 100),Z1922,Z1922⟩,⟨Z2914,Z7508,Z2914,Z2914⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4875 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1146 7),Z5366,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u123 Z2221 123),Z5822,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3531⟩,⟨⟨Z386,Z4958,Z386,Z386⟩,⟨(R u28 Z1409 28),Z5472,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2428,Z6853,Z2428,Z2428⟩,Z3818⟩,⟨⟨(R u7 Z719 7),Z5040,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),(R Z5607 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7148,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z4716⟩,⟨⟨Z968,Z5201,Z968,Z968⟩,⟨Z1977,(R Z5707 u100 100),Z1977,Z1977⟩,⟨(R u123 Z3069 123),Z7597,(R u123 Z3069 123),(R u123 Z3069 123)⟩,(R (R (R Z4800 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1009 116),Z5267,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u71 Z2023 71),Z5753,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7698,Z3335,Z3335⟩⟩,⟨⟨Z289,(R (R Z4899 u12 12) u76 76),Z289,Z289⟩,⟨Z1204,Z5399,Z1204,Z1204⟩,⟨(R Z2268 u12 12),Z5856,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3616⟩,⟨⟨(R Z492 u76 76),(R Z4981 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5504,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6893,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),Z5087,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5635 u96 96),Z1820,Z1820⟩,⟨Z2830,Z7287,Z2830,Z2830⟩,(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4842 u12 12) u76 76) u100 100),Z35,Z35⟩,⟨Z1070,Z5318,Z1070,Z1070⟩,⟨Z2072,Z5780,Z2072,Z2072⟩,⟨Z3410,Z7775,Z3410,Z3410⟩⟩,⟨⟨(R u71 Z321 71),Z4919,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R (R Z5431 u96 96) u100 100),Z1288,Z1288⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6719,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3689⟩,⟨⟨Z625,Z5002,Z625,Z625⟩,⟨(R (R Z1603 u79 79) u96 96),Z5538,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,Z6950,Z2613,Z2613⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z894,(R Z5126 u96 96),Z894,Z894⟩,⟨Z1899,(R Z5664 u100 100),Z1899,Z1899⟩,⟨Z2873,Z7454,Z2873,Z2873⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4863 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1113 94),(R Z5344 u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5800,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z343 7),Z4944,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u123 Z1385 123),Z5456,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,Z3778⟩,⟨⟨Z680,Z5020,Z680,Z680⟩,⟨(R (R Z1706 u105 105) u113 113),Z5586,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u116 Z2693 116),Z7033,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4172⟩,⟨⟨Z942,Z5172,Z942,Z942⟩,⟨Z1928,(R Z5691 u100 100),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7531,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4881 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1161 71),Z5375,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u123 Z2232 123),Z5833,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3547⟩,⟨⟨Z410,Z4962,Z410,Z410⟩,⟨Z1458,Z5477,Z1458,Z1458⟩,⟨Z2439,Z6859,Z2439,Z2439⟩,Z3824⟩,⟨⟨(R u7 Z725 7),Z5046,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R Z5611 u96 96),Z1763,Z1763⟩,⟨Z2719,Z7218,Z2719,Z2719⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5215,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1987 7),Z5712,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,Z7604,Z3211,Z3211⟩,(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z2042,Z5761,Z2042,Z2042⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨Z297,(R (R Z4903 u12 12) u76 76),Z297,Z297⟩,⟨Z1215,Z5409,Z1215,Z1215⟩,⟨(R Z2289 u100 100),Z5861,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3642⟩,⟨⟨(R Z517 u12 12),(R Z4985 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1557,(R (R Z5509 u96 96) u100 100),Z1557,Z1557⟩,⟨(R (R Z2506 u110 110) u128 128),Z6897,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3868⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5092,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1827,(R Z5642 u96 96),Z1827,Z1827⟩,⟨Z2848,Z7300,Z2848,Z2848⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4849 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z5322,Z1075,Z1075⟩,⟨(R Z2079 u100 100),Z5784,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3427,Z7781,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),(R Z4925 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1331 94),(R Z5435 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6732,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3708⟩,⟨⟨(R Z646 u79 79),Z5007,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u28 Z1612 28),Z5549,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6985,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨Z904,Z5141,Z904,Z904⟩,⟨Z1905,(R Z5671 u100 100),Z1905,Z1905⟩,⟨Z2877,Z7460,Z2877,Z2877⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4867 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5348 u96 96),Z1129,Z1129⟩,⟨Z2196,Z5812,Z2196,Z2196⟩,⟨Z3505,Z7824,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),Z4948,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1395 28),Z5464,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2408,Z6830,Z2408,Z2408⟩,Z3784⟩,⟨⟨Z689,Z5031,Z689,Z689⟩,⟨Z1729,(R (R Z5591 u96 96) u100 100),Z1729,Z1729⟩,⟨(R u116 Z2699 116),Z7064,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z4234⟩,⟨⟨Z947,Z5183,Z947,Z947⟩,⟨Z1954,(R Z5698 u100 100),Z1954,Z1954⟩,⟨(R u123 (R u121 Z3047 121) 123),Z7538,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4885 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5379,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u105 105),Z5843,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3566⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4966 u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5482,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u79 79),Z6874,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3828⟩,⟨⟨(R Z779 u12 12),Z5057,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1787,(R Z5615 u96 96),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z7239,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4738 u12 12) u76 76) u96 96)⟩,⟨⟨(R u28 Z978 28),Z5234,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),Z5717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7627,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R (R Z4808 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z5246 u96 96),Z997,Z997⟩,⟨(R u71 Z2012 71),Z5731,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3257,Z7655,Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4890 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5385,Z1182,Z1182⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,Z3594⟩,⟨⟨Z484,Z4971,Z484,Z484⟩,⟨(R (R Z1499 u89 89) u125 125),Z5492,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2461,Z6885,Z2461,Z2461⟩,Z3837⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5066,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1808,(R Z5626 u96 96),Z1808,Z1808⟩,⟨(R (R Z2769 u118 118) u125 125),Z7261,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4835 u12 12) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨Z2054,Z5769,Z2054,Z2054⟩,⟨Z3378,Z7715,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z308 7),Z4910,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1231,Z5421,Z1231,Z1231⟩,⟨(R (R Z2294 u76 76) u100 100),Z5869,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3651⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4991 u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1575,(R Z5516 u96 96),Z1575,Z1575⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6925,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨Z882,Z5105,Z882,Z882⟩,⟨(R Z1839 u52 52),(R Z5652 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2853,Z7367,Z2853,Z2853⟩,(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4855 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5327 u96 96),Z1088,Z1088⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,⟨Z3446,Z7790,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),(R Z5440 u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6789,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3742⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z7004,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z913,Z5150,Z913,Z913⟩,⟨Z1919,(R Z5679 u100 100),Z1919,Z1919⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7485,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4872 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5353 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u59 59),Z5819,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3524⟩,⟨⟨(R u71 Z368 71),Z4955,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1403 28),Z5469,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2425,Z6849,Z2425,Z2425⟩,Z3803⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5601 u96 96),Z1755,Z1755⟩,⟨(R u116 Z2710 116),Z7078,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R Z4469 u100 100)⟩,⟨⟨Z964,Z5191,Z964,Z964⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5704 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7579,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩,(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4820 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1003 116),Z5260,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2019 71),Z5745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7682,Z3322,Z3322⟩⟩,⟨⟨Z268,(R (R Z4894 u12 12) u76 76),Z268,Z268⟩,⟨Z1198,Z5393,Z1198,Z1198⟩,⟨Z2254,Z5852,Z2254,Z2254⟩,Z3611⟩,⟨⟨(R Z488 u76 76),Z4977,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5498,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2487,Z6889,Z2487,Z2487⟩,Z3854⟩,⟨⟨Z811,Z5078,Z811,Z811⟩,⟨(R Z1816 u100 100),(R Z5632 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2826,Z7268,Z2826,Z2826⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5314 u96 96),Z1058,Z1058⟩,⟨Z2064,Z5773,Z2064,Z2064⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z317 7),Z4915,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z5427,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,Z3665⟩,⟨⟨Z609,(R Z4995 u100 100),Z609,Z609⟩,⟨Z1592,Z5534,Z1592,Z1592⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3978 u12 12) u76 76)⟩,⟨⟨Z888,(R Z5117 u96 96),Z888,Z888⟩,⟨Z1895,(R Z5658 u100 100),Z1895,Z1895⟩,⟨Z2865,Z7440,Z2865,Z2865⟩,(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4860 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1104 94),(R Z5341 u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2177,Z5796,Z2177,Z2177⟩,⟨Z3473,Z7798,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z340 7),Z4941,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5447 u100 100),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6802,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3763⟩,⟨⟨Z663,Z5017,Z663,Z663⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z7018,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z938,Z5160,Z938,Z938⟩,⟨Z1923,(R Z5685 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2923 116),Z7513,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4876 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z5371,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z5826,Z2222,Z2222⟩,Z3534⟩,⟨⟨Z387,Z4959,Z387,Z387⟩,⟨(R u28 Z1412 28),Z5474,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2429,Z6855,Z2429,Z2429⟩,Z3821⟩,⟨⟨(R u7 Z720 7),Z5041,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),(R Z5608 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7158,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,Z4724⟩,⟨⟨Z969,Z5208,Z969,Z969⟩,⟨(R u7 Z1981 7),Z5708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7598,Z3071,Z3071⟩,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1012 116),Z5268,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨Z3351,Z7701,Z3351,Z3351⟩⟩,⟨⟨Z291,(R (R Z4900 u12 12) u76 76),Z291,Z291⟩,⟨Z1205,Z5400,Z1205,Z1205⟩,⟨Z2269,Z5857,Z2269,Z2269⟩,Z3617⟩,⟨⟨Z493,(R Z4982 u96 96),Z493,Z493⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u128 128),Z6894,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),Z5088,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5636 u96 96),Z1822,Z1822⟩,⟨Z2833,Z7296,Z2833,Z2833⟩,(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z5319,Z1072,Z1072⟩,⟨Z2076,Z5781,Z2076,Z2076⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z322 71),Z4921,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),(R Z5432 u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6720,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3690⟩,⟨⟨Z632,Z5003,Z632,Z632⟩,⟨(R (R Z1604 u79 79) u96 96),Z5541,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2629,Z6955,Z2629,Z2629⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5134 u100 100),Z899,Z899⟩,⟨Z1900,(R Z5665 u100 100),Z1900,Z1900⟩,⟨Z2874,Z7456,Z2874,Z2874⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4864 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u94 Z1116 94),(R Z5345 u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨Z3500,Z7814,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u123 Z1386 123),Z5457,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2404,Z6814,Z2404,Z2404⟩,Z3780⟩,⟨⟨(R u94 Z681 94),Z5021,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1712,(R (R Z5587 u96 96) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2694 116),Z7059,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4176⟩,⟨⟨Z943,Z5174,Z943,Z943⟩,⟨Z1931,(R Z5692 u100 100),Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7532,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4882 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2233,Z5836,Z2233,Z2233⟩,Z3548⟩,⟨⟨(R u65 Z415 65),Z4963,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5478,Z1461,Z1461⟩,⟨Z2441,Z6864,Z2441,Z2441⟩,Z3825⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨(R Z1764 u100 100),(R Z5612 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z7220,Z2735,Z2735⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z973,Z5217,Z973,Z973⟩,⟨(R u7 Z1990 7),Z5713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,Z7605,Z3231,Z3231⟩,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5273,Z1027,Z1027⟩,⟨Z2044,Z5762,Z2044,Z2044⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨Z298,Z4904,Z298,Z298⟩,⟨Z1221,Z5410,Z1221,Z1221⟩,⟨(R (R Z2290 u76 76) u100 100),Z5862,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3644⟩,⟨⟨(R Z518 u12 12),(R Z4986 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1560,(R Z5510 u96 96),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3875⟩,⟨⟨Z864,Z5095,Z864,Z864⟩,⟨Z1829,(R Z5644 u96 96),Z1829,Z1829⟩,⟨Z2849,Z7303,Z2849,Z2849⟩,(R (R Z4757 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4850 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R Z2081 u100 100),Z5785,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3428,Z7783,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),Z4926,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z5436 u96 96),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6733,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3716⟩,⟨⟨(R Z647 u79 79),Z5008,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨(R (R Z2637 u52 52) u59 59),Z6987,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩,⟨⟨Z905,Z5143,Z905,Z905⟩,⟨Z1908,(R Z5672 u100 100),Z1908,Z1908⟩,⟨Z2878,Z7464,Z2878,Z2878⟩,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4868 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5349 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5815,Z2198,Z2198⟩,⟨Z3506,Z7827,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z364 71),Z4950,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1396 28),Z5465,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2413,Z6832,Z2413,Z2413⟩,Z3786⟩,⟨⟨(R u94 Z690 94),Z5032,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1735,(R (R Z5593 u96 96) u100 100),Z1735,Z1735⟩,⟨(R u116 Z2701 116),Z7071,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z4248⟩,⟨⟨Z948,Z5184,Z948,Z948⟩,⟨Z1957,(R Z5699 u100 100),Z1957,Z1957⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7548,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4886 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,Z3575⟩,⟨⟨Z440,(R Z4967 u100 100),Z440,Z440⟩,⟨(R u94 Z1475 94),Z5488,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2452 u79 79),Z6875,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3829⟩,⟨⟨(R Z780 u12 12),Z5058,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,(R Z5616 u96 96),Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z7241,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u28 Z981 28),(R (R Z5235 u96 96) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z5723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7634,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4816 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z5248 u100 100),Z999,Z999⟩,⟨(R u71 Z2013 71),Z5736,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7656,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4891 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5387,Z1193,Z1193⟩,⟨Z2248,Z5849,Z2248,Z2248⟩,Z3606⟩,⟨⟨Z485,Z4972,Z485,Z485⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5493,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2463,Z6886,Z2463,Z2463⟩,Z3839⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z5071,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R Z1813 u100 100),(R Z5628 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7262,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨Z2055,Z5770,Z2055,Z2055⟩,⟨Z3382,Z7723,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z314 7),Z4911,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u96 96),Z5424,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,Z3658⟩,⟨⟨(R Z543 u76 76),(R Z4992 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1576,(R Z5519 u96 96),Z1576,Z1576⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6928,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3884⟩,⟨⟨Z885,Z5108,Z885,Z885⟩,⟨Z1871,(R Z5653 u100 100),Z1871,Z1871⟩,⟨Z2854,Z7373,Z2854,Z2854⟩,(R (R Z4762 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4856 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5330,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2141 46),Z5791,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3469,Z7791,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z337 7),Z4937,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),(R Z5441 u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6793,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3754⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨(R u1 Z1666 1),Z5564,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z7005,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z915,Z5151,Z915,Z915⟩,⟨Z1920,(R Z5680 u100 100),Z1920,Z1920⟩,⟨(R u116 Z2910 116),Z7490,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4873 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5356 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2214 u59 59),Z5820,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3525⟩,⟨⟨(R u71 Z369 71),Z4956,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1405 28),Z5470,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2426,Z6851,Z2426,Z2426⟩,Z3805⟩,⟨⟨(R u7 Z714 7),Z5038,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5604 u96 96),Z1756,Z1756⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7137,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4500 u100 100)⟩,⟨⟨Z966,(R Z5196 u100 100),Z966,Z966⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5705 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3059 121) 123),Z7581,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩,(R (R Z4798 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4824 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 Z1006 116),Z5263,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z7684,Z3326,Z3326⟩⟩,⟨⟨Z270,(R (R Z4896 u12 12) u76 76),Z270,Z270⟩,⟨Z1200,Z5397,Z1200,Z1200⟩,⟨Z2256,Z5853,Z2256,Z2256⟩,Z3613⟩,⟨⟨(R Z489 u76 76),Z4978,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5500,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2489,Z6890,Z2489,Z2489⟩,Z3858⟩,⟨⟨(R u1 Z814 1),Z5081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R Z5633 u96 96),Z1817,Z1817⟩,⟨Z2827,Z7273,Z2827,Z2827⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,Z5316,Z1062,Z1062⟩,⟨Z2070,Z5777,Z2070,Z2070⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z318 71),Z4916,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5428,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,Z3666⟩,⟨⟨Z615,(R Z5000 u100 100),Z615,Z615⟩,⟨(R (R Z1600 u79 79) u96 96),Z5536,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u116 Z2602 116),Z6939,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3979 u12 12) u76 76)⟩,⟨⟨Z890,(R Z5120 u96 96),Z890,Z890⟩,⟨Z1897,(R Z5661 u100 100),Z1897,Z1897⟩,⟨Z2866,Z7441,Z2866,Z2866⟩,(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4861 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1107 94),(R Z5342 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z5797,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z341 7),Z4942,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1367 u59 59),(R Z5453 u100 100),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u46 Z2370 46),Z6807,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3775⟩,⟨⟨(R u46 Z665 46),Z5018,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1692 65),Z5576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u123 Z2657 123),Z7027,(R u123 Z2657 123),(R u123 Z2657 123)⟩,(R Z4144 u100 100)⟩,⟨⟨Z940,Z5163,Z940,Z940⟩,⟨Z1924,(R Z5686 u100 100),Z1924,Z1924⟩,⟨(R (R Z2928 u118 118) u128 128),Z7515,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R (R Z4786 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4877 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1149 7),Z5373,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u123 Z2223 123),Z5830,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),Z4960,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5475,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2430,Z6856,Z2430,Z2430⟩,Z3822⟩,⟨⟨(R u7 Z722 7),Z5043,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),(R Z5609 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7169,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,Z4732⟩,⟨⟨Z970,(R Z5209 u96 96),Z970,Z970⟩,⟨(R u7 Z1984 7),Z5710,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7600,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1015 116),Z5269,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2038,Z5757,Z2038,Z2038⟩,⟨Z3352,Z7702,Z3352,Z3352⟩⟩,⟨⟨Z294,(R (R Z4901 u12 12) u76 76),Z294,Z294⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨Z2274,Z5859,Z2274,Z2274⟩,Z3620⟩,⟨⟨(R Z514 u12 12),(R Z4983 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,Z5507,Z1554,Z1554⟩,⟨(R (R Z2504 u110 110) u128 128),Z6895,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5089 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5637 u96 96),Z1823,Z1823⟩,⟨Z2836,Z7298,Z2836,Z2836⟩,(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z5320,Z1073,Z1073⟩,⟨(R Z2077 u100 100),Z5782,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3424,Z7778,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z325 71),Z4922,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1302 28),(R Z5433 u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6722,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3691⟩,⟨⟨Z635,Z5005,Z635,Z635⟩,⟨(R Z1605 u79 79),Z5544,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2632,Z6978,Z2632,Z2632⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z901,(R Z5136 u100 100),Z901,Z901⟩,⟨Z1902,(R Z5668 u100 100),Z1902,Z1902⟩,⟨Z2875,Z7457,Z2875,Z2875⟩,(R (R (R Z4771 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4865 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 Z1119 94),(R Z5346 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2190,Z5806,Z2190,Z2190⟩,⟨Z3501,Z7819,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u123 Z1387 123),Z5458,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2405,Z6818,Z2405,Z2405⟩,Z3782⟩,⟨⟨(R u94 Z684 94),Z5029,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1724,(R (R Z5588 u96 96) u100 100),Z1724,Z1724⟩,⟨(R u116 Z2696 116),Z7060,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z4178⟩,⟨⟨Z944,Z5176,Z944,Z944⟩,⟨Z1937,(R Z5696 u100 100),Z1937,Z1937⟩,⟨(R u123 (R u121 Z3045 121) 123),Z7535,(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4883 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u123 Z2234 123),Z5837,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3550⟩,⟨⟨(R u65 Z418 65),Z4964,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5480,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u79 79),Z6865,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3826⟩,⟨⟨Z773,Z5052,Z773,Z773⟩,⟨Z1765,(R Z5613 u96 96),Z1765,Z1765⟩,⟨Z2738,Z7223,Z2738,Z2738⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),Z5221,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7608,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z5274,Z1030,Z1030⟩,⟨Z2047,Z5763,Z2047,Z2047⟩,⟨Z3359,Z7708,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z304 7),Z4905,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1227,Z5413,Z1227,Z1227⟩,⟨(R Z2291 u76 76),Z5864,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3645⟩,⟨⟨Z519,(R Z4987 u96 96),Z519,Z519⟩,⟨Z1563,(R Z5511 u96 96),Z1563,Z1563⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3880⟩,⟨⟨Z875,Z5100,Z875,Z875⟩,⟨Z1831,(R Z5646 u96 96),Z1831,Z1831⟩,⟨Z2850,Z7362,Z2850,Z2850⟩,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4851 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5324,Z1077,Z1077⟩,⟨(R Z2082 u100 100),Z5786,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3430,Z7786,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z332 71),Z4927,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5437 u96 96),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6757,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3719⟩,⟨⟨(R Z649 u79 79),Z5010,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u28 Z1623 28),Z5551,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6988,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z906,Z5144,Z906,Z906⟩,⟨Z1909,(R Z5673 u100 100),Z1909,Z1909⟩,⟨Z2888,Z7470,Z2888,Z2888⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4869 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5350 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z5816,Z2200,Z2200⟩,⟨Z3517,Z7829,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z365 71),Z4951,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1398 28),Z5466,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2417,Z6834,Z2417,Z2417⟩,Z3787⟩,⟨⟨(R u94 Z692 94),Z5034,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1743,(R (R Z5597 u96 96) u100 100),Z1743,Z1743⟩,⟨(R u116 Z2703 116),Z7073,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4294⟩,⟨⟨Z950,Z5185,Z950,Z950⟩,⟨Z1963,(R Z5701 u100 100),Z1963,Z1963⟩,⟨(R u123 (R u121 Z3055 121) 123),Z7557,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4887 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5381,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,Z3585⟩,⟨⟨Z459,Z4968,Z459,Z459⟩,⟨(R u94 Z1476 94),Z5489,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2453 u79 79),Z6878,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3830⟩,⟨⟨(R Z783 u12 12),(R Z5060 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,(R Z5620 u96 96),Z1790,Z1790⟩,⟨Z2761,Z7245,Z2761,Z2761⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z982,(R Z5237 u96 96),Z982,Z982⟩,⟨(R u7 Z1997 7),Z5726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u123 Z3254 123),Z7636,(R u123 Z3254 123),(R u123 Z3254 123)⟩,(R (R Z4810 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4817 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1000 116),(R Z5249 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2016 71),Z5737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7657,Z3317,Z3317⟩⟩,⟨⟨Z247,(R (R Z4892 u12 12) u76 76),Z247,Z247⟩,⟨Z1195,Z5389,Z1195,Z1195⟩,⟨Z2250,Z5850,Z2250,Z2250⟩,Z3609⟩,⟨⟨Z486,Z4973,Z486,Z486⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5496,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2472,Z6887,Z2472,Z2472⟩,Z3840⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5073,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1814 u100 100),(R Z5630 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7264,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z5292,Z1053,Z1053⟩,⟨Z2058,Z5771,Z2058,Z2058⟩,⟨Z3384,Z7727,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z315 7),Z4913,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u96 96),Z5425,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2297 46),Z5872,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3661⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4993 u100 100),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1578,(R Z5524 u100 100),Z1578,Z1578⟩,⟨(R (R Z2584 u52 52) u58 58),Z6935,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3885⟩,⟨⟨Z886,Z5114,Z886,Z886⟩,⟨Z1893,(R Z5655 u100 100),Z1893,Z1893⟩,⟨Z2855,Z7392,Z2855,Z2855⟩,(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4857 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5333,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2147 46),Z5793,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R Z4939 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R Z5442 u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6794,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3756⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u1 Z1672 1),Z5565,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u123 (R u116 Z2647 116) 123),Z7006,(R u123 (R u116 Z2647 116) 123),(R u123 (R u116 Z2647 116) 123)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z917,Z5155,Z917,Z917⟩,⟨Z1921,(R Z5682 u100 100),Z1921,Z1921⟩,⟨(R u116 Z2911 116),Z7497,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4874 u12 12) u76 76),Z164,Z164⟩,⟨(R u7 Z1145 7),Z5363,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z5821,Z2220,Z2220⟩,Z3527⟩,⟨⟨(R u71 Z370 71),Z4957,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1407 28),Z5471,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2427,Z6852,Z2427,Z2427⟩,Z3806⟩,⟨⟨(R u7 Z716 7),Z5039,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5606 u96 96),Z1757,Z1757⟩,⟨(R u116 Z2714 116),Z7141,(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z4619⟩,⟨⟨Z967,Z5198,Z967,Z967⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5706 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3060 121) 123),Z7584,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩,(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4825 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z5266,Z1008,Z1008⟩,⟨(R u71 Z2022 71),Z5752,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z7697,Z3328,Z3328⟩⟩,⟨⟨Z288,(R (R Z4897 u12 12) u76 76),Z288,Z288⟩,⟨Z1203,Z5398,Z1203,Z1203⟩,⟨Z2259,Z5854,Z2259,Z2259⟩,Z3615⟩,⟨⟨Z491,(R Z4980 u96 96),Z491,Z491⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5502,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2498,Z6892,Z2498,Z2498⟩,Z3859⟩,⟨⟨(R u1 Z817 1),Z5086,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5634 u96 96),Z1819,Z1819⟩,⟨Z2828,Z7274,Z2828,Z2828⟩,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5317,Z1067,Z1067⟩,⟨Z2071,Z5779,Z2071,Z2071⟩,⟨Z3390,Z7773,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z319 71),Z4917,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6717,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z621,(R Z5001 u100 100),Z621,Z621⟩,⟨(R (R Z1602 u79 79) u96 96),Z5537,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z6942,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,(R (R Z3980 u12 12) u76 76)⟩,⟨⟨Z892,(R Z5125 u96 96),Z892,Z892⟩,⟨Z1898,(R Z5662 u100 100),Z1898,Z1898⟩,⟨Z2872,Z7453,Z2872,Z2872⟩,(R (R Z4767 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4862 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5343 u96 96),Z1108,Z1108⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z5799,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3495,Z7802,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z342 7),Z4943,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,Z3776⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R u65 Z1698 65),Z5580,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z7031,Z2658,Z2658⟩,Z4170⟩,⟨⟨Z941,Z5165,Z941,Z941⟩,⟨Z1925,(R Z5689 u100 100),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4879 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1158 71),Z5374,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,Z3546⟩,⟨⟨(R u1 Z398 1),Z4961,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨Z2432,Z6858,Z2432,Z2432⟩,Z3823⟩,⟨⟨(R u7 Z723 7),Z5045,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R Z5610 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7206,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z971,Z5212,Z971,Z971⟩,⟨(R u7 Z1986 7),Z5711,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u123 (R u116 Z3105 116) 123),Z7601,(R u123 (R u116 Z3105 116) 123),(R u123 (R u116 Z3105 116) 123)⟩,(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1017 u92 92),Z5270,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2041,Z5759,Z2041,Z2041⟩,⟨Z3353,Z7704,Z3353,Z3353⟩⟩,⟨⟨Z295,(R (R Z4902 u12 12) u76 76),Z295,Z295⟩,⟨Z1207,Z5402,Z1207,Z1207⟩,⟨Z2280,Z5860,Z2280,Z2280⟩,Z3635⟩,⟨⟨(R Z515 u12 12),(R Z4984 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1556,Z5508,Z1556,Z1556⟩,⟨(R Z2505 u128 128),Z6896,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5090 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5641 u96 96),Z1825,Z1825⟩,⟨Z2839,Z7299,Z2839,Z2839⟩,(R (R (R Z4755 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z5321,Z1074,Z1074⟩,⟨(R Z2078 u100 100),Z5783,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3425,Z7779,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),(R Z4924 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5434 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6727,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3696⟩,⟨⟨Z644,Z5006,Z644,Z644⟩,⟨(R u28 Z1611 28),Z5548,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6983,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z903,Z5138,Z903,Z903⟩,⟨Z1903,(R Z5670 u100 100),Z1903,Z1903⟩,⟨Z2876,Z7458,Z2876,Z2876⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5347 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2194,Z5810,Z2194,Z2194⟩,⟨Z3503,Z7823,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z362 71),Z4947,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5462,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2407,Z6825,Z2407,Z2407⟩,Z3783⟩,⟨⟨(R u94 Z686 94),Z5030,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1726,(R (R Z5590 u96 96) u100 100),Z1726,Z1726⟩,⟨(R u116 Z2697 116),Z7061,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4186⟩,⟨⟨Z945,Z5177,Z945,Z945⟩,⟨Z1951,(R Z5697 u100 100),Z1951,Z1951⟩,⟨(R u123 (R u121 Z3046 121) 123),Z7536,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4884 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u123 Z2235 123),Z5842,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3564⟩,⟨⟨(R u65 Z424 65),Z4965,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5481,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2450 u79 79),Z6866,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3827⟩,⟨⟨Z774,Z5056,Z774,Z774⟩,⟨Z1773,(R Z5614 u96 96),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z7231,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z976,(R Z5222 u96 96),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7614,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R (R Z4807 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z305 7),Z4906,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u96 96),Z5417,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5866,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3647⟩,⟨⟨Z535,(R Z4989 u96 96),Z535,Z535⟩,⟨Z1566,(R Z5514 u96 96),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6923,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z877,Z5101,Z877,Z877⟩,⟨Z1833,(R Z5648 u96 96),Z1833,Z1833⟩,⟨Z2851,Z7365,Z2851,Z2851⟩,(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4852 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z5325,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5787,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,Z7787,Z3443,Z3443⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4929,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1342 28),(R Z5438 u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6764,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3722⟩,⟨⟨Z650,Z5011,Z650,Z650⟩,⟨(R (R Z1630 u30 30) u64 64),Z5558,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2639 u59 59),Z7001,(R Z2639 u59 59),(R Z2639 u59 59)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z910,Z5146,Z910,Z910⟩,⟨Z1911,(R Z5676 u100 100),Z1911,Z1911⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7479,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4870 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5351 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5817,Z2207,Z2207⟩,⟨Z3519,Z7831,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),Z4952,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1399 28),Z5467,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2418,Z6835,Z2418,Z2418⟩,Z3789⟩,⟨⟨(R u7 Z707 7),Z5035,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5598 u96 96),Z1744,Z1744⟩,⟨(R u116 Z2705 116),Z7074,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z4358⟩,⟨⟨Z952,Z5187,Z952,Z952⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5702 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z7561,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4888 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5383,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z5846,Z2244,Z2244⟩,Z3589⟩,⟨⟨Z473,Z4969,Z473,Z473⟩,⟨(R u94 Z1481 94),Z5490,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,Z6880,Z2454,Z2454⟩,Z3833⟩,⟨⟨Z799,(R Z5061 u100 100),Z799,Z799⟩,⟨Z1791,(R Z5624 u96 96),Z1791,Z1791⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7257,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),(R Z5240 u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),Z5727,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u123 Z3255 123),Z7639,(R u123 Z3255 123),(R u123 Z3255 123)⟩,(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28606 ok28606)
