import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41900 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244321) (lf 882809987549134910) (lf 155653)) (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 105015844192430) (lf 131953878499386) (lf 105015844192430) (lf 105015844192430)) (node (lf 1144036915530088654) (lf 972870986255499306) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 9150503887250951602216) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300482) (lf 125358553464916) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228259887) (lf 7896161321232462676012) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262184165550) (lf 6494001592850987663380) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (node (lf 65425170161703) (lf 8043735278220454035508) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 9150593984532266614870) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712122584) (lf 936833391868379162) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15235342531) (lf 7896161328929044070458) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 6493884492663606050824) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731785) (lf 3162463) (lf 2214731785) (lf 2214731785)) (node (lf 97318121824393) (lf 9150620980841263448104) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 128657491050586) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 6272568601973985820684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777031044749778962) (lf 92369177608216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11215841098488869093392) (lf 9150566939844758159404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 126459138850916) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 972858890352525332) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 9150620972045170425880) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 8634103146174271488052) (lf 8120623157) (lf 8120623157)) (node (lf 1008925627905638552) (lf 9371972930014716657754) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140204243140798) (lf 7969885240535582031904) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 8486322021404397453352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964839618) (lf 8855464078357723643962) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787))) (node (node (lf 7674638256168252833928) (lf 3424615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204227498147) (lf 8043618180232095678508) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 136354877866086) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 738667311682322444) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48929945346069) (lf 8043591147639215128600) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8412670172889455689804) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 7969759134248457289750) (lf 958565) (lf 958565))) (node (node (lf 6375612447) (lf 8855211860285916020764) (lf 6375612447) (lf 6375612447)) (node (lf 11585104751532957909034) (lf 128655075131446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489244826) (lf 9150639028225121796196) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 972867686445547556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92369178460297) (lf 3211591) (lf 92369178460297) (lf 92369178460297)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200178887) (lf 1917034) (lf 126458200178887) (lf 126458200178887)) (node (lf 125909316706469) (lf 747672311913824264) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 59926672416805) (lf 139649520484396) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573325) (lf 136353133035596) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114734823) (lf 8191327223218675843084) (lf 17114734823) (lf 17114734823))) (node (node (lf 119307280507029) (lf 117657945423896) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9150548947436481200212) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 7010483408616565243930) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 1532061) (lf 8633995060882726027318) (lf 1532061) (lf 1532061)) (node (lf 105785658228184424664121374) (lf 81372115697684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 8191210146121038413866) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 8191327250706466537534) (lf 548883)) (node (lf 12013854883) (lf 8412724189696705167388) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196298414) (lf 116560715481146) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 104461859881022) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647199) (lf 3490133) (lf 647199) (lf 647199)) (node (lf 3288670245) (lf 9150539916047970631720) (lf 3288670245) (lf 3288670245)) (node (lf 1053962173398212802) (lf 136353669906516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 6124985642184786214924) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3539325) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702699) (lf 8855392013067104190508) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 125358956118106) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 7969786154746709934100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404369013426501148690) (lf 8043735262827291246616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015642742935) (lf 9371900851529957670964) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498008) (lf 9371972927815693402198) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007723) (lf 6494001599448057430048) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8264916056523206393896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 8634031091878768312378) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 7969624018563054534664) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (node (lf 792726454291169416) (lf 7527082324569524437036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968260804) (lf 125359358771296) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196226605860028456) (lf 7453160222693544607756) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 100615582834835) (lf 8412471985918548705304) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 8486529189186280128556) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551708356) (lf 139653278580836) (lf 118761551708356) (lf 118761551708356)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091))) (node (node (lf 1279038238836817932) (lf 9372062965723380514840) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 3557105689) (lf 9372026952319524274228) (lf 3557105689) (lf 3557105689)) (node (lf 1117015867454554264) (lf 9372026973210245202010) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 9150422822457658785832) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8855473085556978401338) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264581) (lf 6493974564656153624584) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1812127763) (lf 3342697) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 9371783753541599313964) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 139653681234026) (lf 13893198023) (lf 13893198023)) (node (lf 7315742797) (lf 7969759128750899150860) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677910025) (lf 8412535036313332006936) (lf 1677910025) (lf 1677910025)) (node (lf 3557187603) (lf 8043618184630142189620) (lf 3557187603) (lf 3557187603)) (node (lf 122610110882003) (lf 8634058123372137234508) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 7453340372176197894166) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 8043591149838238384156) (lf 4228112407) (lf 4228112407)) (node (lf 12819325099) (lf 112162400469046) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 9150639029324633423974) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8191147093527231856678) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 819750800968704162) (lf 117659019165736) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909249589412) (lf 7231979435594699227144) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 46731190542357) (lf 3539315) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 125355869110316) (lf 11879686315) (lf 11879686315)) (node (lf 123709085556881) (lf 123159530176596) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734767) (lf 7969669061156398088212) (lf 17114734767) (lf 17114734767))) (node (node (lf 88520954912905) (lf 126454038577176) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716796102272647188) (lf 117659824472116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8191327264458147414166) (lf 8634103163766457532500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 6494019610548032061466) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521156264080) (lf 136349911810076) (lf 88521156264080) (lf 88521156264080)) (node (lf 102266662387868) (lf 9371909859828724056118) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025195727) (lf 82471627325462) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 972870984980430890) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 936856481612562500) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8855464061865049227292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 972888578441543754) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 7046766629) (lf 9150548923247225389096) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 125358687682646) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 8412679162496524402732) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 16174948529) (lf 8191210134026410508308) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073868947) (lf 9150548914451132366872) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 9371909858729212428340) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930391) (lf 9150666042126304673878) (lf 136904298930391) (lf 136904298930391)) (node (lf 208915397509228) (lf 7969759139746015428640) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 98967321215016) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910645915652) (lf 9150548933142830039098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 6124985639985762959368) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 8855247897879028072492) (lf 1400875) (lf 1400875)) (node (lf 114362968211596) (lf 136354475212896) (lf 114362968211596) (lf 114362968211596)) (node (lf 58830516477995) (lf 7010456379322219577356) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 100065759912082) (lf 94568200896536) (lf 100065759912082) (lf 100065759912082)) (node (lf 132503030833321) (lf 9371972904725949218860) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551593620) (lf 139653412798566) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 10805813403) (lf 8264898035527627112476) (lf 10805813403) (lf 10805813403)) (node (lf 1405152774043533336) (lf 1490998) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12765696389844703002698) (lf 9150612004428334268512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 7969759141945038684196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972293469110281) (lf 3244351) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 10847144912192706764834) (lf 116559507521576) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1468220762757849154) (lf 9372062984415078187066) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 59930430971973) (lf 6125057697579801018376) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 12013707411) (lf 3457387) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 117659287601196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695943) (lf 116561923440716) (lf 1695943) (lf 1695943)) (node (lf 7584194605) (lf 792710507210866700) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797333) (lf 9371765728147973521432) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 116560312827956) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 9150611993433217990732) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 7453367393773962166294) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022470681) (lf 102265050841116) (lf 18144022470681) (lf 18144022470681)) (node (lf 12550758555) (lf 123157516910646) (lf 12550758555) (lf 12550758555)) (node (lf 69825498701911) (lf 74775045931016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 855775195645329446) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652258) (lf 126455112319016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455107) (lf 126457528238156) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427989127239) (lf 7674728314962298044424) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 136350985551916) (lf 11879686309) (lf 11879686309)) (node (lf 1008921229322190992) (lf 131955623329876) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114685647) (lf 6125039689778361270292) (lf 17114685647) (lf 17114685647))) (node (node (lf 720660063086346376) (lf 139648178307096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148056213) (lf 128654940913716) (lf 12148056213) (lf 12148056213)) (node (lf 9076798001593970114710) (lf 9371981933915436531796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 7969849208440028119066) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1335331) (lf 117658213859356) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 112162668904506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862863) (lf 972865488697360416) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 8191246178216592326704) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 8191327260602071187536) (lf 1597603)) (node (lf 55528894308389) (lf 9371981903129110954012) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 118755511042136) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1140957193) (lf 3440987) (lf 1140957193) (lf 1140957193)) (node (lf 57727649128457) (lf 8486529186987256873000) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531386436) (lf 136353804124246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 7969660049559096819724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 30238650343447) (lf 85772107743256) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433767) (lf 9150548925446248644652) (lf 1433767) (lf 1433767)) (node (lf 12544308436063486623812) (lf 128657893703776) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958547) (lf 7674755343157132083220) (lf 958547) (lf 958547))) (node (node (lf 119859250946194) (lf 9371927857734559154200) (lf 119859250946194) (lf 119859250946194)) (node (lf 1107989974220062870) (lf 9371927873127721943092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 8855446081551400173658) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884496544902398014) (lf 7969849211738563002400) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 100066832859176) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 9371927876426256826426) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 666607518621007880) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940553) (lf 3457381) (lf 14026940553) (lf 14026940553)) (node (lf 10994736881380318601250) (lf 7527091331768779194412) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6376005711) (lf 131956697071716) (lf 6376005711) (lf 6376005711)) (node (lf 109412288167125515646877738) (lf 7010483400919983849484) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117659959222418) (lf 9150359763266782461976) (lf 117659959222418) (lf 117659959222418)) (node (lf 1080961229026328744) (lf 9371999926323713490988) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 136355548954736) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763))) (node (node (lf 720662262378037388) (lf 7895981168451274506268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115755) (lf 119858981978166) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 9372026976508780085344) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 792723701350400036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 756688309946753156) (lf 3547567) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 100616656707747) (lf 125355600674856) (lf 100616656707747) (lf 100616656707747)) (node (lf 12027736550504854511682) (lf 1785946) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 107598678076773038304280612) (lf 7010510420318724866056) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 125358016593996) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175161575) (lf 8191210129628363997196) (lf 16175161575) (lf 16175161575))) (node (node (lf 5972959257) (lf 9150422813661565763608) (lf 5972959257) (lf 5972959257)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 9371999943915899535436) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7969903249436533407766) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625473221738958618640) (lf 1277980) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451359) (lf 855760903269236748) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 999890383721447462) (lf 3195157) (lf 3195157)))) (node (node (node (lf 918820095555379332) (lf 3211601) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 139651667968076) (lf 129206375243971) (lf 129206375243971)) (node (lf 13208400238713586335814) (lf 7969903241739952013320) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 792728653582860428) (lf 8633995055385167888428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 1144046262452797646) (lf 7305649324896429572116) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 972865490711134344) (lf 123155503644696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309015) (lf 8633995059783214399540) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 8855419057754612645974) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147481) (lf 7969885237237047148570) (lf 8121147481) (lf 8121147481))) (node (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 96114251522628260181950494) (lf 123157785346106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973774) (lf 792724801734443046) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 972874283515314224) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 8191246185913173721150) (lf 286725)) (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 136351925076026) (lf 139650796044470) (lf 139650796044470)) (node (lf 1843297) (lf 936853183950094398) (lf 1843297) (lf 1843297))) (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 2751782921) (lf 7896161319033439420456) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576194228418) (lf 126458065109076) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 127008828350631) (lf 5682263784414951669772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 136353804124246) (lf 14698586323) (lf 14698586323)) (node (lf 1144042963649282222) (lf 7969741118750436147220) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 8265096207105371308084) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 8486529212276024311894) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712122584) (lf 8191327230915257237530) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 7527046293573482151976) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 8043735281518988918842) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 7231754255613330292744) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (node (lf 97318121808009) (lf 9150638995239772962856) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 131956025983066) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040680) (lf 6493929530858903093260) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10256777044238889312274) (lf 92369177608216) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 91882494582086001678942224) (lf 8412724198492798189612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 128658162139236) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007715) (lf 7010456384819777716246) (lf 1007715) (lf 1007715))) (node (node (lf 18143888187405) (lf 9371981900930087698456) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691323417) (lf 9150611980239078457396) (lf 3691323417) (lf 3691323417)) (node (lf 9150593986187843240088) (lf 9371981937213971415130) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162371) (lf 7969903254934091546656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 9150404808059149271080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954875284410613892) (lf 9150611983537613340730) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8634112179769926238370) (lf 7969669054559328321544) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 8412553061706957799468) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 139653412798566) (lf 14027448519) (lf 14027448519)) (node (lf 129207784521898) (lf 6494001588452941152268) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 18143619768329) (lf 9150395792063801491480) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 9150404814656219037748) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 8634031101774372962380) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 7305703369191469744150) (lf 958549) (lf 958549))) (node (node (lf 2080595991) (lf 9371720694350722990108) (lf 2080595991) (lf 2080595991)) (node (lf 11585104751532957909018) (lf 131953610063926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489179290) (lf 9150666049822886068324) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326217) (lf 999889284209819684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 100617059360931) (lf 139649252048936) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575865442498) (lf 1966192) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15369781444) (lf 7305703361494888349704) (lf 15369781444) (lf 15369781444))) (node (node (lf 15944596496403) (lf 3424627) (lf 15944596496403) (lf 15944596496403)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178595533) (lf 139651667968076) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175128783) (lf 972854492306014220) (lf 16175128783) (lf 16175128783))) (node (node (lf 88520954929289) (lf 119856968712216) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187621) (lf 139650057355316) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068439) (lf 9150566961834990714964) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 7969714100451206758426) (lf 16712130743) (lf 16712130743))) (node (node (lf 123705863938201) (lf 126454307012636) (lf 123705863938201) (lf 123705863938201)) (node (lf 1482925) (lf 9150539923744552026166) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424395685918) (lf 720658412006014998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 882798992432857130) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 972881980096708670) (lf 548899)) (node (lf 15235080355) (lf 8634085118581622439964) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 107760394764356) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3539285) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 9371900844932887904296) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 6272559594774731063308) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 126458467762266) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792527921232) (lf 792714905257377812) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 102814874558611) (lf 9150539907251877609496) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 8043744285419708792884) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 8855473100950141190230) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 7969741125347505913888) (lf 1007707) (lf 1007707)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 8633850937998068514856) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 9150539925943575281722) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 630578721601978376) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (node (lf 92919873962120) (lf 7896017206044386557996) (lf 92919873962120) (lf 92919873962120)) (node (lf 936861435992506508) (lf 126458870415456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 7674521151578461880332) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 9150341748868272947224) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 8634103141776224976940) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551708308) (lf 128658296356966) (lf 118761551708308) (lf 118761551708308)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 1279039888305586188) (lf 92369446043676) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8120606761) (lf 9372062981116543303732) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7010510435711887654948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098951421956) (lf 3506491) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 56628540153895) (lf 9371783751342576058408) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276964839556) (lf 9150639005135377612858) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139264549) (lf 7010483398720960593928) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 1409068) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 136355548954736) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 765688909446594572) (lf 7315742765) (lf 7315742765))) (node (node (lf 48929945346057) (lf 8486322012608304431128) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 9150422829054728552500) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 8486529206778466173004) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 7674701301061115166742) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 9150395794262824747036) (lf 6375596055) (lf 6375596055)) (node (lf 12819325083) (lf 116560447045686) (lf 12819325083) (lf 12819325083)) (node (lf 53332690034775) (lf 9372063008604333998182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 792724800862027814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887797121271134814221) (lf 3162443) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1035923583082487970) (lf 119858042454056) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12175256455500821782594) (lf 117661435084876) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369535652) (lf 7969849198544423469064) (lf 15369535652) (lf 15369535652))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 126455380754476) (lf 11611234469) (lf 11611234469)) (node (lf 132505178579089) (lf 125358553464916) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114685671) (lf 6125012668180596998164) (lf 17114685671) (lf 17114685671))) (node (node (lf 119307817394325) (lf 128653061865496) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170917) (lf 123157382692916) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571222) (lf 8855464092651374805076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7969759136447480545306) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108116120) (lf 139648446742556) (lf 123156108116120) (lf 123156108116120)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 972862189759823898) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7969849220534656024624) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 972885278631592004) (lf 1597573)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 126456320278586) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 972891876976427088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695919) (lf 3277145) (lf 1695919) (lf 1695919)) (node (lf 57727112224777) (lf 9150566937645734903848) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 7305577262904345001996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 8486466138791496826924) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 139652607492186) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16174940336) (lf 855765300040679444) (lf 16174940336) (lf 16174940336))) (node (node (lf 102265051635858) (lf 9371909843336049639448) (lf 102265051635858) (lf 102265051635858)) (node (lf 1107989974220161190) (lf 8265123228703135580212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509721) (lf 9372026971011221946454) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 7969786161343779700768) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 8412526037910170271784) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 8412697184591615311930) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 6493920521460625080328) (lf 15772459235) (lf 15772459235))) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (node (lf 58827831877675) (lf 9150395803058917769260) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 13355992207901063921738) (lf 7969687071156861091852) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 117657945956498) (lf 7822194189957278826520) (lf 117657945956498) (lf 117657945956498)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 131957099724906) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7010501420816051503126) (lf 2023635) (lf 2023635))) (node (node (lf 10537361557) (lf 9150341751067296202780) (lf 10537361557) (lf 10537361557)) (node (lf 1405189058061467672) (lf 112162400469046) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 12765696389844703002650) (lf 9371972933313251541088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 765702103586127908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3277119) (lf 92918464454789) (lf 92918464454789)) (node (lf 10847144912193109426215) (lf 117659019165736) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1468229558850871362) (lf 1671244) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 57731139018789) (lf 6493992579054663139336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 119858310889516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1827023) (lf 117661435084876) (lf 1827023) (lf 1827023)) (node (lf 7315693645) (lf 7231979437793722482700) (lf 7315693645) (lf 7315693645))) (node (node (lf 1677893641) (lf 102264782405656) (lf 1677893641) (lf 1677893641)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 9371972922318135263308) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 7674728322658879438870) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528793629) (lf 102265050841116) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 666609718516678668) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 7969885243834116915238) (lf 3260687) (lf 3260687)))) (node (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 128656551526476) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273252903) (lf 7969885227341442498568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118928) (lf 136353669906516) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114685615) (lf 7010483405318030360596) (lf 17114685615) (lf 17114685615))) (node (node (lf 7969714099905612644488) (lf 112160387203096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 131953475846196) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777753) (lf 8855491114249139077204) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8191210137324945391642) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 125354795368476) (lf 2617548835) (lf 2617548835)) (node (lf 11732696719070832541742) (lf 116560715481146) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 122610245099727) (lf 87969185464352) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375389) (lf 891809490222497840) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 106663500726404) (lf 3326247) (lf 972891875701358672) (lf 106663500726404)) (node (lf 55528894341157) (lf 9371999917527620468764) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 139650460008506) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 122054045925470) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 2214731789) (lf 3473755) (lf 2214731789) (lf 2214731789)) (node (lf 7046766601) (lf 8855464068462118993960) (lf 7046766601) (lf 7046766601)) (node (lf 12249124497688531386380) (lf 139652339056726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642341) (lf 8191020978444014092300) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564847) (lf 8412697176895033917484) (lf 1564847) (lf 1564847)) (node (lf 12544308436063486623764) (lf 131956428636256) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007735) (lf 7969903248337021779988) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8634085131775761973300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026649) (lf 9150593986731289870426) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783967) (lf 8191210140623480274976) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 100066832859176) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9150593969139103825978) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (node (lf 96218878664867) (lf 7822239236948668891180) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 136354743648356) (lf 5302214727) (lf 5302214727)) (node (lf 15772442827) (lf 7969714092754625363980) (lf 15772442827) (lf 15772442827))) (node (node (lf 1253401) (lf 6862999526919656341528) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328720) (lf 9150666019036560490540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470535) (lf 139654083887216) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 123157516910646) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 9372063005305799114848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7969849213937586257956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 83572548509828) (lf 3178821) (lf 83572548509828) (lf 83572548509828)) (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023044291) (lf 1835104) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678058756990325784612) (lf 7305658325498614562824) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 12013756563) (lf 3457393) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131661) (lf 128654404042796) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 126457528238156) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114734827) (lf 7453367388276404027404) (lf 17114734827) (lf 17114734827))) (node (node (lf 5972893705) (lf 1245208) (lf 5972893705) (lf 5972893705)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 9150666036628746534988) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8191327228716233981974) (lf 7986667575) (lf 7986667575))) (node (node (lf 87046200935750735069642768) (lf 112160655638556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855786745484361882) (lf 136351656640566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418639) (lf 972854493581082636) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 7969786166841337839658) (lf 3162391) (lf 3162391)))) (node (node (node (lf 918828891648401540) (lf 3244369) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727112241189) (lf 7896125290236420390952) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 117661971955796) (lf 129207314784459) (lf 129207314784459)) (node (lf 13208400238713586335782) (lf 8191327221019652587528) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 8855355984270085161004) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 125358687682646) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262452797614) (lf 7674584206371291693076) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 972865490711117960) (lf 125354526933016) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 8855355988668131672116) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 9150566962934502342742) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 7969903251635556663322) (lf 8121032793) (lf 8121032793))) (node (node (lf 3422871587) (lf 139648446742556) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309487) (lf 125356808634426) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621479638) (lf 972868787232243750) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522845) (lf 999895881279586352) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3293473) (lf 7969903271426765963326) (lf 548869)) (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 139650796044462) (lf 139650460008506) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690018385) (lf 972881980969123902) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (node (lf 7046766631) (lf 8265096200508301541416) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173398221003) (lf 128657088397396) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781959) (lf 5903624713299868942348) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 139652339056726) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 747678908983590932) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 8412670159695316156468) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 8855464093750886432854) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040024) (lf 972862188887408666) (lf 2040024) (lf 2040024)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063587) (lf 7822194198753371848744) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235375299) (lf 8265096210403906191418) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683))) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (node (lf 792726454291169416) (lf 9371999924124690235432) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 136354072559706) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757368004648) (lf 7231799293808627335180) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10256777044239291973655) (lf 7895963151853741735960) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 11216124826914795094032) (lf 8855446056262632734764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 131956697071716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007699) (lf 7969687076654419230742) (lf 1007699) (lf 1007699))) (node (node (lf 1279039888305635348) (lf 9150638986443679940632) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120623145) (lf 9150620987438333214772) (lf 8120623145) (lf 8120623145)) (node (lf 1117012018962530456) (lf 9150639022727563657306) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3187075) (lf 8191327234213792120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 9371972912422530613306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 7969687068957837836296) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 8855274919476792344620) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 131957099724906) (lf 14966989007) (lf 14966989007)) (node (lf 7584194667) (lf 7969741114352389636108) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214797335) (lf 100065759117336) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8855392030659290234956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 7969786155846221561878) (lf 958517) (lf 958517))) (node (node (lf 4228112411) (lf 98966515908636) (lf 4228112411) (lf 4228112411)) (node (lf 11585104751532957843482) (lf 136351656640566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410617757850) (lf 9372063007504822370404) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178765) (lf 7305703377987562766374) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 112161460944936) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 2031736) (lf 1663051) (lf 1663051)) (node (lf 15369781412) (lf 7969786148149640167432) (lf 15369781412) (lf 15369781412))) (node (node (lf 46731190509587) (lf 3473779) (lf 46731190509587) (lf 46731190509587)) (node (lf 11068532859376786243596) (lf 116559775957036) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353743) (lf 117661971955796) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175128751) (lf 5903633724897170210836) (lf 16175128751) (lf 16175128751))) (node (node (lf 119307817394327) (lf 123155503644696) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187605) (lf 112162266251316) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 8412724220483030745172) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 7969732114849716273178) (lf 17114783975) (lf 17114783975))) (node (node (lf 123705863938193) (lf 128653330300956) (lf 123705863938193) (lf 123705863938193)) (node (lf 1482909) (lf 8486466144289054965814) (lf 1482909) (lf 1482909)) (node (lf 105785658223678075989245982) (lf 972859990736568342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 7969903260431649685546) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1161964990027153412) (lf 3227941) (lf 999903577860980798) (lf 1161964990027153412)) (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 972886379418288198) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1216014783430770704) (lf 3359063) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 57727649128485) (lf 8265105207707556298792) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108012517094375590) (lf 6493920523659648335884) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 9371900847131911159852) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 128657491050586) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921200) (lf 7231979442191768993812) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 120407060603027) (lf 8043744270026546003992) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322647) (lf 8265105214304626065460) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 9150621006130030886998) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007675) (lf 747685506053357600) (lf 1007675) (lf 1007675)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 9150359772062875484200) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042021381) (lf 9371900854828492554298) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 5534689829625983565832) (lf 6913024067) (lf 6913024067))) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 96768366002312) (lf 8412526040109193527340) (lf 96768366002312) (lf 96768366002312)) (node (lf 114362968260748) (lf 128657893703776) (lf 114362968260748) (lf 114362968260748)) (node (lf 59930565173291) (lf 7969669056758351577100) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 118209782161559) (lf 9371702677753190219800) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 8855464070661142249516) (lf 132503030849705) (lf 132503030849705)) (node (lf 972894631594852500) (lf 131956831289446) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 92369446043676) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606745) (lf 102266795671606) (lf 8120606745) (lf 8120606745)) (node (lf 52232909840411) (lf 8486529217773582450784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8191102056431446442020) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188963496839159812) (lf 3522875) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 10846928735012546469922) (lf 1376296) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1630279) (lf 9371999934020294885434) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 7969714090555602108424) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 112161729380396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 139654083887216) (lf 1695947) (lf 1695947)) (node (lf 7584194661) (lf 7010555458514021908492) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 8855256894083166552088) (lf 5972893719) (lf 5972893719)) (node (lf 12282405043) (lf 1474612) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 8634103159368411021388) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 7969849206241004863510) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (node (lf 12550824107) (lf 117659958689846) (lf 12550824107) (lf 12550824107)) (node (lf 69825498701915) (lf 9150666053121420951658) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383)))) (node (node (node (lf 112709673787525) (lf 3195211) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035927981128999074) (lf 123156577386536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12175328513094859710530) (lf 123158993305676) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1892455) (lf 855758702970912776) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509573) (lf 3375481) (lf 46731190509573) (lf 46731190509573)) (node (lf 95119232770189) (lf 128654404042796) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 126458065109076) (lf 132506252353681) (lf 132506252353681)) (node (lf 15772475599) (lf 7010456383720266088468) (lf 15772475599) (lf 15772475599))) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170901) (lf 125356405981236) (lf 12148170901) (lf 12148170901)) (node (lf 9076770979996205891734) (lf 9150611997831264501844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))) (node (node (lf 123156108116112) (lf 112160655638556) (lf 123156108116112) (lf 123156108116112)) (node (lf 69823216705591) (lf 9372062982216054931510) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 972862190162477082) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 7969876242132420296752) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 999906876395864132) (lf 1335443)) (node (lf 29140078370853) (lf 9371972895929856196636) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277955) (lf 128655343566906) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 114357464531024) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13825851536) (lf 3359067) (lf 13825851536) (lf 13825851536)) (node (lf 3288670217) (lf 8412724196293774934056) (lf 3288670217) (lf 3288670217)) (node (lf 59928551710733) (lf 128657222615126) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642343) (lf 7453151215494289850380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433771) (lf 8634040091381441675308) (lf 1433771) (lf 1433771)) (node (lf 1744981) (lf 125359358771296) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 7969876226739257507860) (lf 974965) (lf 974965))) (node (node (lf 119857237680274) (lf 8265123213309972791320) (lf 119857237680274) (lf 119857237680274)) (node (lf 1107989974220161174) (lf 8634058110177997701172) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043033) (lf 9372062999808240975958) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884832141406) (lf 792721502327144480) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 9150395800859894513704) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311491) (lf 8634058113476532584506) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7010429355525432049672) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (node (lf 10994520702001000833058) (lf 100067101294636) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5436465227) (lf 126459138850916) (lf 5436465227) (lf 5436465227)) (node (lf 13355992207901063921706) (lf 693631315408535564) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 963870386017198226) (lf 8412490000317058220056) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030800529) (lf 8855491092258906521644) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775721031) (lf 136355146301546) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 7969732112650693017622) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 94568469331996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405189057927249944) (lf 116560447045686) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 12765696389844702937114) (lf 9150621011627589025888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 7010555471708161441828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325701) (lf 3309887) (lf 92919001325701) (lf 92919001325701)) (node (lf 10847144912193109418018) (lf 119858042454056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1468229559387742274) (lf 1736788) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 59930162274341) (lf 738665112659066888) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 123156845821996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 119860458373196) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7305766414088694906892) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797321) (lf 102264782405656) (lf 2214797321) (lf 2214797321)) (node (lf 12550856883) (lf 119858847760436) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 8855491109851092566092) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 882787997316579350) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888220177) (lf 7822257242551085383708) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911276699) (lf 126456051843126) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 666609718919331852) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 891803992664358950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 131955086458956) (lf 129206509478091) (lf 129206509478091)) (node (lf 56631493189671) (lf 891787499989942280) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686285) (lf 8043699245025388494892) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670224) (lf 139652204838996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114652879) (lf 7969714097152671875092) (lf 17114652879) (lf 17114652879))) (node (node (lf 972865490711134356) (lf 116558433779736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 9150666041026793046100) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 7969876230037792391194) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2885984291) (lf 126454307012636) (lf 2885984291) (lf 2885984291)) (node (lf 11732696719070832541726) (lf 117660227125306) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612375) (lf 972867687720615972) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440925) (lf 7969903263730184568880) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 999917871512141912) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 9372026939125384740892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8043699252721969889338) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 5460866824533992112136) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 3288473613) (lf 3490139) (lf 3288473613) (lf 3288473613)) (node (lf 97318121824421) (lf 9150611973642008690728) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124496039062568972) (lf 125358956118106) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227497) (lf 666609717644263436) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 47832447000599) (lf 9150287705672744402968) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 136354475212896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 8855464059666025971736) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 9371954894725486215220) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930329) (lf 8855464095949909688410) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783935) (lf 855771897110446112) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 7822239234749645635624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 8486529196882861523002) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027071633) (lf 3359079) (lf 14027071633) (lf 14027071633)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 139653278580836) (lf 6375989323) (lf 6375989323)) (node (lf 15772442795) (lf 7010501415318493364236) (lf 15772442795) (lf 15772442795))) (node (node (lf 18143619768341) (lf 98966247473176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026295952) (lf 9372026947921477763116) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 139654620758136) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255098540210) (lf 8191102048734865047574) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7969903257133114802212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92368641532036) (lf 3195205) (lf 92368641532036) (lf 92368641532036)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228418) (lf 1867876) (lf 117661570228418) (lf 117661570228418)) (node (lf 107598678076771388835266596) (lf 7969741112153366380552) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 24741897609229) (lf 131952938975276) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 128656551526476) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175161551) (lf 7969885229540465754124) (lf 16175161551) (lf 16175161551))) (node (node (lf 88520954929301) (lf 112160387203096) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 128654940913716) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 9372062994310682837068) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 972859989864153110) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756950164884652048) (lf 116558702215196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1532085) (lf 139650191573046) (lf 1532085) (lf 1532085)) (node (lf 69825364418591) (lf 76974069186572) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 792726999885283370) (lf 3211543) (lf 3211543)))) (node (node (node (lf 918828892453732493) (lf 3293521) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670247) (lf 8265060171711282511912) (lf 3288670247) (lf 3288670247)) (node (lf 129207314800843) (lf 119860995244116) (lf 129207314800843) (lf 129207314800843)) (node (lf 108203214755541699262988326) (lf 972852293282758664) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 126458199326806) (lf 6107603027) (lf 6107603027)) (node (lf 1080992568866095278) (lf 7969732111551181389844) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 9150503893848021368884) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 8412724221582542372950) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 909811794104107034) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6644097059) (lf 8043735265026314502172) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866551) (lf 126456320278586) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479630) (lf 91267720347686) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178785) (lf 7969876249829001691198) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286739) (lf 3326241) (lf 8191291221909447508030) (lf 286739)) (node (lf 11476983971) (lf 8634058096983858167836) (lf 11476983971) (lf 11476983971)) (node (lf 139650796011694) (lf 112162668904506) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332690018337) (lf 972881981371777086) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385055) (lf 3473749) (lf 385055) (lf 385055)) (node (lf 57727112241161) (lf 8634031081983163662376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 131955623329876) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 123159932829786) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 7969759133148945661972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10404224882845128286226) (lf 9150503878454858579992) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 100617327796375) (lf 9150539922645040398388) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 9150611998930776129622) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 7969732118148251156512) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130211) (lf 7895981175048344272936) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 8412670162993851039802) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 7674476113383164837896) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 96768366002340) (lf 9372062974519473537064) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724033677) (lf 139652607492186) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196226605860044840) (lf 7305586270103599759372) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10256777044239291965458) (lf 8264898033328603856920) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11216124826914660876304) (lf 9371954890327439704108) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307415701) (lf 136354743648356) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007667) (lf 8191048005539336503318) (lf 1007667) (lf 1007667))) (node (node (lf 1279039888305635340) (lf 9150666008041444212760) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120623129) (lf 9371999930721760002100) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454570648) (lf 9371999951612480929882) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195139) (lf 972865487422292000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855876) (lf 8633913988392851816488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276495052932) (lf 8634112156672061128762) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930430972003) (lf 6125039683181291503624) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1812111379) (lf 3309929) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 9150422824656682041388) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712335) (lf 136355146301546) (lf 1712335) (lf 1712335)) (node (lf 7315742821) (lf 747674510937079820) (lf 7315742821) (lf 7315742821))) (node (node (lf 48930482233367) (lf 100065759117336) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187619) (lf 7822257255745224917044) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 8855401037858544992332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543))) (node (node (lf 6375596059) (lf 98966515908636) (lf 6375596059) (lf 6375596059)) (node (lf 11585104749883086422042) (lf 139650191573046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 8855491124144743727206) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9887652997286160605188) (lf 3293511) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 2080894) (lf 50033081294923) (lf 50033081294923)) (node (lf 125909249589412) (lf 792708308187611144) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 119860995244116) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734799) (lf 7010438369321756573716) (lf 17114734799) (lf 17114734799))) (node (node (lf 119307280507017) (lf 125354526933016) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557072917) (lf 116560312827956) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 9150593983432754987092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 7969741122048971030554) (lf 17114783959) (lf 17114783959))) (node (node (lf 123705863905425) (lf 131951865233436) (lf 123705863905425) (lf 123705863905425)) (node (lf 1417373) (lf 9150548930943806783542) (lf 1417373) (lf 1417373)) (node (lf 123710025195735) (lf 972859991139221526) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 8191327239711350259754) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 909834883848290372) (lf 1204357)) (node (lf 15235113123) (lf 8634103132980131954716) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 123157785346106) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 108859906392134) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433745) (lf 3408215) (lf 1433745) (lf 1433745)) (node (lf 2751766537) (lf 8412679160297501147176) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162635) (lf 123159664394326) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129454243941) (lf 7010429357724455305228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450159) (lf 8043744281021662281772) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 131956025983066) (lf 14698569923) (lf 14698569923)) (node (lf 13577312604388730732592) (lf 7969849205141493235732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120409073885339) (lf 8265105198911463276568) (lf 120409073885339) (lf 120409073885339)) (node (lf 135801968320663) (lf 9150548929844295155764) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 9371981935014948159574) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007725) (lf 7010528447911373914144) (lf 1007725) (lf 1007725)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512599404548) (lf 8265105217603160948794) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 5903624711100845686792) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715085) (lf 3490145) (lf 10805715085) (lf 10805715085)) (node (lf 96768365985928) (lf 8633886968994110799916) (lf 96768365985928) (lf 96768365985928)) (node (lf 112713499443340) (lf 131956428636256) (lf 112713499443340) (lf 112713499443340)) (node (lf 59930564976683) (lf 6125012663782550487052) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318390276241) (lf 9150611975841031946284) (lf 97318390276241) (lf 97318390276241)) (node (lf 117112082825364) (lf 136354877866086) (lf 117112082825364) (lf 117112082825364)) (node (lf 111830139851395718072385586) (lf 6272631657866327261206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 7895963154052764991516) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120508441) (lf 9150422830154240180278) (lf 8120508441) (lf 8120508441)) (node (lf 50033349713947) (lf 8855464099248444571744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 747687705076613156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188972292932182020) (lf 3162431) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10847144907794660253730) (lf 112161460944936) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630687948871) (lf 9372026955618059157562) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930162520101) (lf 720650714149552136) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 116559775957036) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972615) (lf 139654620758136) (lf 14966972615) (lf 14966972615)) (node (lf 7584194637) (lf 7969786150348663422988) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143619751945) (lf 9150404799263056248856) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 8855464088253328293964) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8191210135125922136086) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 12550824091) (lf 119858981978166) (lf 12550824091) (lf 12550824091)) (node (lf 53332690001999) (lf 9372063010803357253738) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 8191210143922015158310) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981531660455) (lf 125355600674856) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063694914) (lf 125358016593996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 57731273482311) (lf 7453367386077380771848) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234445) (lf 131952938975276) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898670284) (lf 128657088397396) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 15772475567) (lf 7969687075554907602964) (lf 15772475567) (lf 15772475567))) (node (node (lf 119307817394313) (lf 136349643374616) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 9150621005030519259220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 792718203792261146) (lf 16577650871) (lf 16577650871))) (node (node (lf 123156108083344) (lf 116558702215196) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705583) (lf 1523770) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 855771897982861344) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293467) (lf 7969885249331675054128) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597587) (lf 3260711) (lf 8191327257303536304202) (lf 1597587)) (node (lf 55528357437477) (lf 9150620974244193681436) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 999917872787210328) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 7046832169) (lf 9150593959243499175976) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 7674512144379207122956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1237015) (lf 6862891440528599253016) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 8855401020266358947884) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 126458870415456) (lf 46734814781461) (lf 46734814781461)) (node (lf 958563) (lf 7969885233938512265236) (lf 958563) (lf 958563))) (node (node (lf 119859250954395) (lf 9150566928849641881624) (lf 119859250954395) (lf 119859250954395)) (node (lf 1107986125593821334) (lf 9150566944242804670516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 8412724223781565628506) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884832141374) (lf 7674701306558673305632) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 6863008542915004121128) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 9150566947541339553850) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (node (lf 10994736874783114616866) (lf 100067101294636) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 5436465223) (lf 128658162139236) (lf 5436465223) (lf 5436465223)) (node (lf 13355992207901063725098) (lf 6125039685380314759180) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 117659959230615) (lf 8855211858086892765208) (lf 117659959230615) (lf 117659959230615)) (node (lf 797232803100295312) (lf 9150638997438796218412) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 139653681234026) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795))) (node (node (lf 10805813389) (lf 94568469331996) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 9371981940512506298464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 7969786163542802956324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196643) (lf 123156577386536) (lf 96218610196643) (lf 96218610196643)) (node (lf 1468229559387799623) (lf 1753174) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 107598678076773038304280644) (lf 6494001586253917896712) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 7969849200743446724620) (lf 7315497005) (lf 7315497005))) (node (node (lf 48930482233353) (lf 7822257240352062128152) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388643) (lf 123157382692916) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 9150639015030982262860) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7674755344256643710998) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528777241) (lf 9371783744745506291740) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911211163) (lf 128655075131446) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 738667312957390860) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 972868785957175334) (lf 3326223) (lf 3326223)))) (node (node (node (lf 774704907479523460) (lf 3178833) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2751782949) (lf 136350717116456) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 136353133035596) (lf 120410282221763) (lf 120410282221763)) (node (lf 65427854647335) (lf 7674755336560062316552) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611185293) (lf 8412634126500250615852) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898653840) (lf 119861129461846) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114652847) (lf 7231862348601457147924) (lf 17114652847) (lf 17114652847))) (node (node (lf 972861642219094152) (lf 117657945423896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309031) (lf 139650057355316) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 8412697199984778100822) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147497) (lf 882790196339834906) (lf 8121147497) (lf 8121147497))) (node (node (lf 3422855203) (lf 131951865233436) (lf 3422855203) (lf 3422855203)) (node (lf 11732696719070564040734) (lf 119859250413626) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612367) (lf 90168208719908) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473693) (lf 8191327243009885143088) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 9371864826031473524794) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 6124949611188743929864) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 5435957261) (lf 3539291) (lf 5435957261) (lf 5435957261)) (node (lf 92919941079177) (lf 8855473075661373751336) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124497688531337228) (lf 126458467762266) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738601) (lf 6051207673089068548108) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256632915856673923090) (lf 6715371531134182948888) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 62125695672361) (lf 8855419034664868462636) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486509076) (lf 139653010145376) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974931) (lf 8191327227616722354196) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 9150611964845915668504) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421721) (lf 8486529193584326639668) (lf 3691421721) (lf 3691421721)) (node (lf 1117015867454570708) (lf 9150612001129799385178) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17114587327) (lf 7969876233336327274528) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13221601413) (lf 3227961) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 8264961092519480180776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 8634103149472806371386) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7010438362724686807048) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027202705) (lf 3408231) (lf 14027202705) (lf 14027202705)) (node (lf 102815948431523) (lf 102266124582956) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 128658296356966) (lf 6375989319) (lf 6375989319)) (node (lf 15772246187) (lf 7969732107153134878732) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (node (lf 1080961228892078224) (lf 100067638165556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 65427317907527) (lf 8043735291414593568844) (lf 65427317907527) (lf 65427317907527)) (node (lf 991349) (lf 6494019608349008805910) (lf 991349) (lf 991349))) (node (node (lf 4228128799) (lf 8633850931400998748188) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 126456051843126) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244874) (lf 8855491123045232099428) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 8191327236412815376420) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92369178402948) (lf 3162439) (lf 92369178402948) (lf 92369178402948)) (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457663250626) (lf 1884262) (lf 126457663250626) (lf 126457663250626)) (node (lf 107598678076773038304034852) (lf 8191102041038283653128) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 131955086458956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175161519) (lf 7969903243938975268876) (lf 16175161519) (lf 16175161519))) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 8486466160781729382484) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 6125039693076896153626) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164884619280) (lf 117658213859356) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1532077) (lf 8412634131997808754742) (lf 1532077) (lf 1532077)) (node (lf 105784551419033653416149022) (lf 972858891627593748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7969849217236121141290) (lf 3227927) (lf 3227927)))) (node (node (node (lf 918828892453707908) (lf 3342673) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663433) (lf 8633995053186144632872) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 123159530176596) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007367) (lf 999873891047030792) (lf 15504007367) (lf 15504007367))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 9371864818334892130348) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 128657222615126) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262452601006) (lf 8191093040436098662420) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 32437673631771) (lf 128653061865496) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 9371864822732938641460) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 8855446079352376918102) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040054) (lf 7969930273233320935450) (lf 2040054) (lf 2040054))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 128655343566906) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621446862) (lf 855777395541000234) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211553) (lf 8191237178713918963774) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p41900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45640ef51b9838a46e28dfc60309bd46f62628600a3770dfc88351b9819246de1bf915285c30b8482151b5803e01a28d9d15710411eae05184bb0f5546c625a91af8822114a8d6c08d0fa246ae8ab804e8faf1f5c04651a982860482078c60901e11eae14c87aaa34f1f3404651a5811a1f3447c9150a34743dc12751a18292441a470c90111c21cba8cfc2790046012a8cec3bd07e1466e8ab882ca1db43b40285199882a11728cbc143014209fc17f9106a32b009402651938c12137a883d133114e206412680070006441a899c7c10fc644ca408c81104a5214e4698852a217023488581dea32344a43f55113801a023488987a69047229c411518f861e1c0a8c6c553026521a642b8868a22b229c3f747c58f8a0232831c20104791f3e3e7808c8fb30ef40469115030d03c604684df20c61f32010c0210142067402687d901e1462e8ac81d8a3130264033804d230f455c3e45185877a0ad28c1c4ff0b9616ca8c0c5cb1b6545fe1868404a2fb243c423c901108d45ee89488008f97208c45387caa2f302c41798336a2ef03bc642512381620bcc89147af914e1eba8bac30b04d145ce3c888ef120223fa3dbc7b7111145c618590e6a2df243c44bc901112d23c647988f08fab1f54046516d912222c448948839202220a8b5c25d072545a613083928f331d4c2e88798a2cf0d2c1f683c2836b02bc0da490b921a242c86747d98fb223ec3dd516582c6017a8b1c4c70129458626985fc8f6702b43d9515f811a444c40f481d91f220728aec6130ad9456e4758814a2b320048abc8eb0f7945560a181d8a2a702348928126a2a320a4192514f81560232422c90d1089453605e861903dd1f1e47d87c6a1df43bc19150438e5e1e4482188dea297451c3cc51498e7e433c8a3c7912086242a8a2d0311165440639791011165450e0599123807a01da875c8fb103d204689188148f8b1f3447c87c48f6700cc03b47b190d202343d987d68f4b204440c87a50f621ee443390ea90c71f4404647ab811a1f343e887a50f561ee443190eba1d6013a8a0c8eb10c544fe40c88a710cd44f62658600a27707e412751398822150422c513782924472848c035212144d60518295029202343e687d10f4a1eac3dc87df2267012c000811ea263019c19087c7225f23ec415512d89820252895d12501194486890808ca25323ac3ef5127814e43c2892c7df224723ac3e851218fa6423408f48318f6220c2875c00508a506d60da90ea907b0d9c09f83b1023e20f43edc8f90fb5447e01180a10286447602590ed811a43b43dc47ed91a61fb2881d1031021446e0e1811ea23323e440847e991f61fa242fc8f910bd445e04691158fd2444e47d87cea2231e943fe81daa21f09f412681d9102223e43fe510d83b20234885d0ed0ff9442606681308fc31f844698816a20f047c02591058fb6440e47c87b8a203243446f50ff86ce00b410e50fd8f62206287dc317072d43e648788cd9202233287bc819011a1ec43ea424786260b4211fc23f0022091a87ac1f9049943ce06a8198a1e30c84877c08d105243b647c87cca1d700ec03b50e9862e439e0ff8268a1cb07fc13548db8e1a1ed63da88daa1c71d243cb9033a0661df2870c013003208f286fc03920ad437626a84a8a1b716343c050d98412082c39e47b78f6e23da86bc1d70c1d43560968396a1a701bc25850d183060692867c749210d20d64808834a19b421400d50cb8eaa1e62864c5010b1e431e07f852aa10f1e1c3cc48378f22421c41b48e391c61cba862c7f5110b23cc4424895912a24343f950c381b61cf2860c75f0efd42fe44e88b1109542f644090bb921a225285cc0bb066d42de440888d921a223285ad0b10e7942ce4798836a163005400b8642a15f083c856c315059d42ae3ad857d023a151a854c3130599429e18882cea14b10e425448ad88f612a227bc8f111e622b2277c4ef012213da851c00f002e110a850c20105d60b3284fc0b705460162830c41d20c14276264841d0911426e0ae9099819a042a84bc81111f220a284ac4cf0ac217e2427c8f9109d424e22f876b08b9424605a816900b5423e432908d91a61f82845c7410cbe42263c888b7210f23cc48150858406081439e45698ed615a4264845ea107132422e508189961222839c0bd20e541fe05a816303d141f6389830f20f7134c04a507981a6144a83bc7310e6e15aa1b7c0170832106c089836f0e7941d605a907382de016a450c8f9114141c656f83df180541be3ae8780a0db185c26284f4a0d71d7c3c05069816e0a8c02e506781760cea832c85f20c723e443b5061899212022b7c56f0e6615a282fc2330cd541762b585690ed6416a827c417209d416e2619059882a117a82bc0b900b9415630b84c50bf9414e261845ea0a302e402d504f89421304240504d89861172825c23b0456006a824c78b08d21b24823c5b1208b1e4444a9043921a23f2820c31505a140fe10382cca07b23bc45ac9011169209e3c8882711ba241281dc73b0e6609841cb50398f16175c3ca50378f1611a42db50358d12409a819c8ed20632434485502f8b3a1e02816c0dd032940ae18c8268a0531414283801aa04f081c1888270a04b1e2c2e584ff0b61408e3678498a043315c2bd8c5aa03f407c1d28bb70af62eea80fca530af6295a3bec73f0ef9) (q (ReplayFast.packedGroup 6 0x49a95fc30107e14af601280a30532013a95dc3010faa21541f852b9804a114c95bd1db00994ad626386fc9e933ce47a452b381aa47d2958c5f3255f14242df52ad81aa064a955c5bb20594aa61bc811ea4b3019c92c81daa54f036c1a7819281fb421402080fd06be4a9639e9085003618d412252a3837e462a8d9c0a304fe0c0c0fc91b2a54314242f385bea53f04c409c855302f506b606781ad03254a7604f802b092e01a2353c77b0d4d4a6e0c9819701ba16fa8fec64123f91a1633f86850e794a661bf9206a52f0c3419d52958bde186a949c0bb03d1107e210841f0e794a4643484508fb30c143ec528f87ca04328afc305077a457a946d0eb05714a2e1bf80c523a61f8408f52898506474a943d20b08854a162808528a50741f430d528183e6467c881824ca4ff1cc43bf527d89a2117a924d24904a120de41b8368a4f7185c0f75279a23249ba93bc7670bde1e8293ac6330cc549ce1f08404a4e30c3c19b526f86ee474a936c09309e149ae30b81eca4d30aac19b5267877a07140c351f783ea0adc8fb821ea4cb1c0437f86390d85498e05b805aa4c31034228525f8dba025292ec0cd0271496e0228442a4b31f1c3ff5257806e017292ad20b088d494e007805aa4a348ec1e0524f849e002c229522f89a648ba926c31b20f5490e2679242a49718cc3615249a27e115a923c37b223649163f08252a48715842305159a2b2076a90fd21f23a548be3cf922ea4830dec88d523f868a0f0291ed08d001948ee42288fca47310542a7845ca46f10542215235803211128e3c86b0fae1ee443491c6a467421412051c7a38e013a218c24f1026206c42e886910ae10c422a85770d4948c62a08126a45f0c6c380522d86ea10028d9c2db003e46ca915c3bf208548a63cf8600a44f4214122522589a24162911c31b080148862068452a43f205c42083b0a43b0c6c90dc4d1012948668ad887aa42f1e7c90ac31b080d484e844865ca4230c6c04a520f8fb6446a056c0ad00b948361db8400a3670adc8d9804aa417106c20c873ca413012c882911a843b00b40fa8367056e08748fbc80d1041475e8a38794a373240c457860ca35302f427851a790ea240a8cbc03700b5464e0a1911aa2cf00f40db91f6a29704ec028514982660e663b7839287230e4439a8398a273094c89f8452a23f1dec1d9510f814e443a871c78722950dbe021836ea19700d402d50238142475a486c1bd223d15a62b4856a921312e48c9490786020c92482c3072371240625e91388043031c01048ff8f0e452247dd02118c923e60de91a891e706f48cb48eb896e114a471c78d22cd23763c390e291a71e1c86546b78f121ada35cc7890d711ad63c486b48d671e2435945b58f1616d22d8c78b0b61196e3a0865a8cbb1d0432e48d189b2408a1b4c74506d1147e3a1851e8a3b1d0c28e451b8e86146a3cac7870f290f063c683c08b6f1e2c2db45b38f1616ca1e3c78d078d0f163c683c487871e341e145198e8614623cbc7870f2d197e3a0865e8caf1d0432b46598e821962465c8f311c5230647988c0916f23cc45b48c5920223fa438c90110e11ea647587a8916323ac462483f91d620fa406c8eb101921ae47c91a68f4723e43d1485991f221aa426c859109920ee42c883a8ff721643fd48af916222ba44ec8b1113922464588890911322c44444875916221d23fcc8b10ff1232646e88d091872374461487391ba21ca45cc8dd11711eb648687ac918f243446548bd921a22f242bc857119122a642b88a890ff215c43f48a7914e231a421c8a71085203e453880e914b234c452489391a6224a420c8d31081200e46988028f4f23ec3d3485d91f62172405c8fb10151e4648487909207241c3c848ff91fe1e4247ec8fd0f2123a6482879091cf240c3c8472f91d21cba472c8e70e5d237e472872e8f5b237c397400d8f5a00323d4c7a900191e9e3d3800c8f471e8c006518b8142462a903c3bd038a0c141f8511b8192446a8c1c78b23051e663c38798a1b71d8486d506d817a41b2841c41d2105481601c9074a4070c6c8b15201806602b402d518ba316012a8ffc15d2211470630591c0a3fb18fc00d51fb836e01da40cc819114e1f0402847bd91d61ef402851f9815e07a28fbc0af05ee01da8fac163026147ce18091f1814e0c82897c3771029207e897881ea3df186427a51ed8c2a07aa87ac27f21e946862fe85ff233b14242e24855914e215287ac0a32341205618381c5233a205487a5115a22a20628a7c37b220d205640a88eb10a13ce61bb83791e7121be42b886ea13f00dc84f47e791f21f9a888c4c709591ebe00687af10311f36053914f0c1644443e6483d818a20f28f5c0cf003541a601b9068a3d3134c8e151e78252037a8afd15f0571414601c9050a3cb0c5438145af8b5e410a3e9c0b500b502363e9808ca29f12d48a751e3817e47862618094a3bb02fc3efc4c501291f163e280688fa302343e687d111f223ac3dc87df0096477408f51df8c2a15b28eec27306ea09a28edc85f0f7147663f48860a2f745ec0ef51d782aa0a0c02591d580060932408c8110119474e18190f4a3a302fc8e7486d91f621b28e7c3090129473604687cd11f21ee402780032345472e1998094a24b02348928120a39301348e3c00508a147161c48408a3870c2c04a51c180a2) (ReplayFast.packedGroup 6 0xa647c44e339e1638cc1438f00a8af1d743bf54558c621a32121c24307c60902a29c1f310c2219c40590fd114e088412883a10d4951461508059002209a28e4c7bf10ca472295fc1bf257d513e13e8324a89b4414092544b8d021cf2a24c2ff2345453e0a4914e8f4b1e9412754478e6e1cec108544585aa0f7c16751aba35621eaa21c03900bd51060098019205214b27c6cf9504fe3e32a1fc09102ca07ba8e2c317238950f6048808f0f3e1c0aa1dc417090144360df910c8b7716ec0cc5439a1b209a2a1bc297064950d62d68188a867070c0648126a863072c3ea542f8a1650b6212873ca8570c0c12a542980861112a13c1c9024d509623992b0a847133435d842509054fb62f792770b164c049e093ed0c3647fc1c285010ace14a482d867f0e7950860be84650b85507e47488c90d65226e464889aa83b3c9c256541b89ce111244ac8ef116a195a0d3c5b3112a069aa0cc74b0ef9505e28094158ede1cf2a09c6290cad5046096876f281f14242df93470ae150363a4877ca8171ca428b865ca69b4d34925540988f612ba99fc6650cc6011499f449f8dae01944748873093d501e3b78566a80b006c814852b01f203dc0f454038b9a16c28d3d1a711a1500631586b2a7ff166499c53fd807e01fa9fdc59b0f014fe646287250a353eae1bc8faaa7ef22342a353dd8e860d2c1f68eb89ea71b249ee4eab8c4e1d048214ea59ea63aac2468ea49ea712442498f529e9f3d3c1bd8fcea7eb104488953f3a6ea183a9f8d30f26b14fbe2c8933aa7db14042f793eb8ece15aa472c8e527d3222428c53e791122392980c58b26393ed698087909d9b0b7416c8ecc9d7b3af416d8fb4a7cb18a432c53e389fa146a9f0c4fb0af2146a85bc75b023a15e40748547216e146a9efc78d261d4f7631482b308d21ae29edc83b11154f66280858f0a554f5e00f804aa7ab17243d053d391d21ed438553d18d960acc1e386b51093232442448db91b623a29e7c8e91172195a964c4bb25914f36318873ca5cb4b9435a53cba28e1e5a9e4c59327814eee1598f6a9d731e349284eb19d723ac27b0cf0f03423b5a75cd3bb1de6068475c4eb19d623d829e3c18324760f0a3dbc7b70a354f163da88e8a7874c3c28c53c18bde18729dfc73f0efa23bc9dec8b5118a1c8c32c4eb19dda068c75853bb833a067c74753b983423aea9dbc7610b2a1e029dac311040e09aa9d9c30b03fe0a7413553b1825a1404294856b0ada133c82c52518d960acc92853af841a083c39e53ad85fa1f529a1d34307ce01e29d5c6150bfd4ea60649124a74f4d4424453a5897a21aa9d1c307039a218a0a5c14b02494e8630285e2a73f0f5c0c9539d8ea21e5a9cdc0bb01294e662688460a72f0c24173939584020b329c9c01726da40a4086538fa71e399c1418fcaa72302d401b8058a71f0a5c13e82951cc14e3634d8d2ca7171b349ad53898d2a1a44692490b921623b29c3c50b0abe108439e53858c5219729c1c491091a3a429c0c885119d4ade95b8450a6ff3a640a58e80a2df45bc2d9537d817a02bc74b537b896e4b1422b5379884219fc22f53778d1209c28c3d18700cd4dd64578902a6e70c4c04a5371818a0324741536f808a006a9b6c63b26d71db439e53698122023c3cf86fe903f0bf4190881f05690ade17e81f505b20ada9b3c0d502714d962a784cf08c14d1e2649346a25706f48958124a6c70f5c1898400a6c30f5c85447f780ca127c3fb81a8867f02c403d4339867e023c19c535f89e6187a9aec59d0f094d6e3138658a6b313ec2ba851aa6af189c3d6535589f615d43cc851b110a24429a9c7630efd4d4628485c0822b033c0c9410f822a003c08743c58f2221341e2534f8a0614a29a6c31521414d2e2c69338a693165c99c5347883a117a9a2c5290e661e02225c8b7119d1106220801308951c3e47487b50e1d4d0e059807aa68300fc252933f882e110a99ec7310cc94cee3b08780a673140c295533788f64a8299ac883116a195c3948518a667140c29753318a0610e429746b78d9623f446386b6a65f04b4996c76f0ae14cae1a69312a6531dbc1ca53278a0214b2992c5c90f294c8e47488c90d714c8639b86650cc6011420c8442a63f089c00d531d8a0214aa98dc34d06e54c6623d85c4a62f10e4334531589ce188a989c76f025a0e52988c51b261f2224481530d88f616fa985c7f912054c2631a8662a60f22ac30653058ede04b42c7856aa60718dc00d53018ff606a297fc899110a146a97ec31308094bee42e8878a5f310a432b4107820e14ba97bc6370c6a006a97ac4d50c194bce28185bea3970cac8e552f18dd21b9c04a81e525df13b430f52ed8dd202520f2c1e501294bae0e7861ea5d30c6c37e52e781de06a2972c8c911d14b8e42287f2a5c318cc33252df91fa0d1442283c6a5bb45cc3be4fcd868a0f1a7a4c8f1119d3ce67a48f3906f63f3296dc4c525b313b404a52d7899a1bf296ac4fd0b6d4b4e18983d708111fde43987f6a5a302bc04a52cf801e08f246fc67b1186237a966c03f00f13dce1de83f89e4f1214244841709613c8e79181c325993c8e7938f2303963dca793c1c9038a0734793526b817a49aa966c1c7038a3d3a965c29925931044963c453258b476c02752ab899e156495585bb03ca17e2961c0bd0fbd4b062a08901211e))) (q (ReplayFast.packedGroup 6 0x541aad3c0f723cd54b6a9689e0ab4b161c4bd44f78c1e13dc3be51eb8a5214ac20b91ea9aef17446bb55a38026105cad041078876041aad0c5290a5e166c067810aab3f1cfc3a08ba2ab3b06b430e50bfa17e0f1aacdc0ef21794c1e44b9306ab330eac5315597875a257aacac3a11769564e1d6896cab230e845dc558f875a25aaac6c50b0035562e2128488aa0b1d842b353238a3a1c6644488ba8e2f133418a95848d734c8c38b87190d72226c2db532391fa4c8c85d9504ab13109420b8662ab0f083c1008664ab0b0b5400c8488ab07164c2b355818b02347aabfc695283155f62c08d1aaaf71a5446e557981aa0652abbc72d0a3542f681290bd26b155d634d870caae715cc2b35571a80613f42c092fea7034e0428d556fa85e1222ab6c6270d1e1b349e7556b845e19aaab4d30f0a39559e8229402aacb233446b870aaac71d443ca5561a8063432a8cc5832a31557e21180170ec215c4a178355026155762bd8ce4a80713f4a01555ba0f21cf2aacc01b06ba555e286873caaab15c42b3812b0b51554e286812f26594d569aa8cacaaa30114223554f89ce3c9a92ed25d02f1553646588cf0d71552e44488f7281955262b98780a6af1d5c9ab535593ca32549aa8cc8aa8f0e844e65545887a550e11c8668aa83232c467553f8e7e1d0c5c3553d8c36187c2ce81e8aa7710f425855398ce640ca991c789264554de3c388c511de5032a9ac71b118954ce2c08d26aa630eac52e552f91de1df2a96c1d712cd54ae3a09516aa5332eca93c3a1177954962ba8c56aa470e845d65521840e0c4416a551f811e0b5400a8192aa3b1d743d0551b8b0215d468155198aea25daa8bc7890d8e18a499152df8f1a4b7aa8ad2e303513ed63a180ef1f69544e663951187422f02a87c3150dfd54365ae86c716b1542e2c08b74a89f1e1c3c48ba6a59712ec9655259813649623ecc1c50fb1457e0e2915ea38302948e05131813a44c2951c155254550de3a88678a39302948e4514f8602513a7c6c283229d3c2e18094369d9b3c2c7c64ebd9d9a3af23fbc6d70fed4e8625c93a0a6f702949bd53b18b1e4ec2960c1cb25813dce1828f72a517072494550f585fe43d2865c0b9219553be39c94eea91f1b1ca474069805201a2a28c30b28a150d60e39434a71b1a449c652a9861a4e6a85bc4fb216d46160e492a892130c148c24907815224220a7c0a7120d00860a78020a313007c8c4446b896a11aaa58c16f29614e163639384a7db1d9c9f655098d8a50029c5c68f27154dde18c9376a68702cc9a151b5813246d2a4bc313292d02b601980aca15f1af4857503f862240faa83c4170a5d541639485b6831f063c2e1550389a6540618a8094a473133c91c54ff89b21832a7ec78711d153ee0c794b8a9f30d541c954f781d64f82a7ac4d50c4553ce34982170daa4d6aa78c30b04dd53be1ed83df215d53b6066800f002e4c742235485816252128fdc0af23f553ae0ff826ca58f4b1c12854e98e721a32a73c0a30f49440e12991030095539639d8396a2e30a748b854e3881a115292ec13724ba05eaa70c0b300f9537e16c91f2a9bb133418a86bf0df91e9696387a4a9b707cc13b824ca9b3134c3cf85fca85707e4a1554d78ece14242fa8566a9ab17d49a854d38082044a61ec69b0d2a30f2a47c42b270935ce6b9948f0d9e1b346a6548f9ae636fc3698d549ae71b1436486c71a9d34fe58386d11ae52c0e69f86d716053d867b08f70a773523c9dc8f62a9a3399c721813f1c6d372e3ab874d0ea6372aa67d4cf0d2a1a8453854cf94ee1a5c69754cd9306532e34a897ca9932d341d6895aa98f2db467580ef13e54d560779354a98b1a3c34d8d2ea713349c9c48d20a30f007c8c345bb81ba16eaa61c08b01120934a60c7e1024952fe0f98307049952f601a80cd02be0432a5dc201048152e628185c0a96f1cf490594b58c7a006a819c74920661e52a59c415209911ae207848d08d5429e10390a6a30f02648c3804aa96302d403054af82aa028402554ad8062194c21754ab899616f42fe46fb83fe09c237cc6f901261bea8c8d191031152a60f9824d0442202c40954a7807e01da8cfc28921fe467c19054a58af215f42bf8d66a9471b4c32b54a18f92203410f549f89fa146273bc1f31ced5276409824ea6eb4dd4308549b83364e7aa4cc5bd0329525e1e490a0a92b06f40539124a75b0ad441193aca927423c22c54918a261cf2a47c1a3033a3acaa46c59903d1522e0e5854102415226250904f2672110aa43c1c928c5521617a8336a90707e43d354818ede0e6aa3fc66328fb1cdc297547b8ce60a0417f80a70f6211640059448a8f30dfc479406985be01a2a3bc6310cc551d62ef88a90fc951ce3988570a8e30f840ca546f83f2468a89dc30322754a0613c9280a7631dbc9d8519f901620aa8acc0290f8939de13a94489c4f39dc2498e2683fb45648cf41fb83fa07ec3d6546d8c521b1c32c546b8c621992a34c7370e6215b2724ce491cc1519e3188668a8cb189c32b5463860e46eaa30c1bd1d01517e00f911ca8bb1f6c08f545b8e921e529d4c1c327514b1e0058003258d516636693f2a5731d843bf4f8989f61462772c40d257138f60a68e3c9c5b05147164e2f9c7a04fc7174e6782aa054c0a48ee49c9309d47334e479c8e0a047244f0b850e) (q (ReplayFast.packedGroup 6 0x17443ca449d893a31529c0c7330f41127624e83df2702544c5ae5381ac2e1d0c1f095d10dc211943c48b4d2702277c4da89e3139a13ec3ad86cb0c5655029c0d6172ba21b8407794572c321b2c9c0961b07423302b0dc3430f121d0c31587590d66233c46583a109f632629c0cbc5177e2edc31584fb0aee4e02b0ccadf07422ad2b0bc76729aa58561e587a0aa275744a2b9512aa830d0caa086b2a7034e04359553d86861d643d64aada83e54a241bcaad106d543619a8712906f507c41b4aad8d8e1b2c55653f18f121d0c5b08b5716b254345ad8581118a23bcaf953039f6a4304381518f8cd6199421e9302893b127462a4fb5861e1c4a24ec3e1093a27625b8d18f0e25127624e8b7109ce187c30d819b08e64fc4b0a83df2a7a16940b281cf0ae62d3407796191f6a331c04a83ab2a22585c52e561995be02541d083ab156a287cb0bc3fb04ba0e42b0ac59303d14fc605d8712a79b0d549aac76d072d2dc61ef8b710e8611949e68b4d01de319c3c3935515aa32b465886cb120623a444488c9280232ac83594770ae610a428f535596e24f345a68c67280e31949aa8573267654929aac46525721e1c077819b26a64fc41a187552c2a4d5464a84fb0ba24d64440888d06f2151ab0ac7870e861b2c3c8890311d220ec44488c906d24d64a00821328d6324a9f8c74317822edc36593f0a80f0f7c5654fb58e861e24365879112061fec44481a51f6a146a9e6c3df16e22d3407793cd1596316c2c094072bdb1b2c63054078f0e1d0c3c889031076222428d851f0e5a10a4af68368a79b1dcc3a18cc915c232cc3c486cb12060e844448bc726b20d5464d961527994c7e11a931ea79b1424a03876f279a4d1aaf8c76d2be158562d4859f0a1250443b793cca7871d0c9e14b7196e20f844ec4b7196e23182abbd57706d1584e28495178ede04b42b54b718f120f7c5a680ef0e8611945b895172c261b1c47388e921662214464961504360da439683430a3615cc3c28bdaac2b1b1c578940121822b62b09c7890e86119456b86cb11d2232465d9401218232d2ae9c4e70c3d545e3c480ef0e86545c36388e721662214ae9821b06d21cb428d85730f0a3192ae9d35315bd545e9a98cba96e31e241ef8b4d01de1d0c5b895270d8e239c85988850742585455b4b7187be2d343c480ef0e86523c1aa846507be12745a6878901de1d0c5b88ad709ce187c30d86cb039e15cc4738791110a1fec28f81ab0852018c258548f8d8e239c85988852c2a2b2a5b8c78901de1d0c56b8ca90d96239c47483ab075a22144648a5912ce4d64a008c9116e232d26a6c4e70c352e7e19a832d01292dc609682610ede0e5a24ec49d2c222dc45cf95d1176a0e84a2b8c88973f58445a88b7187c22dc44f2846507c2581c4f04b71893a0f7c5b88b9f2c0203bc2328c731a9a2b6a5cfc4650e86507c62e4b7196e21194aff87430dc2581c41bc7892c122e7a24ec49d190a584424e8836965300f403f483788ca2ca43a28465106d2ca65c28b158e82507a41bd41f190112761f0883713ca58441ef883708ca0f8458a878913b612744f04b1587c226d224ec42b0d921d0c48188e72a2e21d445b849d05ba523a41bd61107be2ca45b895bb08ca584cb0080ef0e8656ec2328b15106e35360328d230e86086c21595d3093a0da4439872711d120deb008d4d1aae20dc1aa8763099a120ca16c42328592c56b00874315f22cac59c8b3708561e1c48188890a3e14742b984f909f6541458a5613ac021d0cb098c7300ca33243c3890310ea12742158cb6ac275804077874315f22cac59c842b0f0e240c1d08889157a147c28e85730aee13e4a038b1496535844594560991d22324a004b29ac120f7c5944fb589f2352e0be85c09653584c59487892bfe352c0328fb502fa1704211960e9a971d0c3c495ff11d223242329401283e35448608d4a96531d0c3c495ff11d223242329607165e50048608b28ac2757fc232961301de1d0c3c487911076240c444961510ea1fec2328c6f00ca3ed424d81ab02fa13540e785c126a2187c27c851b0aee16046be56158e86086cadb83690e5a1dec28d56138e86507c56b55ff8d8e57fab04d6092c235624b07c4cd0905583636586c91551582e032849cac1311945ac96078e86507a41bcaf91ab22f8410d8787068620dab02c4cd0129580e3b694f8ac03580436a86d315f1580659586d71a9957fe36586c915ed57f63a18aaf17422de436b842b2bf701944818875093957e62218668abef3224acad59516a157d64f49547aa8e2712af9c691283157c6130868cabdf0eac52b55ed842619aaaf5c8890a3d57a63a68c9aabcf109432155e589aa186aaf1d51316b957861d28a2eabbf4cb4a03812d0b5157760be9350abb70eac52755d98a2206442e055d78982120aaeac2132115574e41c883b11121e44392851caba30ff43b487a0ab9f36b42ba8d82ab9b0cc438955cb8aee33faae4d30f0a3d571e0779310ab8b10ac7c455c38da64fcaae0c35526d956fe1e9873cab7b17449f955bb883a132424155b9899a1c0aadbc7890c521b1cadad0890cb1507e3c486290d8e507aad9c4a1098214a42828503091156c63b3873cab0b023c0489584ab5f130430d4f49aa123d24abf55ad8e9a277aad5c7530baa438aad4c489098212c2a83c01b0216) (ReplayFast.packedGroup 6 0x1e82650c78b0f123282ad1c39f12dd5686ad484aeab3723f485d9036aae7105c241556986b618dc39e4d598b361e1259ccb390d921b2c57f4b3996721b5c6ac4af995f21b2436586c515f537366e686cb0d8a2cea6abcd570d921b2c57e4d57966e1b5c6ab5567963a1b5c6a455618ba232328b4c76d22d1557e34a870aaa9f32c41d08bbaaa4f1a34a82c4d108b953ee2e8857b206552de842823c9b4f1e1c3c58da6972b1e2c5ca449b89b2019424d4dcd9b9a1b4459b543780360d6ca5b4d558ba2435a59ac627271622cc45c9031117a23d4ab194370a6a55fa57ccaf91aaa1b5c59a4dbf882e121a57cc6cf0da22be2595cdbf0da21b345954dbf9b7e1b5459a47278fea1fec85987910e4e0da26bbc4c11743562424146118c22318256bc26307f60e42308c347174218442cb861b098256cc1a484830a06105c29446118c220d1c56b8ba09a6f086c69b4ba78b9a35da56bc3e1099a122400c80170026108c20b95070b3614a2308cba1068e140c2e086110eba5852308c34729f62e8428185c12b46583c1a394fb1742140c2e083df174e2b5c308548da112504a308c3471742140c30894fb0b822e9c2328b1516b118463a283470a0617045d083cf0f12119447488c90c221d7c39e86250d6518461a38ba129f6140c2e08473268e5234a8284650e8a140c3c488e91192231445595a10a5e14a401d81030ae612c426a8c5b0c1a1844a0085d1192518463a288c5115618444f581d712e154162508b70a91b1634a824ba78a0610e4335849d2b412e865d08ba716c1513e07f85a6a8531db477dc63d0e792e9e5d38efaa83f00ec05880769b0317542e68d809df72e8477d961b1975500e3b585a697432e845a6502587420eb44a24dc595aa2b4c8128ad0974337145d053e9a07a1df25d0cba11df60f849f453f181fe51fa9f4d61b13c14b762b990f98e7e4b725d0cba11b8b119439f941e97433bec1ef8ba09afb17546be4ba197425744b0d952697430d1c0cd8ba12c3632f456b873f0f122314487945b1952173464e4ba18692187c6e28ba09a6f239c85988b706d234dc32e4ef98a063be277dcefb2c2243e45b0834721f23bec1ef846508721d14a3b8adf19821b2c3c49608a54b18dc1138664a1f33bec1a390f927d20f7c5a6843928ee140caec83a10f121cfc47e88c708ca50045df83ab0cc619ac1aa8a5b0e6208d495253e98d96501a87cd6111df73bec63250458ed61cf277dc3df068e3bec5a64eff84b618f41084efb95ae317439f95d90a061e2447388b71df614a4214938504362b2a77dc73f0f12239c45b88f1216615ccaf98acb0436523c9c2869f0852293462f852f01c20da41d094c906822ec40b681030eda098495282aa95af1b1c56b4ef98a524ce420b94289def0e9c59f4dc5812213046d6c61f291a186a69bc42901c214ba580c76d296d12762818045008214ba1a3c347093a321250dc7412ae5281e27f8b00893b1274b0d8a0714362e9e3a2957297370d541ed4a1b868e3202503c34716a120dea0090f92ac50d1e41b8347093a42742328a1b0eba1b9c5cd8489140e0f845ae8cad19423254acd89e4955b22e4a794a1b868e20dcae895e2941f1b544624837893a2e9c41b4a0ba7d222ea502c4fd137f13ec6bd4837906e1274b0d4837868e127484e846507be28143ae86e707c2122450388370e86507c4f080ef137d20de370874308ca20da503c4231a6d281650283472ba21d0c2328aac940b0d1c37093f0937f32a464890bd19390d1e24e8ba7093a586c24e8a05068e11941ef8a1b07c21e1c3a18a0b140e26fc50794030daa411250dc3e1143534deaaf85950acd2e6e24e8ba6942b189433146498c92410a504c6d515b528161a3849d07be586c5028349173528161f084652c0e1e243a18a09142a2814ab389bc974f0d241ef8b9a869313041a44ba18912587c7934b9589fa4f0a3d3c42b266912161309602885b0d948214347893a586c1a3434989ce12121a3c19b1b5a119424e83df0e862e5469b8787099a12242428019002e004c1228113068e139c65b8aed0daa23f485d95611a310d1e2668489082e102c3c380ef213a32dc57687430daa086c4738efb1df23bdc77f90b3110a12e421683690e5a0d241a3851b0f4e14d4430926097371334aa78484972b1d0c2328b95289e2e9c5d08aaf2bfa1b5447e90bb280658845cd4db1885655a26d6c49d2c3636b4b0e83df169a12746e296211b61553e30f84cd0912587caa74db181de1d0c232941f0f121d0c2328db115d21b2c47388fd110a231ca0086b30e52146c2b9933b20d6573a6d8c7890e8636c45978d9f2acf1b2cab34dc59b5a58741ef8b4d01de1274b128dc52c431334b1056258e8655ce232941ea91f086cadb4dc58f121d0c84e84651b8a36845988db3099a13f436590bd0912239c6c48423110a1d84ab9851a9b5b066cb0e83df169a03bc24e8465291e133424480130846562465e8dad09ce553c30f9571815e01da6d6c0ef0f121d0ca9395710d96239c47e8885118e500435987292b82146c2c08daca91f1e243a1948e95af1b2c56b5571963655c4591561d893a5872b11cfb52b715886244954f09ce187cb0fc01323f558762668484ac375624b0cc4cd0911514605b9450abfb513cafe5617914e219aaf5c4fb0f595506af588baaa27)))) (q (q (ReplayFast.packedGroup 6 0x804b865735869a5052b99c47709515cc69ee8adea29345241c84bb9977217345dd572f8a220634b97969f957a17124dfd69f137d5cbe2e0818d00355cb6b4f89bf1ac55cae5a696ed18c95ca65e58bd10b022f6ab93c69915d55c1eb8387129e731db46e7d7050e7935765f68dcf1aba36ac2348f38ae4b5c2c39e53dda7ba3222b91cd310d3229e2b90c8c70d695c7e20a801a8fb3031c3ec53dd978a300c9ee8cc6ac074a7c0b855cfac06573ab8ec51909f65c6e5a983ab14a55886b108b50ae330e5cb8bc0d90e795c560478404ae271d0cae457118a921544842570f8ede555ab86c6c30dbe0b32831c6330d86418c332570b86a20d4c00d570586ae5c12599cb3716662b1c5598b0b0c561d441a2874511c95c2604780910e055c1e26384f0ae0b0d6400d5703898a13c2b80c31904d525e64bc89750b0e33a24bcc5850b0225e2b7fd56118b55bf63ca875119815bee18c8270adf3300c1f68bc4adef4bf41c956f58ba235eab17d62f19e55bce6598c9b0b96329aaf7d5ef16ad5bc60948390ab975afcae5559996c6566466756ef8ede14341ac873c81f340a400d80f90a555bb61d58a4cab0334f4ac08cf4add704b4a8b856f0a16117ab74c12d07215b9e39d8392acbb25c466783ad16c54cbe2d4932f0b3d4b7e3a292deaa3331944cacc550b02316a4c7c1e30c4126364c689950baa263a4ccd5192cb9264e4cc85cb13250446021844302220d3490543a996c229841d4896eadcb2f1453083a312dd5b8e5f983ed17695b8661085d518455b7e5fb85d517e94e3e9c7829b052e0a1472b516f976e45bc5dc56dd81a2034c39e56db812207bab6ccb5322de2d52b6bc359072507860f080948c1b1d0c30656d58ebe1db4b1456d3880a0e4ab68c19903715b3ea678a751a5a1a6469c56cd87da3d3ab13c3ad2c4d57beaf78cb0ad9707e48af56c98a221702b63cb550baa2d4ab62c6cf21f158ae3a58d8eac535784b158b60abc358a4af056bfad7e15dcb5f858512c15b0e2e4861aad83143c24156bf98f615fc4af55cb99e632642bc896e88e312b47938471210133beae58ceead7b339c2bb8cf6ad7713f4b2256b9826215b2b12d40d2bd21df29c2c69b18c53bde3b98ef72c4940de9c29036ad6f1d446c656b5811e101a10cc21b043228b2b59c6290d655ac61569197054d5abe3a496a2ad5b0c3420356ab8e9a43e2646c4fd09f63232b54c59303c64f02b22d64511f95a9e3a9968f0f2945be3a985d509fe45bc3ca56a581221802b51c90f0f2d5a862158cd4940f13f4503569f89fa13fc6b053e58d1e4f92b4ec4e909c2025244dc89b206d34de3a08d36ad371c24877559b8f12566ab4cc7370a0a549ab4bc76b0e7a52d631d94b4ad2b50a400d5693886614bab48c045088a0064120568fa2da151a55dc72d0b6524ce49983a71575201e43f8806ad1b220cb25568b822e0e42878c301015643c29fbd3f711d95a268128b60ad0f15cc2148530a07b1b1c81e5685844a08c400d568396c60e845e355ebabd622cab40c3430eaa232ab39c76f21a959a636a86c7166d56deac88b54a7cb1b543a088c511fa56dc46b88c70e1a0b64b3953ad919a59ca983c2fd275943762e5930721ba58f281ec77d207a4f929c2d669270959fe2158cdeacfb023445285deacf7225c2d9567986861d6c465537589b24dd2595cb2b0d8a1b2c3638b2c8cbb10a432e4d798b9a17446bc56779b52460c6c9567581fe166c295498d8b9a17444c655618b9a5582b39c6290d6952363c4948cace318ac3ac824b0cf559be1d1893cacdb1334a168488acd7226c35956418a3a1c64a09563dac8258f2b00c4fb18ad523e3a0948eabff57fcb005669a17622cab33c41f08c559963a095b6acc715ac2b684cf0bf9598618c9438acbf198c022823cacbb33942be8974acb733e42bc8978acb302442ff50dd88524372b2bc50b209559561d28ab4aca70e944a2565189a617e2b27c50b2b61593623290dcac97243ca8952f5915e4bd2b24c31f0e19591e285873cac8b42ec2d956438efe1e143b085a0ac832264442949eaa271d4ca89563f8ba2558ab06c4d918c542ae27f85cb2155542645386a4a7f311a4a844d438ea233f25f0c7870f12373a306c60d1156220c9fc4abd8996120a42dc5092a4d10be3d1885b085d2ae61d08ab90dae1b2455e4ab997c21b2c55c4b798fda0032583cb790dae1b245834b799a861b2c5794aafac1a2de4557563d89fa16caa40c12d290158ee0088019088558e665088c4ac6f00e415456358e3e4f0a9b5c63126d5369e3c48da6aacf559c36486cb15e958ce676869914cd58c611a866aac5f58bc4c14d3f9a7e1b143658b08abc3578459f553b8da243e2039c0732a7558be2c18d1caa1747fc82e4b6b96d6542c5b3562da9923192b15cbc5073a2982b14c3ab074228e2b13c3ab12415896812893cac430eac528555d899617faa8dd6212a365574679501ba0363e9c304901ca94b5884a8d9603131652946b0562199d234742bb8cf8ac3f1cfc4625307a306172c983561d8c561ad2a27c74f21f12e66294944f0a5d2e46b0e8b990b962e42b0ec5d10b9a2e2ab0acb730d4228c2b03d36702e12de636b8b78ac07161cafec57b12ed578e28095b0ab9f25e42bf8cf8ab6702442fc55a386b60d7400d5025a04a568c5e255a987d6) (q (ReplayFast.packedGroup 6 0x5820f2cc8d27850586bcf8c6481fb5e243ec8da501fa05842b981e52ef65ddc63241e587c25d5c0f2901882c35e246d283e101fa5d5c3ec816124e6451c389970909ca5e84b58514787c24c84952832d228e5b4c0d890a32e8e1712939cda502c25e241f097572642078c8a3961b0e265c9c95085c50b92184c0d98175022e3eec6335147866a0cb4bd1416181fa5e246d283e12eae1f640b09019af6e1c4cb8484e50e065cfc12e8391055a5ac4094816302be5b420b0d7890fb240946d283e12eae03f4196829d2032451c9e897891b4a0f84bab80fd0fb2409419a832d053a5b4c80c9147214601eca9f97b12f560584be183eb1aae369c69e88c52d6e5a8a8a3d2732dd2597435bc6b715bd40663ec97891b4a0f8407e832d2da64094214829d2eae40648a393d18b4a07928a3d7891b4a0f84bab80fd0fb2409419a832d053a5b4c2149019214601ecbd897ab01c20584be183eb228d406693996e92031451e6d3953f18ce451c47f90cf160e243c4419786a28f5b1c8a395672aae1754568514791fa572442296e1190a2b3c159923e81fb369477b80fd228e1c4c1f097572c36078c9909727254217143099367036605d28a3c0fd2f1236941f097570e2613943818319055a1f64bdb8ef703c6319c8a385c90c3a164c0b681b902fa066485186630c4a3194a9196c7068a54441d093d11569451e6d3953f18ce553c6ab91472df9553ea9f945b157258e448740fdaf12369477b83e10fb240949908335065a0a8c03d97b301e65e942c9877101f92ae655c8aae9b4b5d9c6d29762a563553c5ab4da598ce5e246d2832d2ece0f8420297c3022e4c84b6990a3254a1f64ba38443082a4ac4a8d96890b7e17247dd5689865a546c20297c3022e5bfc7dd52b1af1e577a6d2d7890fb20cb419a976707c24a946d292b10cc618d4b9752b1a146110cba3835f24164ac43b850258cd6199431a84429def5a248128ef69b4b319cbcf8da51a395e7e5a696db87422ec23ecd789001e08d4b18803f007219941558429055e18cc18583350fb20f84bd681e50ae65b6c2d256f589ca0252b6dd4232542319480cd019075a2abc5a88b9516a940664af8963125e555c5ca47d9af124a9411a963100720abc155830b04e2199431990a70e72010c01f8013001e4c841f0979f2db605ec0f087110e720f84bcf819b2846134c2df87d89f773154b7a8c568fb349f438195df0966546c202819918ce3eecb7f8ee11fce406478f8f83013e1f62bcfc5a92f3e167abe3c43f2c61581eb0381b8af8b10141c856d38cd6198c14e96d2af7f10fc21b9789065a5c1420297bf086e10fcb82801b01f25f142d3812f26515f1609497c387220a7433297c18e721cc41ca57bf8c6e089cbdec25904215eee02d82aaaf73481415557b7ae1201eabdac25d08095ece0f181b902f605c42c99366af531a1c39e57a78b9218720f2c32d066a5e9cbd481e4af630cb4bd257af8c563302bd5c1e32f555eb60f180432f5706e4bd18198af53139494157a78c46477430e57a583c6188c96d861caf47025427285e90c3d26fe4df93c2af43097438157578c665d5a91bd46b0c620984bcc8235246d5e7e096979d880a4ca2b6dc70328465e3c2df96daa5634ac404a579b882a5c12bccc76d0d195e5e02b80c0af2b015c15657938a06141c0cc57918c6e08a433256d38e721cc4b6956f589f65a9ab6dd6db2da136066c096f51b355cbeb97801aaf1f134c38152518c6e4942bc6c3552ce5591e3b79646ac5703cc8f34dcb9b9658aa5c1cb83293e2e4abc5c0ff03c6166430e81b90b7614aabc4c3e52e5528e6bc48a39074e2482bc4c3af2ca55e1e28d84fd18b1576eaed8b4eaf0b08f4bc1c1ff2ce55bb6b768b4caf03174462b577f869a4db2171c2b305c55df634c8c5eaef7179cbba81b10c395de634c8cfcaeef31542bb8c56aeeb179c9a846b78f0e331c5b08c0318ee3294159874508d21ada626c78d0f12313261cc78b0f1a30e2bb9c4370a0a14babb8d589090d555e36b86cb18e52cce3b5955696432c2c59084fd1665586eb0d9589157a5c9e99096110b7d555631b95549f635c9c5104ebf9d7e3f6c76782dd1f6d3afe75f82d905be3b2275fcebf05b63ec2bb7d70528295db65a8949f16a95dae26285feaa47548c5a25769890618d499f485b8e66216ab64c18d2d9150562849414aeb7024cbad57678c660f84babd7570cc95d961f588dcaec75c24b8350638c66199483180450cc529b6b1985811a2e1a64536576197620e9c4ad575fae2a0c3419b575dae1249c2badc091066d5d4e10082d2acbf5d4cb9b42038e72080cb2f575981aa04c2babc633267e5cda967c015259d5d1e20b801aa313105c26684809f773c3c7dd8ed71cd63f7c0a982dd231157e660785811811494600880192bf136963c3953f15e25be49288b97186e5d1c6d25755818a0482ba9c6dd2b121202928cd5715e2173460c90e30e421d449288dc8aea3108c240574f81b2563409c574d82660e5aba5c7370cd15d260b885a6ae8f0d149285745ae6a595eb879656aa7f1d14a9f56b79b965adaba1c12d2ce64ca4517c31704d50ea61d49627127a0ebc517555daaba1712ba0c27f14c15cfe18d8702ae7b133c22f573b9f4e39f47fc8f5d11e63f5ab9cc5412751555639887372aaa006ab9bc6330d86) (ReplayFast.packedGroup 6 0x426601a9098afbb02d40f757db8992107423154538ce6514c22957d98f62114ca4ec00b2345520e20b8abc8d5b520ca4e467d8d2219f2327c6ad0c9d5f5e2f585c0afab033409a57d3863209baad7c5e92b5e16fabe8cbb307422d3abe7c12d02f15f36bd997052ce55f2e25a84dcaf93011412257bf84ca08f2bddc2332f0d5ee61a7873caf6f08cca3557b38c76116c34657b189f615dcaa5851aaf070d34bc19742af5b1a6c36697ab8e824efc38e871b2b695e9611992a520be19941b9841b008603d400d57a38e961e52212c7370b8217142128abcaf2f1cec39a856a921713ec485578f8f0e4f2a59ac69516695e2625884f508ea12bab26d64d1e915e1e99e877eaef711fc2df577186320a9a8a2d39d228a4e2abb6d027054d5d9e3c4873f11b61d2431587890e7e09f433d88c5117d5d8e42283c2aacb55943595755808a5d1a957c5f5255d539e17f94e6801b103c018800cae6308f41ee90a8a1cf0a7c87354ad891a52b2944c37b25115cbe0e585372ea95c9e25f9260ae0712dc29c92608fbf02e43ef56ff86220252b70c4bb08221142b6cc0d5293148c60e59230ada702e43099702aa1f1afca874079816613042518079002612029eac3eb27a95b46051804e8c9f193c8fb51a78d9e469ab63c6bf09055b160c985c0a307060c8c156b7868a0f0a6a5cd4b03493cf61bc83771e795ace84494a2ad1303bc28f56838f1a0d143d647b78f6e1df2b3dc5412391597ea3e866886930d24793563d862a4ebca2256398d125c023d7c1f30f5e52fa7b9c1c51ee543d61bd90f4ac371b1cb5947178d7e1c5aa09c6c7282501a604e806898731e1c61c4c4d8f0e3132acfc7452b3d40be3b1902ea72700649c945af8f1616baa2cc74128b1514e1489452a57706fc95d5269861e49a2887c2ff221d07f605081fcac330ddca5f560786021f544188f0aa56f205c3df804b0006093a8e4c1432392423447c800900024adaae4c037219956e63a08a0ea77b1d049de55958bde187aac8c04321460432ab3c3e31ded55563a6857f0ef9553e0218442aa471d74817551180ae0252a1fc0bd22c5501647781832cf54fc60f392eca7bb166429552ed8dce4bb29e8c6952d89431627e80e90a3643148685283861e4e6a50ac5eb0c3d242e47388850a364f0c1b28429142a410a0dbc90b281903e62e688d280f70f941f3807b01f24a0c21c81b6a507139c7da94770cc612a431995b8836f5e2403d80f909ce1c4c19a928327a206dc2d253d18e260cd40f1907d0c3d06de2738713066a3ed404a85ed099a187c0db84aca4e74d1c82984a8a2df04bca345147880a0e520d7c1af011e0cb47ddc05b055d2ee6097856d2e7a15aa0d7c2712f760cd4153418dae0a5c3a07cc0f92c5903f63b78ef681f301ec07c843927e103e6bc4807b0fb24a9407c86630e6e1ce431a818d2f1203e433186350e721cdc1f092a501fa0b4c03d87d9003603cc5dc81af01be04a40958fbb20335a0c69e4fbb8bf6167c20192b12ac23f9c7c19009077a2fba0d7c0f32f12198c31a95a10fb203540d78fbb0b3e05d27ddc6350e621cdca3b90190952138c82985fd2aa903e6bc4807b0fb24a9421a80f90e6e1ce47dd818d803603ccb64818d01be171409584730bfd3eee07c86610e721cdc03d843508520f84bc480fd231e03cc5dc914701be045c094812b18ce4ac4ab08fbaa28f1cc439c80d50c1e05f463391472e61406684e90810ae12ee639887370ae6546c0959662964304a41cb460f872e5ed41ca41b1825a545c39d932881f35e24332807b086a0f8495280fd0fb2006c07c80f3085258640d88b210b3e2ee4a8d81cf0c1d2ee60dc817b094e0a8c3894b2181e604ac80c84a722ce1c4c15181708363369c0be80db01ba06c439e85730b3e1dbc3b58b2118cd183e307970502522ae40bb829f072d183ea9f860f1b4e4ac466496f315c21b2c9f9460fae6256549588bb90c1e22ac441976d293e5642590d16f27ba2c828b7d519228f56549588bb92c7a31625dcc5cd17720e845aa40f98a2206342e29341094211cc7da80f8836303cc06a81b102e94066079812b1572143425681b909c613acb318095240a0cb418c82ac95731ccc39a80de81fb01ec31980fd0872198a3ecc43d2c6103f6bc4807b07c218cc33186652e6e4d0425084750dbe03e604a81e1066a5e5a03dc3e72f1201ec95280fd2f8e1adcb16859901f101eebc480fd0d6e5f1c95287d92e5e5e2407e87d92f8e1adc03d863115723bdc6ae8da5ae0a505a55cc3e1219235746328c6725621cfc6d39561157223fc462964b2a460fb45db4d5d8eda0984a93407baf1203f43ec92a507c20b4c03d9763065a5efcb6946b78c6a10dc331407b81fa3bdc07f947f01fa5e2477b90c901fe5dcc3ec977107c2100cbe392a51aba5d8c19a832d05460a7403d87032c0e073ca028573287e1adc6d3873f25625a0c55c956127e5357607e97891dee432407f87d92ee20f8420197c7254a199439b852b2ec60cd4196807b04e25ee415581b902ce05f46d286b78d6e35726d2d68322de0e84b6c47d9af1203f4be392a50c66198c33284370fb236941f097372e8e11f4bb785ff2d91369607e97890fb218cc33184370cca5f1c9528ef707c2006c86497372d9211f42ff47d98c6619941f0965e81fb5e2407e9477246e))) (q (ReplayFast.packedGroup 6 0x329c86289ea9e7b0d2c75c4555977a0fb45fd454b8aaa152c39e45598ab2157c86c426f9e7a09ba71ece3d1c9a05247954e3d82b638f27a7d6f9199d3cc6b7c96e30b022eec1f68bf88cfb189c33e4ea38142455274fce9f05ba0b647514e9f9d3e0b6c7984f3d8df60aba78ccc8913d203bc5b04f058aca1cf2780d70526513b363449398986b1e2c3c68c3489273b3478c84931d2d3b3624b848d1d293b1e18091ac9d8702948d58e389cc3050c092400da11a003272bc4d12c721a2400c84629ca706f429c81249ca312dc30584de9c9f1f748758908890f04b42cf4347957a121c1a396c49c9300ec0894e478086044a71cc48d2f9538ce01c805c9c63105c2234e2b9c563ebc14d8e509c570a3c1488e609c433cf47a74e1f9c5638c471082811c3d38c614382991d8538ae7688ec71c5538be7668e471c9d350e101823e956f2adc49047538ea61dfa573c4fd25fe16c255bca5703ae26aa49fce33127e38e413f8f0493f7036c0c9493f9e020a0471849119c9227ec7d4893f1c9227ec7d48e528ea71d4c36d987f122127ee724828d052609ec72b493f85023942488c7612ed51d4e3c286d90dba1c4c7da85c90ae638bc93a8d4327de165c2ce89fb0f0e1d4c3ca890f15ce4d4c2e487951222243c3c38ab712fa25d44bd89470e8613ec313967911c224fc1a583dd12a92b9e6728cfb0e862314adc86d315ce334c17a84b0956f17243ca890f116a2adc6768ceb012a472c19a9884956f220c3c384fb2d4e04745e994f72b722d041f18ab693f71b6436d8cf51a6234144c2875726a62f7427d811d216e151c4fd888f07ca220ca7b8b769a8738bc93a85730db2172436d92b90bf622b4b46859b0db6319c3a987952b86243a3a9c7531a85570e62e878731220f9c1f195c2ad1b15cc36d8c672d1a1d443ca890f1106621ac48c7412b722314c47c6d315c5621e62b8c5318ba571462a568d99da5a3466d842b1a41621657294f314cd399e1e597149c5f1b7436d98850dba1b6c9f798870c0138b67338e2d1c5d62361cf895aab871e1c62d895b18a62d344ec8c5d03ae1d14ae1568d9a2e33f46988ced09f65a3428c588b8882111c20b84acb1130de44a258878dba1c4c2cb91cb20fa0cd4058988708f6508cc415887895a1104970934d07ba418ac42d2b90bfd620e99f8440b103165c3c2587f8c261e12acdc6c92b3561f62809044b0f713ec2bb851aa77313f4074851a953f4ee454f57218d924f0ab35c4690d9259ac2d84f01850e0a64780482585e251aa171c2e305665c8441253f584c20ab242bc01f0d52605c42b87c2a227084c17c4fa9850e0a641498fa8830312ec9fa417f82fe06048894eb783423adaa74c73529d161e674386531d2161de280858b0ad9076e0cf81dab0eb4504229587384c21a3439c8392a3b32114b5b490192024764a1a58718a12171ac37d34720a612b232ec4f90e521974297547d887251f498b586d8f121b244624efb8eca3beac35c0170a1e61a60c985c4b0cf27ac9ce89e2a7d34fa4a095543887e550ac32c63704524c5ac31c57320dd61869c68cb8b0bf10aca0955758d9a55d2c2ec6090382077a062c0c50245616e0f9827904a144068808656a59b129c966585984e20a92c2bc6cd279f189c9e7548d8d8e52324c9c4ed13256156675869b19e1272e4ff80eb1395614e098801504e16146196825d0559266e372943e9327079c311498d931a264c4cd584f8eaa1e1c1f693cab09b085ca36584b8a9e420ac24c4230b721222c23c3fd09096116281852b308704542e25335a66a54ba91ac0112469610601d807eb07f08bc332583d887214a20c6c18d00354a0e2699282b07711ec0c74fcb8a125d42724cfcb1c9239527e5cfcb04fe09e47dc4fcb9f5e0a2c7e5583981460bf40465837aff60a2c8cd55a78a060d540c895a6b06b1404b47c76f025a15b2843c7532d1e421a982c501260960ce980858b3063010c294582f87da0d2c1e0582d825a05dac15c3350db209aac14c0cf01a61702c13c4e7095160961bb981eb0470c54a1f4eaf8346067475758219f4e054479049a9a28a26a2c0fc30704a56076129913f29c55b9e39996e6b03719ccbec51398ce60c1c89c581999862ff41f68bbeb02f026402758158df21bf426987a0a9430c5416a4ef18986118235cc7890d713bae30d80bd0c3936f63a188c497471a6ca464a9b95363a2254fce991dde067c77a4a9b9dd6067c7784a999532528251aca9d146a086c5164215842a085c5d14a999b7a2a7c54d869515312a7e348869b153d36f634c869f0d4236f2a50d4cf1a7101a601482df294201a2763c27f1d8d5fee01197fab0270a64028581180460132c07c803105d60360a2815502b2390a95bc27f256d602e0648120b0135b740855807861e4772c02d3af0599600e1eb929ab0030b6c17e8320afff4ebc85457fd8096466e8cd83209c7738ec72281431e495fee145804a9c77055c0a38e3aaff31b443668ae8afef036409c5573898255cabfac1932fdb003cbf657f386960f0a716c151039e399c71657f1808a006c21b97c8afdf1984be4481f83ea0b6440f46ad86061ab2bf6c01708895fae00c801706be482a8bdc1bd22f6047abf4c2fd06495f9e0f9824e9e5b0ddc79657e581720182bf1d1f5001e4592bf0c207062209a2befc0d50265) (q (ReplayFast.packedGroup 6 0x629e1db98a58336064ac51c12d18ad216602480bb02e22064096813b012e0244235919931463a4a235c0bf1d2e02ec742809701223a449c191950f721f0c42c887f08d6136c2d586030c1217e474d58a38822476c74e5887837e0c0443551db8536114c8ed8050a0470e247478319070e0e3c40c812902760dd42668095012e408c74c81651d0a4434c438e8aa21b06fc182808d221a214c0cd920707e23a0c1db8192b1431afca22589987be5282c4bc30510c5408e04b8049027615cc0bd80bb1d1a0a54b6287bf1082447c74e481982760dd425988151c3a408cc4c8819312d62760428089096e12d425c8e931d2a3a6cbed92831e163a32811c8151c3a021404584b3025a04ec1ba90231d2e12dc25a8e931d2a4664bed8e910cda1a248ca8e890f720a0c88c8252a047205470e8085011612cc096813b22063a4cc4e84bf09763a6c74a8613204617fc2fc8e890ed216e41c383190e7a0254a1186bb0d0213acc0a510386ea4664778845d1d2219b43b6841f004a0e1c7448283220520560b38814a0470124044808b09661354096813b06ea627474798a11d0a05ec30985ff0f260fdc428915722b6408ac50d37d1031474617f83031d1a4744745589f898e1e7c30985feb13b04b425984bf1d361e7c92685ff0c26626240ac12d02c6627474b88151d1e0e141c6989f1d260c6c97d589f883e4132c4ec12d31396266096989902f602e474b989d896e12d4749989ba1063a52c4cc08501124df405d84b7096a12e47468e931d2a3a6c78597da902b205405c817a9033021404584b3012a0c541878e8b1d1a07e413f881904992056742812d025204ec1ba808909663a64a208e93097612fc74a8e9b012a0c6418a830f1d123a2c74681f904fa443c40a819b29323a0aa20d04d29663bc4a20977720d63192beec29b1d394dbe905936ead8b5fec0258e87003a07fc012801b24163a42b0bc13b02b6463474c550982de1854bee54db837a06ec7408e8302ce154cbef54c39d32059c8c654ad8ce63a72763ce8d01560a2c011804f0f72217c88c8ec71d120bfc0f9824d06ea134c2668e9b1d2a4e94b7081cb038e14cc74093671d053b1e74680ab0516008c02787b910be12cca56866d09a6133474d8e952dc214cc2a085351d023a640b298532fbe0e247418e8f038a3b1aa56d1b1099a3a52a44c29300464b22a29c1391d01152e0088019041608242a582070426024405a80b9016e3a3417c82071d160b6474c8e971d0a182c00c845d0ab2188474e828d1451152e2a5845d01220172a28c1ff053e09aa729c2891ca54bee25f96c51d35394e97d8e89029a394ca2882fb01160bf41808e8b1d1e081cb7084571d2a19b435f84cd04e25cfc1fe95209ca72194434908d0f86394c09181251d0a000404081c90396012c7478e9b1c3a02d49265451a5f63a240a694511c3a028cbfd87b90fb6048c092800901121142a28c14d28a212dc055912b1d0a162474e54519d2e514425f8e9b06325b12a28c57324c23a4401c96e108a23a542059488a5f7053417f837b03e6536ca6188171036423443481230012114283dc40d096e21743298e8d01561c2449486731d120c6483d84cd1d2a38e497d94aca4930294027507b816a0252519c3011d1d24a6b0b845290bb162474c92051d2210340b780b5096e427c743987900620a44a298e890542514402c931b00225c04336946708a628cc4948867075a54222c4c0b50b123a44206989b20f63a3401b8e871d22103425b830f25063a6c29a845110c22174a5696051d29162605a803920f6002c2088e950b121334c4c80b5096e115c29985390a6a3a0474d816322ca5f7c04a9283249a09cc74183191d1a3a3c0e28e890156512283dc0b5096e162422984510ce614d47448e9b063241ea2c4c0b510ce43f42c49249313a3a32924c0b511270c3c04a4589a28221ec43390fd10ca229444980b5096e024c2698e9b0a6a181426f8e8d0ef6162409d909f00b23a1c13982a11d1219ccb0c81f32492093c7478375010e101c3c993a089bf02ac38484deb1371c24055989b09a6133474d8e950a6a38e483296e0b13702d4c4d886721fa627604a82fb062a0c647458e8903f219cc140824eb137103405a84b708a662663399897812a0c6474458959d32481474858878d7e621ac49c2d904ea0c8ab0bd6170d4561262659848b123051488d5887a14e0f7ca9058858fae468c437800b08dd5f2e1408e9cadc73a44ab9c4a12ae55b6605c924cad8b12dc3ef8e96ad4f0dd4203568da92e3a2a8e6ce970cda0bfc024831d239a12dc25c8e931d363c2c74280c1249a3a3ca3c8e81251b15848414f0b8cda133c3448e891d3a0bfc1408f0b2586025474b80b51c3a59e49468e94acf312d48e6528d899e3c2c04a80b51c3a1a2474490830ac243d687a8e809e173a743448e89050219b418d83150dca3a3c745913b22b620b48368e970e123c2a8ddce8126fe46ea43cc48b10f23a3c0e281c91d063a042de96d901aa0f840cc487989960204043879f245e5cfc20287050d561afc1db84dd1d164a3443c562f8f2617faae1c28b1d0d53de83482771d0d42a61e483e721514bfe1c490272a421bac8e251dfa3be15c28d6c3350e2602e41574c358f1230d28d5c9792c5d45564ae8b4f075a31da7d7c6d50da62bfa7d4cc8b180a) (ReplayFast.packedGroup 6 0x18413980b5287e0c3c74693912276206c43494e30a6a49ec74d514f9d3a02d42c48e9309a25f9c745809500c209cc7448e9d06360c3c7478e8d01561c241bb914f212e474a84fc4d100c202d484f8e8102c602548cb94e9861e0a9a84fce9d029602d484f919700b661e4009927d28ce05344bd509f9d125f9c74584d127223a343e9c30f3145052e2b98e891d3a1a940b18e8106f61dec0a58e970b123a4cbf384151d1649f4a82939120d63a345ed909f2dd1052e74e86a50ef63a240b18e8106f615cc3c2814b1d2619cc29c8d2f17b6340ca74967282971a940b180390ae63a24bf3905b29663a2c9c88e8d0296478a352c0390fa510c63bd86a480c33a2405a97e51d1a52c474c84311d265f9c7458061272307e417f8e9d050204ec0b18e8106f6093440b8841223d10c674e828129623a6417f85890ce63a5c86f8e910862058c740853906f66072218ce9d050252c474c85891d2e437c748840d0ce60bfc05a805927220074743987903e610c2bf2ce9d061e02d419e87111d2e217474984d131454916009805ca29b02d4922805d062e02d4139829f1d0e3a748a680951d26131c74b907ba0f61624c4a5245862e00dc01c8e871d2249141398e9d229a3a4c83d94a9a87e3a5a922ce9d062e00441358039006e3a1cc3c829128ce29ba8a6c0b5062e486a89cd2450249427e26892a8800f05bc902909f1d3a519c0038e8f2552453474b885d17bf13447494007a40a05bc84f8e9d30f23a1c1488e91016e045c1f591391d26001c83a80610a66004c1509083209a0e44255849317bd44e60b78e9d240a3a4425f840d10ba3a5c89c97e505423a22003ce9d213e3a1c14880b7000e01843f182a121fa52fc744480da68e3a52003c1c928660494a138e83027605140a480c30002001c7428e1d240a02d48cb80611d0e09cca54885110aa20348ad94bf1d120a8474e8e8d30f20c0410f82d91d165bfc25984c30faa02ac74b54a9829238740a28e85016a04ec030827300b6004c00891971d0e072408b83eb317a3a341508e8907223a74183987929520d841f883b703320d7c93e95050a121a12c5ec31d09a249f404a825f054d604629c814d02495f9e26880b52a014876339921d1d25494e74091f502c6494a946c3bd0311052e33685331d1207e474c814b1d012886740866d0a6607e474c814b82960c6c747414b85f6023c0e4837f04aa205c8468125029604ec02d8e1c84f319b417d8039008a3874743937f014a60443dc911914423a2c1888e8904f25f9a510ce870cda0ac49468e890616097c74682f905b20a2c51058bb837a06fcc5cce81316f0e2474754538d123a4c74e80970122023ca298e1d017202d4c518e971d0a3a3425b870905fa0b6414690ef064607044198e9b10fe536c7288e98a8a707d410986891d263a7433680970122008c149804f25921ee43dd87c11d2a2074a29880b10623a3417e82d9056e087c19186ab30f21c2420b8e970942120aa29c0bf1d2e514cc5ac4b731671a24749545381763a1405f8e97012e1f6c42f80230cda1a24749937b11d614cc0049453010e0c1474786810d0e60ac74081430a82047c74d8375242d60ae1c481392e2f035cb8b5453921a21ac74081bb037e3a0c747838926cd4a360fa830304f2093a8dfc0bf1d2e12d425b84b91d2a3a4c9468e9aa20b02dc70e802301763a1405f8e97012e023c0de814328a63a248df84b5096e60ac74a8e9304d609c4bed827306ea14cc02591051cc146fe04b80b71c3a02ec74294531d12050c0de80230122023c8df8e93316609ac138827306ea012c48687b9060a1f6c747812507060e2c2999666a37f02ec74280b71c3a050c0de80bf1d2e025c04891c90a8260442998e9b0f86455c43f98971d1e48bc3cf8705237e17fac59c0190122117ac15c4b5096e12e474a8e931d361564bed5453837a0c0c7c6520d8276050c0988e80856b0bf416c920d05694ace299854128a53b1e0e581c703823a047418e8525663b1c70e543d862e005406d943d0e7a5c3c3b58270a87b030c00b8015022e14cc18b87310d0209ac138827306ea62cc74598b502461f8c418927d2aa64934917943d012e1c14c1597e91d1962d6740814d028a052474c8e851c3a542405a921b0ae162ce1c18317040e0f5c16a86bd282a5c3c0cc58b190be1f6cc58837507123a040a48124b16340d48138e93315f19b422b58ad86ea0e24a198e8092573a643c1815b0ef624aa861c5611d3503c625c80f08f9b0f5c2dd84cf26e6025c3e68e8d016e387486195859f1a3a22861d03f065e5f849da876d07061a0c39e47cd87ae16ec26793730f9a3a5484185bd2b0a157c0cc86c121851f36c5683d70b76133c9b98097062612d43eb886f0f9a3a6491c854f1d224e0c22e840f08da0064a8fc6ab05a91f361eb81470f9a066c9cf951f26c6003c00b86391e7162b69a3973d26ca3a5400b8e99273e051c0cd87ccb157001c12758a9a95a4b1ac51c0b7012962461ba838931223a02c43c79306ea0edc1fe83f51d1d07ee74d98a30a6a3a640b28e85038214ec29f911910320dd409d8097310e3a3c1c48e89050601443e1887f10d6025c0488dd31baa0bfc8e88e970c12241c26d86cf118a23f446b81fb0e1a19cc12858878382206409d8097310e3a3405f8e970c12077c40097dd0f79))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7428e990c1613548778e8d0b92070431084b9014a12ac9a3866d0d1239dc74444ab89aa134474a84db1d121a2422f841509564e0c66b44db8972029417f8e77274a19b443b845f082a4e0c26d50ef89a21f4a449c30f22c50286050815700991f3616c90ee84f702e426284931d26001c7428e9d012a1f3474680a72db20c6418a8e8f1d123a2c0df827b0ce644ec40b915b100620b40ef97e90c06394a3e6c4c50172224a249ce9d0f9a107474a84151d22004c26780071d0a476c74b84ab0926029425a897323d24d94a6d866d23ea02dc8e198a3239e017474482fb1d1609cca3751f59d2e02947468709052e581c5328e8f00ae49328f4ce97000e3a1474c860b0c46335a8edc7cd083a10548ed8e9923d23a042b09440a3d31f3420a841d23b602e4009805b000e045c0ba51db895e5b4a3e6d73d0f9a45963448e888f9b3a748ed91651d2e133c0038e8504f61f3417d82ff31463a323e6d73d0cda133c22e85330ac23a040de91af1d1e0294a3793a91d161f3474151db800e3a14267845d0ac23a040de85332e7a19b40458e9d04f60dec89c51af86fe5304c0f427b84f60a0474390691d1945960038e85099e11742b08e81037a14ccb9e866d01725b64747837f012a049418a87e31d1643f4a1540a980a21ee43ed9240814b02940549072a29b001c74250f7863a0a9a83dc71109e941d605380a320e73a140038e1c9ca71c1427a492981460c04c1b83f105ae0b6474583b7207d1fd684687bf00a11fce0a48e1c8fcf051474247df9d3a0a6c70e47bb9d36612c74a47778a82115a383c3791d1d1a960e781171d1e05c4c444671a3323a42337c2071d1607fc74385330032192c9268e9b0a823a4c344866789a2118a325c2fd1d1a514c88245438116020c17d84110a8619b4be9902704e21bec1398e8b002a3a1c17e80231d1a013c3dc885f08a214cc09c8e810a8244149268e9a8a87020c2a18e8d22e2522474345438822022c22988690f86020c17e92cb30263a2c00e8207204e1a1c34081491d024bfcba795be8a7b0e24740814923b5104e1038412891f02fc26391c288630a1c33992c6882702dc150830b04d6017474e80370072519c01c803730f23a1c150829114dd087e1478e8683ef12dc01192490f8621fc3dc87e710be029418584cd09a63a5474d91b12dc214d42a0853b0cda19c433785331d323a040fb84dd120e123c7428165082507de048802324921eec405830b1ba6375438287070d1e0cec82182d703ee087a209cdd31baa04ccc2997df01860e2474194351d1e0eec8214363814a0554c2e4311870e1cf490580d92052144a170c4d10df9018618880611d1e001c7428145037a0b847448363102e423409285412db23a6a1b1c1f3295a0942170c0071d0a05140de8dd31baa0c5c21882a11d1a3a7405387df1d36150409287e30fca20c4421886907660ec43bb836308ae19bc34a8451064e104c1704431862e02e40038e85037a437c02e87df1d22004474d840d04d615043369493024901860308e9701960c461488e9c8197001c74281bd028a12dc05484311d120de406588650a7a44a4c4b8e8b040e0c4404683011d1a0a84b8094450cda1afc8d78e9487eb06a43f99031108a3f34a2d83f48a7b001c74281bd024a150474d808d06023a3405b91e88197001c74280a9096e05140de8dd31baa42344018125023e446c0ec85430a7a002406581a90fea1fec46587911d3a19bc3258707125110c61bc81f304ee0c1c87b824c80c30de40038e85028a06f40308e8903e609dc183824d102e4234429812507ee14cc2a087931d36184cbb54061800e3a140308e9121be09cc1508e8d0862029c1808379042605140de82d705f247cc158882d105220bc894883f109e200c88d83b107e20764a8a8fcc88633a741bc8bb104e60de40a2826108623a2c81f83b7257e2144429883f105e0ecc0a785898d2a317a218c2d9159501861bc83eb022e2ec4be0842904263a74333865318b9001e74e8007229a3a3c0308e9320ea10c414f8e8720f63a5c2c486a530f2394c74c9073001e19ac8fa8bd3229f0de47404e53800e10c414f8e870d4a3a440308e930b1241d474e907b1d2e453474780b524a60de48a746a5800e10c41508e8d053e3a1c0308e93229a3a3c90286a51d32058c7408379147714e47294589800e10c412e80611d2641d474e829f1d0e41eca544431a0ea001c8a68e8f08625f8c7408379147510c674e907529623a643bd80611d26162474b90df1d22001c8a68e8f06ea10c47439879229e3a048b2838f00221e0c54e94672e01453e0e485393022394c3f28e8d10d20c2cb9392c31d3510c61ba80611d263a7483a94b11d32001c8a68e8f006e07fc8b282431d0219140e498110fc6229c218866d2e0141d61398e9d016a0a4442ed2571d0d052e922905280c3001c05a83192435001e74e80b51d120184139814b1d3205bc90295091d36217474997e720ea465c7458013003a3a1cc3c81f924fa5414336855722763a04409880b043e0b64746837b000d21760a58e992a123a6c9028e9100c209cc7448e9d016a19cc20684bf08a6219c8a090fd10f644ec7458315012a50fc2668e971d2a217474680ab0e1238e20a5c0b5229e3a5c263814b213f5404745414b9d123a7484f8e930ce6453c74b814b1d22) (q (ReplayFast.packedGroup 6 0x423c749868301aa3a0c03081c507e23a2406b80d9012a46143eb886f0faa208c51d88530fda030c00a8dd3082247a4a2287031d161e4c3cd81f9077a3dcc484873d22be06241c0837d0c4a1b2c2d751e98d5611bc2d592450e7a1af48f452458f36158c30052418d0603547418061038a0fc4744801701ae036404a91850fae21bc51d87ed0186005474d92411d2a16b4a1a83bd1d16511435e86ab0e7a11bc2088e930aca199a920ce83240a48a62e08488a40b1aac35f91e9ad963a2a8c2d1e91d3612fc25e8e931d2a3c1633391851e0947a68478e93096e3a5c8f484bb1d2947a68f484eb09da2af4a1186db0e7a158c2ff508f8ac2199a51dc68301aa3a0c0e280d901ae018400b808d211e3a6c51d84b7096a3a4c74a85610d0a5f6a51dc01701ae036406a8e83038a01841f88e890d0602342598095211e3a6c4178817002a3a5c8ee80b91d1a387413f83250e0a28ec74984bb1d2a47a4336913b31423a2a8f4c6fd0e021aec873c79b0e79423e25f8e9314771a1493e47a98d56511474543f181b2035c3f883f10d07025c052844f812a131c74b43f18d063a4c06a8e830f520e2474781c501ae03641c7873d06ea01842278e97096e1f5442a81c500c2005490383f11d160edc35e94a0889f035474187a907123a3c3418e93002a09ac13981c5025204bc030943f098e3a1404a80b91c3a05544b48961089e43b2341c7a901ae03641c7873d025e005c34186668d171a0c345873c8f53036406b80150bc31fc4138408388de0edca8f4061802a0bec2f0806104e2020c74080d701b21fc2041c2fb0f5200542f0806104e21bb404a8e9d0db21bac134908f1d26021c06180830fea38740a48121a916048474d85330a7217fc74c861508251fd600382a10172015c7428e8d1d2e05143848980891f48c408f81271d3614cc29c85ff1d3218543f3408385f61ea400a85e100c209c4376826904e61bac336908f1d26022c0418017001e1f9484688690f7e114c3bb8457000a10442068e9b0a66013c74a8e910c0238742dc85bd26321114873946a88db3a5c9be80bf01723a147468e1d0286604a030d08f1d261ea42f0808b01860dd41ac80610cda1a0437586ed0fe25c3c06c85111d02180474d92310fca21a43bb406186b20dd48478e930f521aac2f0808b010e020c17d80c3002e003c00a826b04e6123c74682fd06023a2c74786bd0d7e0e241c5873d1d2a3a0481480dd08223a0c3fa8e1d000e0a7c7428e8725c2624451d87dd1d3221b4030844708da4e0c74b47f582921fd2247d3b305423a1c70e8009091e3a5a8e2c017002a4ddc34486bb06b25c3c333514d81724782847c5e1002e1a2493e4861a11e049a3d4c5e105f6030c00a87a909a2134c2668e931d363a54430827106ea453474085412462423e84796e0a29b00542f082fb10c209c406c838f07123a3cb1e920490c31ea42688e93099a3a5420884d31d36178404580c3002e003c336845310c21fa48a683b72b4650d43f880dd1d0545363d486f50cda133474a84d31d36134474985e105f6030c00a82d51d160c147478409238a0dd4519d2c11d011ea62f0808b01060bec00b800f002a02543d482d51d160bf41828e8d1d1e628c05d8e1d1d0a240433686810d12514c74e8e931d0e45c41ba8f39071214f40aa829b01ba3a0400292091d05240637e833504d51ea617d80950bc2005c00780152b461ea43f882710dfa09ac381833507fa28cc74647f18d025ea23d4c017001e568c1db85e105f6030c00a80d90a2203742868e8109123a0c74a87a90cda1a2474987eb120248a474d47eb87be429c1ed47a984e21c0c1fe944517351786744830706063a3c74583c91d120bfc74682fb0bc2628c70e83071d1e4aa474291c11d2e0c0c745808b0106005c00a82d50d7a100497e83592e1e1e7c8c586eb1d3603643338e812cf63a4a2f0ce89060e3a3c17d85e1080a0c0c745830707923a3a2f0c4cd1d2a1344749841109a63a6c8e08e9706063a2c17f8e8d060e3a3c045808705f6030c00a87930de20b3c16a82e7076e0f5c7438e8303e616b4a1a87eb0fe21ea445480230bc23874304914ca383131c8e8518b8f3a1af439e5185899a1aec9d34e779d0a025c7468143037a0dd414a913310aa621c1fa87f58fea047a1fac143037a030c0009371314a462a004c319004609cc05280491d3a0fd402791c30f721efc05d8335065e213c42f87db1142200c7428155230a3a040de8413001239dc88287011d1640fcc439026a30b3a140aa80a50092461474781bf06c647040ef8e9b1d32180c2a985ff0f261e6c8f48375310e0fdc81f9205860a3a2a8f4c319253e005406b80d9289609c28c2c3190712485cb5a8e9b0f261e7425c81c10c12178c299982b04161a0413844139d0a045c0de9185023e05c4747837508025ad41ee94571ded03260e49157014a625c74587b910be002400080c910d60c1c1808e891d1a104c70e8e77276a4ecc81382731d0e3a741fa837523860ec405d8e8487eb13440fb8e9287631efc42088030f72213c0e4814325460d8c1d983f50761395e0e480a50286476c8f487b922ae217c3ed8e61023e14cc0048e571d2612dc47598970cda47d69da8e8aa3d3029402651db839200140008023023e3a1c3f293b310d239de33688eb3165136e13f96d08957) (ReplayFast.packedGroup 6 0x25c05290751d2e224c746412181ae3a040e1806102fa0484091808d211a2ae40018e930186005418c827106ea0d649188e9b09a6123c22ec79f0729048e0018e9301ae3a0400a84b3097e12dc74d8e97063250fc8ee8271012a0d6405c80df1c3a14442868e772d4904860be80031d26035c00a8123062e1a0c22e8e8d024209a41ba835901be144428685e5096612fc04a8e9b0f3e5a922f2c0d71d02070c03080c3224244d40a290728243179474b8123062e1a0c06b8e810386000c74980610186131ca1f8e9d012a3a1423680b90f7238743ed886b028612fc090879f1d3517961308123062e1a0c33680d71d02070c0018e9300c212dc3eb88690eee485c74d445d802a013474b845d22ea45c41508e870012387222ec0d71d02070c0308123062e1a0c0018e93009a3a5c25b808d211a030c1ba98ad3122448491885391d0a04ec74d8e99017618540f7412382463a720c3c0031d26035c74081c3018601848a985391d32150474d912102761f3c3f492bb030e3a140cd91ec871b000c74980d71d02070c061806122a614e474c85411d36448409d87cf0fd2499c1de819b257647b474241239d1e000c74980d71d020c643418123096612dc04a8e9726fa11b405c8e850f7238743ed919302860dd4352412381ae000c18c86830cda3a040e18e9300c2030c3ea87d7011a2154434908d070248c474d84d308a6104474a81230f26123a091cf7307f23a2c1db86bf2a41000e091916501ae3a041bd800286130a1c74e4123802e048c22f425f8e0a48ba093c3d71d15048e001837501ae3a0400a809304e20dec74440038006133c74d80d71d0212cc0e584c31d2e02940618061224204ec048800f00b61fca001c0d71d02018400b800f08ba117c299866d00063a5c0918e1d000e453405c8e8500ba016c0de827304be04ec89c8e8882470c24746801708ba14cc22f80d71d02030c091854f1d36072c093908d029241d43368061256e4592091c3091d1a41d400b845d0a1a424c06b856b26fe048c84687bf07190c2600182559d2e013605f88928007005c22f866d08ba035c7408061014a199c74d854f1d3219d470e85e502464dfc74687e3211a0c2487e87bf1d12013400182548ceb001c24981471d09179600b845d0cce3a6c2a780d7024642349bf87bf0bc9199e052801708ba14cc06b8e8100c2030c0e584b922a5179683a838db0263a72184c01506120c2c8e191e3071a3a5a26ed1d5009d118e13f91d509b5048e06b8e81018614cc2a7937f02450fc614388108613035c74080c3002e0fc4185830d06123a247478e8b08ba117c299866d284e1f84a1543f181ae3a0403080c3012a628c04b80bb1c3a3a140a181bd22410e3625a8e950d124714480438181ae453a1bec68b08bd0ae618c868904e2118c1ba8533286506163f788552531035e03080c3002e035406b80d91d0606141be830f06360c547468e8f1d1641d41de838d05723a4c8478e9b1e0a3a54a1a84bd222d0ae60c2830f1d1a0c64744827d06363a3c18a8e8b24de061418c8e8901aa3a0c18d8e8f062a3a2c1de81f9061e3a3483a837d0126018406180171026456c87587e910c60ae40c484bb0d560e021c6c18506323a2418a8e8b03f20c3c746907506363a3c04980d51d06036406b80610cda1a147498e9d0502457c88a824e870316ac2448e9486fb061404780d51d06071c0e28e9b04a74934747418594760e0404a809706fa3a3c1f88e8901aa3a0c06c80d700c2005c2f282530d56137474a8675071a461439e86bd080e3a2c1ba812f03f2474c409915b21d621b443182b9030a199a1c6c37d071a3a3a33ac0d701b20df4747825309ba3a5433686850cea3a4a26ec6bb071a1cf2129c5e514760e0404a809706fa3a3c1f88e8901b2035c06a8061002e5cfc37f866d0d0a1c1474986751d2a48a4241848b09d6485c74b8375096e137490c82528ceb28ec1c08095012e0fc474480d51d06018425d97d903763a1400387a51c39179651d8381012a025c1be8e8f07e23a2406a8e8301b2035c03080c3002e00543c9879d0f3e1cf474d81c70cea3a5425e85ad011a1f543eb87ed114a43f443794350bca0edc299866705aa3a2c91691d28ccf1aac31c846f0cce10447494a3b87020fc474486778b5e3a7233ac6bb24510e363ce838d080d0e061f88e890f522f7c1f88e890d060e0474581f90966035474180610186374c6ea84d3099a3a6c74a81c70b5a104404688630fae468c3f6914110de19d433b94352dc211bc1df853b0d5e410a3d4d7cb1d1a0a0ca7b8e1c870303547418381038e134c74d4381896603547418061011a1f5c3f6886f010712cc061801509a2134c2668e931d363a542d694350822020a1bec0d51d0601840618015038a1a0c51d87ed06fa12cc26884d3099a1f5c7498e9b1d2a21bc2d6943508220ef43d4846e86fb28ec3f6868301aa3a0c0e283f11d12036406b8061002a0df433686851d263a742d7915f1d1651141c086ab0d7e3a6c74a84bf0b5a62128afc1c500c2030c00b81f9077a51bc89d81890976204c2d58e9521d6122435582b88b5f0a041438e8d314638721c0d4450d7a1afc39e85c524890df604a8a3b0fda1a0c06a8e83038a0fc474480d901ae030c00b8015230a49041be8e95240a51148408e8b0b564a321bec0172482))) (q (ReplayFast.packedGroup 6 0xa2c05d8e8c841308241c3827084f7000c29985391d020e2409c425f84fe0bfc83a800322ae456c028846302764dfc0c5c3750261062626f8e9c830f135413f82ff20ea19b4b3c91cd1d290616748802504fe097c761880c82e73a040e491ba828f416c74841238c6619a208cd0f51c39035e00185330a6a04cc0b28e98811b0c2c13496391d2609ac206866d1d3a095405284b70a79021618690b8810742a49cf4061b00e3a1470e8e8d00b2050c0428089096602540418e8900c23a3c06b83751cee0234301861322f6077c74c80011002455c050408d86ea3a1470e8059022e022425985ff0bfa0234299876f0b5614249b88e831cc21f743f187e910aa20c40c49207076e3a2cc0282d7052a47ca06bce1d02861a92046c4b30bfe035c2fe40619d0a38740418e890966016408b879f011a17fca6c806101af52ac74a84bb1d261a242a7855904e23a640b9933926a646aa030c4b30f3e17fc29980590286021400193711d0601841db88f9081242341c1838b0f7e0a54b62408d9d0a38740a181170966184cb4e92db1d3205cc91786890d0e3a4c25d853912ee3a547e5856c81070214044808b1f1901863cf8089096617fca6c85330b56464447c405986320c6c74494791d1d000e00b80d71d02000c74980831d06036c06e8059096612fc25d84b71d363a5474b85bd0912120435d873d0f364154a558e850c265a7474c8319061e0c6c0a38e891d1a3a3c13d94791c39016606b8e8100c2030c0918e9b00b20e342698095011a3a5c9be91dd01723a147468e1d02865252046c38d02463a6c0c2805901ae3a0403080c3011a3a140de8186811b062c1c681231d36061402c808d1d12000c74980d71d02018400392831c3a3a348e383f710ce21a487e87c308c6046402843f780063a4c0468e8902463a6c9418e8d0316001c70e94e70cda018402c838d030a471c26980831d06005cb7084511d2a002c2de88790901062e0468e8902463a6c139818b1d0a001c9418e1d04fe3a320c5c38d02463a6c0c2805900063a4c06b8e8100c2030c00781bd2392062c892438d80b2023474480d71d020184061838d06363a3c0e491b6871b41d416a405982463a6c02c9075030a0b561878e8c80b3000c74980d71d0214e474c853302463a6c1fb80d71d020234744837b00b23a3c0018e9301ae3a0429c8e990a66048c74d806101860e043f3912080b3000c74980d71d02023474481231d360dfc02c84d3295a01840468e890cee204202cc30f1d1a023c0468e8901ae3a0403080c3001e218c890915b02760c5474591d304e609fc02c8e1c811b0c64046418b8276017c70e408d82463a6c0418e8301ba036c06b8e8100c2030c00a8185011a1fc42698271012a0dd48a981c91d1e1e7ca1e838d2d49046e0a48050811b035c740818b023604740918e9b030a020c74180dd01b6000c7498061018600543f884d304e20234846848f0f3e1da41ca418b82463a6c0c280831d06037406d80d71d0201840618015031638740038e85037a1fc413883752241062e0018e9301ae3a0429c8e990a66062c0918e9b030a0184061801505aa0fde0de81c91d0a0e04747438d832210121c0c4d30f3e4eaa16ad1210fae1f441ba8869000a09c433688ea8317048c74d818501ae3a040308e97258613147428095037a21ac3dc846d1d39061604b80a5012a131474b412381063a0c06e80db002a06147448123062e062c1ba85e0831706147448123062e035c74081cb00063a4c2a0806101861a0c8a9412382463a3c0018e930186035c7408381039615040309152830b061474680d71d02072c0018e930a82020c741806101860c3c341912522a60b5409d837506fe3a1474780bb0802062c0f442d5830a3a34187868301ae3a040e580031d26150403080c3030d061606b8e810396000c749854100c2030c83a81851c3a001c7428187828a44920c2d07501ae3a0403081cb1f1904863d8949d08b1020e0018e9301ae3a0403081c302423a241c68e8d030e41d433680831d36150425f97390fae04ec4348459001610348d18e9104e609fca218e1c8107020c747838d1d1a061483a82d5012a048474480d700063a4c740879f07ee12dc97d937d1c3a3a14b5388f287ef020c747879f071a3a340c2907505aa025406b8e81038605f403080c3002e003c3e787e907ee0dd420483b72b46062406f85ab0a1a5a921fbc38d1d1a41d42f24083871a3a340908e8901ae3a041bf8082871b048474480d71d02070c030830f0d060b54c518f8d1c390b5606b8e810386000c74980610966133426987d71d2a3a6c43484110a8211420c3c0d71d020484744837b1d1a06140908e8900063a4c06b8e81030e12cc25b92fb012a4df470e88f31d09061e74680831d1e41d406b8e810386000c74980610186454c29985410a723a6c74c922f313e1c4a041c18520ea048474480d71d02070c0018e9300c2005433387cf0faa24141c681870fd221b442a85330a823a2c1db8e9b01060b5404a86ab0d7e3a54208846f0b565a943c983f68ccf000c74980d71d0212cc25b80951d2e02e49be8e1d28f23a120c2d07502423a2406b817d15723a040e180031d26030c00b809306360c547478e8b06fe0ef40c2838d031212fc25d84b70b563a6c74a8e9709121bcc30091610a1a4572090c1210247) (q (ReplayFast.packedGroup 6 0x3a3c89d9097029d0a360a58e931d3a0774744867301961c1412a8e8d0502296a12ac0cb061e0cf20eec0cb000e3a1418c97d3276a5c04a2898bb1d160044743805d02963a4c74e8097016e02e47468e9705fa0b6414684b72d35052e065814b03ba0a8c74382551d12152cb8042559d3a43bc746814b01723a5c38482a31d0e0a340038e8504aa21f4418814f1d1e21ec8ad81dd011e41d426882ff03e6624c191824d1d160b5c1ba90af2d6a1004230845f07a6593a151c1dd1d3a43bc746814b01723a5c384808f28a23a2417f828104aa21f441885aa84ab077474e90ef1d1a052c05c8e970e1241d4268825508bd07c68618e8083bb3a748778e8d029602e474b870920ea000c33686891d120bfc14081dd105a20cc8ad887f049e07c40f98e87006e006c12ac415083a3a4471c8e9483bb43bc7468e9d0d123a2414082ff029602e474b87090b55052e8778e8d09a2032c74e80071d0a025417d8319062a0c6c7448e8b1d1e0a040fc814b0cda093c8ad882d29be21720a5c0071d0a0c6c74781bf062a3a2c8778e8d1d3a0c64744828105f641d4065814b1d2e1c240a7882d1052456c43591d3096a12e41bf8e951d363a0420e908e83b30b64191414b8172052a078ce970196437c05c8e9d24ae3a1cc3c829114de519c53840cb81963a3407880a504a903c60658e8d05463a1c1508e8903e602dc1398e9d000e3a1400180f1314612cc0ec808723820c1c1818e971d1e3a2c877853b09a648747498e951d361044304845310ca219c45290fd04a20dd495985e30bbe1e4c2d692d31d05076674e80cb1d1a03c4c5184b305423a2413980071d0a43bc2698e931d3619cc0e097d881e30b54065c0cb1d2e02e407884c3012a0c7418c82a7000e3a140658e97017203c4261809506363a3c0df83191d120c5474581f905f609cc001919702760ddc897824d221e3a0c40b819b10a607640c940f181963a5c05c907504e6001c74280031d2603c419384c7012a0c6418a831b1d123a2c74781f9227606fca248817097612fc4018e951d3607740cd9499225e3a0a193c0cb1d2e3a4c139860301e202e483a84c7012a0bec18c83151d123a2c89d915b105a394c19240f181723a743398e890632458a065c273000e3a140788e89076a3a040de8145064e032c74943279d3a1c2483a80071d0a124c0ef8801100a44a441897e9029e0c9c7458e8f05ae081c81a936131223a0a249c0071d0a18242498e9a819703c474480071d0a0ed47408145037a0a7c743907504e63a740658e8f0956182474d924d235a1fd2255c4b703be201c26f43b5800e3a140788e891d3a1c241398003091e0ed409898bb07123a3c180814f09ba20cc749887f096e137a1dac0071d0a03c4744829f1d0e3a74384907504e604ec0b38e990ef612ac7498e5110f621f441f88b110620ed4354821b064d12ae24984ab1d3503c674e870904e6001c742800305fe03c4740848f0a7e3a4c2d5883310fe137c4838e9b0ac204e440a81328b5741d4192453f85fe12dc33984df10f645048ad924e81e30bfc83a82731d3a001c74281bd01e23a4c25b981a81e3001c74281bd05fe3a74384907504e603c474c91a5096a12e43dd40f1800e3a140de82ff1d3a1c2483a80f10cea3a6a29ed07503bd14ee26687d289bb3a1405280030266155c2b08e991d36056425c910a891f001c74280030c12182ca618e9a88df12dc910418b800e3a1425b84d31d3618240c440d79d263a2417f80a5096613342698e951d36035ca5697d881af000c0e081cb1d0a3a0400380d71c3a5b84433886921fa1f0c02884dd0276062a1dcc31d099a3a542698e9b082207c405284b30006374c6ea824903fe081c7438e8b05fa0b6423787cd0faa218c98387091046450415b845108a61ac4959853f0a76150446f8e81077262da237c0931d8e10260e581cd31710fd626883628763133c1b193651d32133c18c8095071a3a721b1c009238507661db92be823f3a2c746811f1d1e11bc746811f1d1e0554c5d81cf06ea41d4024800307624434130836312a625a41de8e830326066c0ec8801100a20fc41884090765047e17e815531760dd483a800307120e2c1c18e81226a5b1425983750f721efc3ed8803023e04940ef83f50a66180c2e783fd0bfe3a6a236c2611d1a05540e7804908da123c747838902e225a2247c2611d1a11b412c825d052a0554c5d81cf00920c0423782cd12d20b5c0b88819224d11b612c825d052a055483a846d1d1e0c0423782cd05ae47c43de882c88df0554c5d837520ea000c1db8355257e214442a915722665b141c78e8088db0a540aa98bb06ea41d4001838907160e0c74091331062210c1d984091d165b143dc87bf0fb6200c88d8ea329363a0a204d0752fd20fde34a8e9c87633a3414a81cf06ea41d40248003221a24841b1c81902e1002605d8e8502aa4ecc74380bf1d2e0d8c00494f086c73a7405f8e9701763a14c5d837527663a1c04b8003052601443df9157100621041d88e8107123a3c88f83631d323a6c8c688190012625c8fa43b1812e02fc74b93b31d0e0a4c02887b90fb602ec74283750046441488d8e8b1d060ec49da82071d1e0cbc9b0438d9d1a0a641c687bf10820124047815b04de0dd488f438d812e028474393b31d1a056cc0940a18046025c050804f1d0a) (ReplayFast.packedGroup 6 0x4660018133027604e402780970122001c70e80bf22063a348268ef123a20c0431d876d05aa3a2202cc0030266013c003805926fa05ea02cc0030266013c003811900b23a3208cc0071c3a3a6426a8003027204cc40c813b06ea013c04b831d0182079c14a80510f7e1f0c420887f0312181474d909526720ecc06bc57b0b0231ea02cc0bb02f5013e06b8e9309a2001c70e814b1d12061c0278e8103923a3c9b98e8b02321ee488c9288809f0164027814b1d12001c70e827f000604e41ba81190f7244648e9909e8233016408c8e9701ae3a4c0038e1d009e052c744827f028e19c202cc0d71d26001c70e804f02963a2413f907503ba3a3c9b98e8b00b219b489d91190f7206142ab81ef9d32056c0284185800e3874027814b1d1209fc08c8e9701ae3a4c0ee8e8f26e63a2c02c866d227644643dc81471d22061c74081cb1d36153c04a8279144101660ee8e8f030e046474b80d71d26001c70e804f02963a2402c8e8103963a6c82c818480b3046474b805901ae3a4c0a58e89009e001c70e85570ac23a6474d860504be21ec0c441dd830e035c74981c9039a07c20c3c1871d16540406b8bde830f046474b805901ae3a4c027814b1d120bfc0038e1d04fe41d4a3788630cda455c0a392251d21051e01292488233016406b8e93009e052c74482ff000e387413f907509863a7404a83151d160464431946f22ae19b495e81468233035c74984c3012a0c6c08c4173837a3a1208cce8f098607240e681bf1d023a6c74292430ac241b430b86e10bfd01660c38e9b009e052c74482ff20ea001c70e827f023201640b98252830f013c0a58e8905fe41d40038e1d04fe046402c81731d1e12e425e8e971d2a0c6c896405982323a0425980d71d26013c0038e1d030e3a6c25c84bd1d2e3a54896934700b21b948f78e84830f0464740808901ae3a4c0279075000e153c0c38e9700c23c2c9cc4187800e387404480d71d26013c0a58e89096a3a540c397da8233035c74980071c3a013c0a58e8904fe000c08c813102660dd42ae85611d3612e425e8e971d2a3a7420e912d062a3a2c8e991190f72136c95e801d1d225c14580905a8233035c74980071c3a013c0a58e8904fe41d4001813b103204e42b08e9b097212f474b8e951d3a44b4c099203062a1ee474792791d15035e00181dd0112046406b85330266206409c41dd82963a24a5680071c3a013c13f82ff20ea1e920ecc1650265035e0ec84bb01ae3a520ecc04f02963a2417f80071c3a09fc83a8121a95a048206bc0d71d2e44b4027814b1d12001c70e827f1d3a0c543398e8b2276206c88c88690f72115400284da8233013c0a58e89000e046206bc44d009e052c74480071c3a09fc06b909f02963a240038e1d009e09fc22680d703b2484474741d982963a240fc84b7000e387402782ff04fe41d400181d910d6218c8e387b922b614cc028824d02760dfc0998e8083b312dc0038e1d009e052c74482ff04fe41d400181c91d020764126881b22321ee426d8051000a04ec0998533252107660a583771d11052e18c814a83170ec474d414b889e013c83a80071c3a3a7414c8709012a12cc0c584d11d260ee426984cd04e23a6c74a83750812052c74083892c0e3a3a0a5c54110c25b84000814a83173a74c59866d0966001c70e804f0e1241d426984cd1d363a548d8914110d221ec3e184df120e604c3018e85027607ba0a7c2fd03b1013e746804f1d39032e9068e84814b203c3e0404f800e3874027866d0196053c744836327663a1c0c58e93009a02920c5c00707ea38720a7c04f0ce63a4c187921a829721a43e1924881e3436413540a583ee3a5a027c0071c3a01341878e97012a029425984d1099a134c7498e951d3646c4433914121fa013c06592c900463a1c9d98e89274644ecb468e8e8197001c70e828705263a249d98e86809f013474b80071c3a133474a84d11d2646c443487c310ce43f48a084d31d3612cc052830f0dea032c744868701e25f7402740f1800e38740018001004a008c7488e8722e207fc9b78375070e28ca065c0071c3a4e8c21896a71d1d001e0ee800701963a3418782550dc60252065c1dd0cda03c400381dd0cda052c7498e9d096e1c241518319012a13340c58e9510f61044c3a40079d3a02dc746829703ba0a3474486870d023a7405b8e8d01723a5c384814b1d2612dc33680071d0a032c740848f09be21ec43e91411062115c0a7853305ab60ac74740cb851a3a2474e80b71d1a02e474b870902963a4c25b809703ba19b40038e85000606f406584df10f621f443b91411062114c2378457029e10447488e8f10d63a5401c866f2e8d032e0ee828d1d121a0405c8e97016e3a3404b809102963a4c0658e9d000e3a1430186091d360b5417e83011d163a3cbf0879f29b20e0ca0a85fe85ab06f425b886b0e124542146c14b1d263a7405c8e97096e02dc74680970122023c0ee866d000e3a142d782ff05aa14fa0eec14b1d263a740038e8503ba3a24339828d011e024404b80b7017216bc7468e970a7e0bfc25b82d5891e5184bec428d82963a4c74e81dd1d1219cc0038e85051a0a8c746804d061e14ec74b80951d2a12dc26984111d36114c832890685473a240a58e9d05020a8c04a84c701ae3a5a151ce9d0502052c7498673000e3a1418a831b1d16)))) (q (q (ReplayFast.packedGroup 6 0x32c746800302620e0c1c581471d26052c743814f02423a2a0a7c04f012e0adc0a786ab0e0a4da20a5c04f26fa0014740800301423a44206970308a23a642998380828f013c0028e8103963a6c0e18e83000e38741d892ab0d1504c6027937d039e016402887c310fe1f0445388310f7220740028e8103863a0c0e5800b02323a240658e8d012e023c6e98dd526c63a2c0938e870df619b474e87090d46137c35383230daa4fca093c1f50569048610380828233001c70e80051d0205243d4800b000a3a04027808f0232070c0e58e831d3601443dc9119242e1e7c1ba840523a6049a028c04f012e001c0288e1c82331ea402cc059009d032e0028e81009e02ec74281bd00b3025c00390ed1c39002e0028e81009e025c0038e1d1d1e072402c8e8d01763a140a1800b1d120c24a31400b800a3a040038e1d009e016474680bb1d0a002c8b88e87121a001c70e9171043d016600580071c3a0164145827f01963a1c0ff8e8880b3013c04b80071c3a00147408e8f0392218c8ad886b0f720164744837f08c5016600580051d023a3c0e480071c3a013c04b886b0f7200947488059003a008c74381ff009e023c0038e1d000609c4336801b2e8e105474a8e930f563a7202cc0051d023a3c0e480071c3a013c04b9136804b001c70e802500b1032e027808f000e3874139827f04d23a2202cc04f012e001c70e8003028e012c9be80ca80173a3c0058e8906ea001474081c9009e025c43588630ffa44a402c80051d0207240278097000e38740018e9726fa02fc7428e8d23264aec74198a71d4501660028e810392001c70e837500b244d474640a183fe4dba02cc04f000e38740028e8106ea02ec0048e8504c2395a005c00504920e42002c04f000e387400280bb1d0a05540a5800b2232013c0028059012e001c70e80a106ea1dbc08c8e89026209cc19791d302423a2c1aa90af0e7a62a42ae8e928263046474480071c3a0a0c098414b809e46fc002413182323a24050837500164464427804f000a02ec74280bf1d2e025c8e98e8b02420edc0988e8f037e607c18383f90cda21ac3c99709096a1afc74a413180b204b4027800501763a141eb83dd03720ea49f78ab682430464744800b223202841ba91d31d162284027800501763a1405f8e9700b214cc04b80071c3a4e5c7439281297e46fc0438e8f2e2a1e7c3c98e9b0c12178a08cc059014204b40278005000e387400482612fba248a050c00500b2013c0038e1d01423a24004876b023102860018131009e001405d8059000e0284005885f009e001405f8e9700b214cc25b94ad08ad046600181310016217c027800500b214cc04780071c3a00248b8866d1d0e008c08c94390aba3a4c8df84568233013c0038e1d000a002433680bf1d2e02ec02c853304e64dec050c17b0aae3a4a005c04f000a02ec7428059012e001c70e80030f72002c74480090ed6028474c854d21b204648ba920d030904660278005017e3a5c05d8e8500b2028474c85531d3618240058e890ffa025c0038e1d02aa62ec0ef40a180b2013c0038e1d000a002c74480090ed61ee405d8e85012e000c0ab80a1232a3a1c748917103fe0e1c9b7400b8f72001c70e8283009e001405d8e85012e001c70e815500a1001602c80051d26158474d85571d32001c70e8e8d02323a2412f880110f6002c74b84b90c0a0622005c059000a3a4c2b08e9b0aae3a6474680071c3a013c05e8e8502ae0704303853c800b3a3408c8e8905fe001c70e827f00b214cc00287b910be4464a56824f00161152002c0071c3a3a3408c8e8904fe013c04b8003000a452c0984005800e387474681191d1209fc02c8533009e025c1ba80051d36154c0f7400585fe001c70e827f009e12fc09081c11d0a4df49248463000a4a4440d4121809e025c09041199d1a0164299804f012e001c70e8003023204c43b78389070e3a3c1808295030e3a4c0a587b92d8a585c74d84bf0812471a0a5c1871d26001c70e8e8d00060464098829507123a3c180804f012e3a740a5838d1d32463474d84bf081221aa0a5c003026201643b78533000e38743368261029624ac8c68e9a830f000c08c8131070e01643b7804f0122157420f837c8233016409681191d2615742b290d926ed046602c812d02763a340278097011e001c70e81190f725fec74381ff04d2061613980508233217c02c812d0a66046474d8007009e023c0a5866d04dd052e25f885f08ad046602c8533009e023c00380030ab6158c94f90d926fa09c425b98ae80b3013c04b80071c3a000c09c813306ea04ec40c80591d260464746814b1d120e241c783871d1e0c0414a96c50f721efc3e0884f03f6210441883b306420c940c28e8703fe4dbc74883f71dc9061616b830102760dd40278091011e001c70e82d912523a2cc5d8207059a3a141db81e72c5e0fca0a5c0591d2652b408c8e8d05fe001c70e827f00b23a4c00181390266206402780970f49046602c8e93000604e4099881902760dd40278097000e387408c8e8f07123a2414180510f724464c54411980b23a4c0018139026620641ba81191d1252b40278097000e387418380bb1d0a06fc1f88e9c8233013c0038e1d000604e409980090cda21648118e9480b3000c09c8133103204ec0278091000e387402c81d923320464060846b3135) (q (ReplayFast.packedGroup 6 0x2d942158b6687f3010c92a43f7807e49521fac78d11890fce3b287a087e3488c3d043d787da319a1e9c0a707730ef440f43b783ea2de493343b589924d1c2ae85610e7a18e491443b3a58a5b821d8c3b10ac2155c7fb43b19fde154c7f842ff84fe0bfc88e438f856604821c6c8e70e46195a1c5c42b2c810e0e069958c870317b431084c30add0df6082852b06ef1cec28285072d0a0dca1b1c6b510920f0219ec34d2efe5a52193d7050b1e60d428083258d1659ca191c11523390c2698590d0860f033c0ca43038a22143c82542e38ed6098486a96e9025a5e3439d87390ad615b4b8a84cf08b6025479c830d00aa087c15242db97862eec4688bb285ab36046dd42d1850a38aa167ce2b050609dc72a42c380320ade18a82cc856b160487c42a38c8202a2146c015001e090202fc03700bd0a2e26c870a84f714042828d5c84f31b7c92f425f8856528a12ac43b0a5d094e1a6810106e5093e38f871b262109361a681fd2625087e020803702ed07f61ee840483f70d34b3941f7869a07c6318974528d507be1a6812d0b2659cc9898689249a15ba0eec73f11b5076607493108317005c009810a831306244fe80e71701062607480eb1391061e18c9604830b132c04a400980123b4476082d91d9505ce2e58d9282af36646bc8da8829f14bc2d2414b8e661cec1ca41478dce264c04a41438f72605a098d80d1c79049e280983c824b1b5cafd41218d8a587208fcfd706fe3d7208dc5772b8904662d3852a81970b0c36140c98036190416580a988f61b0a046c077011e02cc45682ce8117006c8149692811312a4043c4af010702cc03b40618f1601663a196ba80a31ce43988392809f1b4431582e2804b08bca35400b928a25c41f68952801300247ee82dd1f71002616f82db1f65001e1878711067500169c4938d298a34e2001c6f90e0213343614001800a3a04004870700120dd402c8e8900a2001474080071c3a009474281430002013c04b808f0006002c8b88e870046192c0258e8b0f72081c3ed808326e2104a005c00906ea01647448051000a3a040038e1d004a3a140a180010116013c04b8e8d01820bf40058e8b1d263a7481385430cda3a5477286bf2dc5002602c8e89000a3a040038e1d004a3a140a18001009e025c00180091d1a0bf41808e8b1d1e3a74103981301061ee49078e82801301647448001000a3a0402780071c3a000c00480611d1e021c745864b1d0e45c40ff829d0d0e0e0c065408780c23a3c02c8e8900a2001474080071c3a00947428143009e025c001820701063a0c904801d00463a1c14e82e72e61018602780bf1d2e01647448051000a3a040038e1d004a3a140a180010116021c04b91db00961ee4064945c80b301440028e81000e38740128e8502860004043804f012e023c00182ff23820c1c1818e8d1d2e3a3c745837b226643f402c8e8307ae4e7c9cb819b1d0e07f41f3985b0c120b443368e9b080a1b6c9174059800a3a040278051000e38740128e850286025c0544051800e1f7a012c001009e001c70e80bb1d1a0bfc1808e891d1e009402c828b00a23a1a012c001009e02ec74683011d1e0bf474582ff1d12022c04380051d02001c70e800b1d2600943dc98b10a6609ec2a08e9907023a6a012c04f000e38740028e81012e046a005c00106023a3c17e8e8b05fe3a240458087000a3a0402780970122001c70e80030d1240d41c1838b2cce052429996c531621ee2000c0051d02013c04b80071c3a002c0448025000204849be4025824a3a340038e1d04fe023474440018016001c092804f0182009474a8e8502323a4c0028e811c3a049c74480010f721f6c88c9083268e14cc33698ab11f100960028e81000e12f403040019d0a049c74480051d02001c70e8143024a013c0608e8d023e002c08c8e93012e012c01280011d22416ca59866d0a664adc84688f8824f047c00581191d26049c74381ff26ed049e0028e81000e38740a181251d1a047c0278097011e5fec3dc87c1103a20c40988e8b29be049c7474131823e002c08c90351d2502360928e8d0016001c70e808d2b8504960058089000a3a040278097000e387405f8e9702430484ac2411f801602240028e81009e025c048808f000e38741ba811f1d12049405d8e85028619dc883412580160dd408f8e89024a12e474d84d502323a4c04480051d02013c04b80071c3a3a34060827f313a441c2a7937e824b0014740804f000e387474b937d017e3a144798e8c823f0dd408c8e9301120014740804f012e001c70e811f1d0e048474b937d017e3a1474681432ff61ee43ed81250a663b32090c1191d26001c70e84b91d361a241d8411f82323a4c02780071c3a0234090829d04c2047c742937d0972062a08fc0071c3a11b408f4121809e023c08c8e9303fe1a241354119800a3a040278007096e12fc74b937d00c3018474d408d83fe013c04780071c3a09cc135808d1d1a0a6474e408d809e02fcc5a8e9680a3013c04781ff04e609ac3b680071c3a000c1c1936f052a3a440468e8c8017001c70e800300160464744805104e601641c1838b052a0a3c7468e8703fe032e050808d1d21016613980071c3a43a410f4051800a3a040038e1d02920014740805902e6016402887c110621ee442f881d000a3a040e58e9b03863a0c00581191d12) (ReplayFast.packedGroup 6 0x472c4954b7985ae2884580d33b15770e848384a2187ce0f7c0be887d0a120fb4471884d122a234c2e48a2094df0f9c1ef83e314772874519d33b203128862b485be943b14242fa94d50ece4ab42b54a0987c60d1c37e484b91c61724aee46fda6762512352ca090d9a1b1437e8c6f0a1232043528cb717f62ef45ac847b266e4c641918ca902fa4ab442588e28dfb287437e8cbc943b14245108d528dfb50942fa876709ba1bf2504ca09143928862fa890d12091bf63d0890529ae0c6c33f86fc943b333463a84dd13d528262848c0118ea2f0c4f583ed26324c340be89fd8b92238c8be88d291cb436c47249eb99721b1c66249e18d160e5a4e4d2fd2a420e42495c71309d609e2472c92b1392239215dd42507ce0f7c43e85090b1e25dc294822305752726a1283e707be21f428483e313923bdcb14858f27b225dc111852906460aee25288db05f2081c15d951105492726a1283e707be21f41f189c912ee0ea41ef83e307ce21f4a1289c912ee14244f585292672264c40d8323268e53b413089e093d70f7c1f183e710fa50944e4876f0a12154c4f0825d04c2503c2fa88eb11b60254b828053093a0aba4f0c87d12ee1dbc284839706b261a4a838255093a00d415549c98ede142441f835721b2117c1cb8553132523961ef83e707c60d1c49588e493335fb4c344993a67214243b7886f0ada033440d48e5a1b645542c788e527b12516be88c76925724ac21b89452f2225da4a2c92b08720f8c86d834722a924ae28483e707c64d3c297858f128a1cc42a8892a928b0f7c1f390db0a1214bc9a7858f0aa6264c318940f0bea25124c9c3e707c6550cc04494587be1ce4318956711d70e5c4a2839491b70ca41978094868f14241f383df091623ac1a397910d6e25dc46d934f0a5e49d43318553064656ec55e947292ef22849ec48db91d60d1c21f86b707be0f8c1f390db0916236c4c993390aa625dc77b49938d6e0f7c1f183e721b60c8c2938569157a18ccc1f83a8902b205465649778ede1424bb797051e0218c41cb8945880a0974078492baa8660a408545698a124d449568568868f4ae41a34929ab5e1ea21a3c34711d61b3c364848b07be23cc662434791d61b2424583e307be0d1cab588f30e5d2436a1185be868f23ac245850907ce0f8c1ef90a32c7661a4baa841725c20d1a483d3db06d1241628494d513f656c2480c3df11e523e62a9940e91e718cc332933f269923ae3698c5c8aa7154c95693508aab155465e484b90961fe40d281cf03ae05d44b348e59df20c8a46fd7750bce567246dc5090bea53543b392f3255a15c4a0786eb2b752346366984e91631d3c3a48be8914f36046d548a181ee040c00d41db8376076a3d3c6d30f4d224e05e920290ff0e74b37487d88ee61aa43dc09d300119f63a5867c909f1cdc42748438f0e210a37fc0bf0dfd21e625b9260800f02fc003487782be4262102c2052fdd21be2c7983490db1dacbd9486b899a543a0a0c1412e5d219e13b961890831dcc42048658a0260ca431c0b32599218636a8d3690bf1b1c9d6485d869a595a088d0a30221216e2ba90dc90b3516cb7e48558e862392429c3592e31214639f9536909f143c42d48498f124f92421c7452d0121063a48dca907f0d5ca14483399ee344c2e88d0690531b0c2689500904f56dc65248238082433240fc1bd028a077a0edc09b03b52076185939a9037042c0878043269d070e0e1980a903316f484048178e6653923dec6270d2215dc3de43cb879645fa40ac96b03ae2792408c42b0b024cd2407c10527b120363488d2a900f58d415a47fd8e964f423fac62709661a3c38c825e8c5f10a4a51442f8c4e18bc21747f384d64ecc31b86648fdf1a4436a90f88f7b1ef47c447eda1f21df439188948fd71e7c1c9428b8d9e0a2a3f4c26504211f9e3a193108fc34fdc3be47df8b32431a3ebd5790fd51f560c1964483b31d0c0ec47cd8b321f323e9d34f2ae64bca3e8c6d111cd1f3e1a593c68f9b4c1498085010f87192c29447c1a46e51da3dfc5930add1ef638c86568f7710a4a3b47b9816211c23d8c07108e11eae281849d24651ea677584f30c35069607781a48f4b086c9ad47779b52060c50e472f998e54c45ae470996be2f0c1d08cca8e0f0264a2f46ff898e41ea356c76b0ad91aa63638a088d4f322c07789ea8d4b278436689e685cb019441382e48d471d043a18cea8d0f626417c46838dae231233bc47b3086144408680430076502233ac6c3062a1c02338d2830e2519be4cc965b19d10b7e16f8e9f1d41199e96794d28c97186ca85861c8c1718c482245e5849243da2f0c6972ce116be1a2836881e30e541cb831701e116ae18b827083f307e4356455788d2226c359454d869a5d122a5d0d92e01150e2fa96128a7f04b4870821f2e0a5e1229ec78d0696238226fc5f5282113762fa85092619136e3029562897302a439b9318896715d4ae244ab83720f84bc942d1a3fa1b0a167c2d1059d124e34d8d3c891f59fc678446f8316190c8588011021511b631387570e5d11aeaa2976e811b18cc05481232812080401e82ed0119118e8678461921e211c44b8abb0785115e73884911cdd11567528f5085bf018c74f8f2f05be3cfa229c95b07462ec2227c011002a0432218c08f03d1104e00a80192c76463c223440996da))) (q (ReplayFast.packedGroup 6 0x250e1ef85ef180924ae15d83df0bde0f9c472865303aa0f8c0f480b51256301225ac4b50f8924ae2f781cf032e329c4b8818301ce3ea47228eef10ca426c0a48f2491cb0f8c28a85ef16c514560ea85148ca707541f383e30aa74cec2a945d98a024174294459191264f022aac88327c507562c5859105760f9c1f183df05ae07542a9858b0b222d342aa959701de59741d687670bde1e844b1895307d64f8c1a281832ec622022aac58b0b22329464484f5199e41c49f187670bde1e840c1888107d647620eac3e307ce0f7c16b8b4d0aa61e1ca9f8555194a322427a907112de060c27e93b9218a4c44440888b03a2075485d88450ff620ec2db85b32d6e4b9c2d784bd07de12548ac45558aa61e1ca9f8749075a258c4af8953030613f4077851b262222044459031217621143fd883b0b6e16cc81c96b721a24b9c2d785d907de1254014809b0f8914561f383259dd607a430e42bb87ce0f7c15d9775255a179c95c850907c60c942c98ef70ede24aa27ac4f5139603a40738b8689eb262c48e80ef12850c961ef82bb07ce0c8ebba92ad0bce4a84284856b0c3615bc3b5841d20a50aee192851507be0f9c27a876f0e624ae428483e31dee163c9ec85290646040c20b82bb07c658a4c1f8444864b13d43b7876b0e8e1cc495c83df07ce11ac19283e305ae54fc80c87872c5223f4422855521c617249a8817d0ca62394475cb4511c62cfa472c3a12d6e2eb2329c8fd108a2394b5b90708aab0f8ca9f83df20321e1c46288ef2df23cc4c0c95f3307e155227ad2b907be0f9c235832507c6264c27a8ccf2a7e11ac5b18c050f1a322cac086a711ce5c4c12790b3085243e42d782130ca619ac65e44f593264ae41ef83e708d60f8cb2e83df07c60f9c95c84f5233a14242e0899308d6163c47590189327142427a85c1233a4ae41ef83e7064a0f8c4f589e1168523ae4c98561267214242948043082e5c14bb7846b01ee52d447549e18f0e172465889e916c21d1446288ab13c215cc2c790d712dd27865b087450f0e231448785c90a124ce429484170086288487188d30ea22f1466089932e0a15844f04a2187d62884b7c4b438a1217042e492b907ce0c941f195192a7e1e1c462890f1e32322412787949443264c2b08f0093d7142427a8b430b8113d651089eb09ea2d0e2e483250e7e1e1c580c8c5121e516a510c3e707be11ac60289eb0e7e0f7c1f389fb255a05f4235832507c61e3447e884516c65adc1f583a1072a2f1a4f5c3e707be4ae42358ccf07be0f9c4fd92ad02fa4ae419283e305ae41c43c38b610e8a23f442288e32d6e2f141f5839493934bf417c492ba81e15c44fd89e091cb2d0c5d58b4b0d4b48ec47145f3839246ba15dd2b907c657dc77b82bb2c5113d628483df07ce27ec95685710d0a503a235c5f50ece24141f8434793f642d40c943258d4a1dbc28484f5125604b42b683df07ce239451089c9233a4d1c1a38325263223cc36c8bb2864b0f7c1f386a5144224ac3b7850909ea04b42b689c9233a0c9439c9347083a17cc241846b13d6472c38984eb0dca02524f5cb0113d50c969a38509064927263b7850913f6107c342973c92570f8c27a933b2c59154e4e28919075a27a227ac3df07ce154c65b84f5144217cc1ef83e70d4a24143b7850918de23ac46d89fb1392467227accb712562f7c51085f30bce23942848cb90b2a0f8c27a872f0d8e32ea65cca210bce1a943b788e50efe16a265bc92b0d4a1dbc1a3877f18ed24ae1ef83e70aa628842f986a5120a1dbc1a38509196e24ac47588db13f6467462989c987be0f9c43e847b2e0a272403a822d05f124ae65b88e51442179c3b985a917be0f7c1f385530be61a94482876f068e14241f188eb13f64674aed83df07ce0f8c43e847b2e0a2c0439789c900ea1b1c65c91cb0e260be49358041006e05c227ac3e707be21f423d9869001e111c456940905ea02cc49584f4996f28841ef83e70aa61a9448283470a120f8c6378cb70c725bbcc34847b2bb532de1ef86a507ce241451085530bce1dcc6378bdf0ae617cc2e483e3160257bcacc872f0d8e32e48e5945b0e264bd44894c6f84c20e44b8a924c97d336d4ab18dba97bf0f7c1f388e50a122f7c00b863510fa4cfcc344bdf87ce0f7c2a986a5120a1dbc2848bdf2e0a4dac4754bdf87be0f9c2a986a5120a1dbc284823928d6199439c88ea94431a943b7850907ce0f7c9a892ad265a28841c88689281d2f062738712976731bc5bcc6cd18e92c063668a3b8d8a32da510c6a507ce0f7c9a892ad120a1dbc202831713f60e5a482c5090bea535448285bf099a4ab49bc932c8d4b0f8c5a683e30d4a4ae477b49d581de257a4abc633307d1a963528595122f5b6c6324783a3961c4a37ec6fd13aa03ac48b46fd81de039c4ab46a587c60f7c16b8bb10d4a2c045a246a597621a941ef83e7068e0f8c51d86fd0f064cec5109629233a55ac19884a10e251e0e1ef83e70d4a28743c18b79170318cc37c4b798d4a0f8c99d8a6fb07e58a23c1c3e30ed600943c196288ad34a842f385689413179c6a646a58d4a29bc50483df07c614245ac8b3f168a1b1c510931916b91a9650485090d4a4c645bc8b810d8e0e8499d8cc697034ceca944b79977a1b1c5e046a594de2824a1283e707be0f8c1a388e50d4a2de45de86c71782) (q (ReplayFast.packedGroup 6 0x70c01887e5200a22a40c0c5ad097a177a063ced7027604b48ff81631ec239ac14a9186804f49dc0718593001a1874775813b057614cc1f182d7004e027499d81b1018e06ec0c091ff02c604ac41382950b5a461c0d08f1e83770c040e187e3106258a41398320830303447ad412b9cf603462d68826818f038c2c9933b013a0c040e2831d001a1874775817d02760aec29983e305ae031c095816303020344260912d0376102cb149019104e09cc190882d2282455c9eb8e7b1ce6175c22841bb81c6164c99d83e3274e0af417c96290313088c116801a81a3038c2c9800d0c3a058c095933b02fa15942ae80d10e7210841da4181a02e39e480c8827052a05fe2eb870681a30f8c1ef873d06be58a486c90850549031e071859326760034775813b057614cc1f1856f00623d6480c88272752175c80b4031a25a107484e86ef20a500b62d684bd2cf9009e770933b036258a441382730b5a3b7cc1181871d9244bc762400d821e038c2c9813b0c0614cc1f183df05ae17bc2f68617004e4cec01881bb001a00b476780a703be200440291291062070c756812d080658a476b827323e500b61f183df05ae0ba405f8ec922fe3b5c1de802d168a0eac838402da25e0622006c0e30b26043c30b8027006206ec2f685ef0b9204ec30182bb07ce0f8c1ef82d700f20bbc17b82f510c602cc068809505f602b4139800d1c9205d4096840301fa3c241d88feb1fb63edc7f680c7005a067420683b6801b0bec0dd813b0a66030c095800d01fb029c190980f03bd00c609d82bb0a660f9c1f182d71d7601e417782f705ea218c7d18f911f0e3e4c7cf81f5051200c420780d101fa392443b80c31e5648f40e140fd9dea031c87f87a3101103460bc817b02563922006cfdb1f6e3fd47f68f4503ea00340e140278c2e17b42f785c9021e038c2c98603004d01ae8518e46804f04ec15d853307ce0f8c1ef933b004e05d40bc80350172044c00b80d1012a026c07e81c30fc620c41ef82fb07c654fc61c82d72bee58a44138273065201ac7c9809d0641026e3b790fb1e01009e1f1933b2a7e018c15d83df187205f409d83e705ae04b409595f72c52209c27e806b004e068454f8ae72622391c2328495095e2512013c27307ce0f8c16b91871c9a21dc05c8ef5012a009c17d832922623e4a035c4fd033e06ec04d81db24b21ffc01393110f8e2b9c24a806a821f038c2c982bb07ce0f8c1ef82d70a024c043e6928501ee218c087812d0ac65fac86d88a110464ebc09ec2f923ba0ca4b14410f8b264a14431904f0f9a185c980811501ee4fb4280813b0a6605e486f90db04e6043c7928f631ef63acc0de809b0302157c82d866d027a3d9c2f9837b1ee205fc89c4181827614cc4378f790806406425d8f7106f244ac1f78bac821f164c94293010f9a4fb430b904f02f2437c13990db0172218c2f685c901ee140409d8533021e3aec7568edf03861f8c3f2883110d206044378edd0806406425d841108b23b5cb7c91f32a723b3c0c4d1c31d89060613985330abe416c336813d1d8a17cc923817f1dad043e2c9928521be09cc98090db209e1f3430b80f727da140409d86030a66043c2af905b0cda04f40c082e301f906060e187e3225243f440081db1f1660949238f9902ff0bec202413da1b21a2c130835e821f436c2c987cd0c2e4fb409d86030a6621bc07e81c30fca44a4434880103b63e8cb708fa081fb100c7a68f2b2032067c4e883ed1399038e1f383e305760754071930101fa10c4472879310ca042c066810f0c3617b406885010ce21c0435686850e01043e82a85d881fb4c04432810b01a24a14280862301fa1a1482d40fda602219408580cd21b603f4c3b40e391ca1e4c32981d505760f9c1f183df05ae043c28a85ed032e04f42b080e31dde3c5c0c08623153e3bd403c82ef05ee0bd443181bb1e363c1c77e8f091e2a12ec20882fd03ea00c4053817f260d06061ef83e7032e3bbc16b84310c2e07a483f92d1080a3c7404b80bb1c6e3d8400084b71e12007c0e2830104ea1f141e98f1a81c70f7c1f3819707c612d40c481831ef2038c0e7855881c70f7c1f183e7096a06240c18197021e188c54f807905de0bdc17a80b3012a0bec7b18f7b1eda3dac7b280a7005a07d415c81d101c6060215cc9d5127906260c4898901de250209ec3df11ca1e4c09e81438636101209ec3df05760f9c28a81970bda0f8c08788e50f26194c0ea853305ae04f431181cf03d2025c05a80af01763d842ac8eef1dd23c2471b80010572007c781837f04fe50cc3ed81428ab312d42ac80e713a915665aa893d218a2d4225ac92b0dfa24ea15cceef1dd23c2478e8e3700020714180801f04ea3c6c1e987c5236a12dc3e48f172252156420e82b887a7122c24b943b1e2909d624884b4827b0f7c15d83e7032e0f8c0879055153e01e417782f705ea218c059809506320f4c3d78f631e4a3dc47b58f651eda3d9c09e827525151ebe0ce80c71e563e647d18f871f263e7c7c5840f005a0dfc13a87ae87a73bd47778f0f1dfa3c1c7848f0304ea0f4a495c0e701d22d1a472c1d507ce0c94472865303aa0aec1f383e307be17bc0cb892b0c46250c4a9897101ce329c0c18eef021e1404294886520a2042c0668e3a92a7250c0ea892b07be0aec1f381970bde194c7b18183194d) (ReplayFast.packedGroup 6 0x2cfc79c802b882a21ba013cc55001a15cc01383e7064a0f7c1f183e7057600340138c590ae618740e78eeb0c3600ac2b784c30062545c04d809480632764911927717de2d345d8808118cd00ae4ec8197025a47fc901927717de2d345d883d7030603bc7764027801a0aec1f383e307be0b5c2e485ef004e31640158b5112be4fbc1d68c88805730e42b9855300622fbc27e8743030616cc44c889f216622143fd884d27de012c3a4858508c6018449e83ef068a03bc9738fcd06d2232c28e802b0756193a025c4f512de0564868403192e216149f78cce804f17bc63382bb18b202741f193b72a7e0aec1ef85ef187217241f380a70e5a13f464489dd0306118c1f5809f0b6a2c0402593b71912027401385c900620f1c426891528b500c623285ed0bde0ac43578c8500624b6c932409fa76e32242e4809e814f02749db85c907ce276463281830b66027e44e891328b502761ef8bee80970aec1ef85ef18721724006857307ce0f8c16b8a33267654fcb1488272bee00b413995f509fa060c2d98899113e42cc3fd884d11c623ac7e696b7178a0d1407792e7060a1d241b487d5119600a432740278bde00342b983e3004e28cc013800d0ae6188c0e782bb07ce0f8c16b804b27de41c44f48b61194a32245e280818306069497188e28097073c2e482bb07ce0f8c1ef82d70ee6209cafb802d2a8e13f40c184630b660fb444f8b3f0ff60692019c18308c500c6361873906325202013c00d0ae6188c0f385ed012a00342b986230bde17b40f38031025a05dc3b7809b0066477a006c0e30b26003430d8623252a17b40f38027009600c4096876f02ee0134040856d0137052c18b8816810304b4019c0330026017412e807986360e42019c12d07be012410f80332e7a099c1c8917f139101360f38094809704b40f3859310ca4a144378415012a0126b82809a80630f7c1f383e3006245fc20292fd062e59cc1ac8e4929a60be2018c12d07ce0f8cbe096e92dde5bfc72494d3103a0be2013c0e30b260aec1f383e307be0b5c99d8827004e00b40c195f4805b2eb455d8b44804f0f8c0718593267658a413983df001a188c15d83e7032e04ec16b8f7f004e0bdc17882eb045a08bc7598f6d1ed6027c43d882d1056455c3e393d7253a39147ba81692602622a013c0e30b260f7c91182bb07ce065c7b8800d1efe0f8c99d96290c46079c30d85ed05ae3d940138f6b05d25bfc7b682a51ece02ac180816903e6467c777402781c6164c1ef82bb07ce065c7b292231ee200347bf862302760b5c18281f5004e3acc17a8f6d0156467cc1b8eef02d23912013c0e30b260f7c91182bb07ce065c7b8830505623d941f1800d26763dfcb148273104e186c2e48623027614cc16b8063013e00a417c83310e1200c403095f7260205a40ae8e451e4a012c1bc81c9289900361ef82bb07ce038c0cb859307c60b5c087800d1bd637b401382e905ea0bc47b58eb31eca00a499d802d244658a441395f724ee3dc4139833109fa4064182870900624c4447e8367108a23aa018c6cd0d8a47da016c593025a00b49e4817902ea45fc01a932906b2044a016c12d24d615bc0d884c32551009e006810f07be0aec1f380e3032e164c3018f6d004e00b417d83011ee21644202402d825a3c941ba853307ce0f8c16b802d1c8a01240188081013a029c7598f6305ee05a47b2883d1ddd00c6018832080930a5c7c24031827620b441791291006031440f8eef02d23d8a016c12d0276012405198372f9e05dc7b2926b29a61434a8b402781c6164c1ef800d0c06488c93b83df05760f9c0cb8f6d1ee20c0409d83e32676009cb148827203209cc7b8813b07ce0b5c0168f6324d641fc0b48f831e463c9477785d700620de4759883d05ee3d92018c09d064220c4a18402d837e03f2013d33b07c60f7c15d83e7032e58a41398f6d05ae3914051802705f600b417b8eb323364f5a016c2fb1eda391405198371ec9009e1ef83e7032e3db472280a305ae009c20082f71ee23d941809836804f065c2008f6d1d6639147b88295013a007c18097fc801b038c2c9813b05760f9c1f1800d1dd6187401381bd24ee00b40968163267600c40268ff71fd63fd473281cd00f244b4b14882720323b3c17d827302fd00c60718593001a00b499d812d004e0aec1f1804d01a23fda016c1bd004e038c2c9800d1dd604ec30182bb0a660b5c2b784c30062031c17482f505e2071417d8329065604ac01690df095e1ea2095c1bb200900b60be8f23025607540fa818103863d6c7568e43013200b20c0c7dd0fca43ac4548909030240220e2c59323c215ba0dec0e30b2600347759202818f3fdc7fa80c71e89009e0718593001a3bac901802682573f9c7a080c7838e0742013c0e30b26003430e813b0c060aec29983e707c60b5c013807905de0bdc06381c5025606ec0ea81bd1fce07447a041d59f7e3cd40e8c5ad097a51d40e141bd827614cc0fa8909104244a40e18f5b0b5a4cec0d8882683773f947de8f5903ea393c0e1412b8a6604b48ff8163267604ac73c8fe51f7a0a5405183b882570c040e2812b014600b478f8fe71f7e07d48cf40c7a01240147ef81c70b5a12f42ef88a3114a44a4c1c81c31cd641fc7a6402781c6164c006861d1dd605f409d8603057614cc16b80272012071c0638f4d0ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf743ca47a3844a5a1431f84ba85f71e2c62c42b985f60ae21bfd51b0b3e385c7038dfb1c1a379c2a0837f17991e563c68bee8e5716943b393512eb2503a35ac5eb0c390fce1f983eb07821cac35a42dd8f16411a033c4330a5100a601482dd03ea019c3e589088f075c5c099445788ae388a190c3211e5a3cca393c71b0e4a1eda385c4fb0fcd1c263668dbc8e0f172c3ea42bb8b0a03a415d46fda6424cb2358ce2f0346387a357c5e7281d1a7e9a181b88d171b4c40846498c924f0a343c6d30c4e5aca316c6c50e1510be316842e8d0b15dc7c4467f8c4e1a3c32b46538e8255b2327c5032059192e39e83d93009190639c87350e76598434645f38d860c54c0245df887251fa2ecc19107d102d605a816f1c6614c22ebd5692ab116e6b6e8525104516d631b81ff0cc9112ea09844b2c350f261e495208b231b34a2745638d9a13d60c192de86f32e441bc8b9284d351ac223405d83fe00dc14f826900ba023ca2886810ac616441ee803700ba0d343b684bb09ea1cf481480b9012202b4b8a86eb0b6a507494345b5806e090a2d5cca3195e172c64b4591806e07fc14f805d04d2023ca2886810ac60d340c6876d09760c44121c6630485158e14f803703fe09a49a985628acb5a2407789068ac70a7cb954561acda12b22afc387025a12ec18845598b72132cba8419f9f2a3b440cf8f6e8aab1dbc2b694690e7606322a9c7410e8635b229cc74d116114b6814852e831b591c0c645158a7214dc7f844f58eda130a267c8a10a59130e1a68394897b13fc63e44bb8e7a12de288850f003512d65de8cbb074a296224cc9ab139a0e944f4449588465dfa22acea508aa3aa424b8f5688df15dc2c08a8c88c70e945e14459819a04ca228c28f295d108631986ef0ce910462929078881f18acb35440b8f421874449861a8803534c723866887eb1e2cc2b43ef8aee1ff2060c05703ce03021eac7870f1a31421e9c25905490f1e0a4813f1c690ee677381531c7d0edea3883da848f40fc1238392876b1334b6343b187aa27ea1bdc08f01264d7a1bccb9d0baa2e321afcd7d1b650cae31f864111410c9e30892f286430dec7d54081810241da134c05d011e09a2079c0f303710c161c485aa860314242b542fb8a66573c68e857d13050bde51f8a430b0228f2174c4e7057b1c4c25680b104e906ae3a2872703550aee215954104bd0ae6ae78d0284eb12b4a5384a883bf59a459786cb1b81076ea3582f10e25075636788fc83a31da42f587a0839b1724af28498839360f439b9316838f0d648f341c587ce27a20e1c2c10c82084209ec331045e4b8409e41bf801a4ae463241bd83ae160c86241bb8f161e345a441b18e82069636683f482ff1d04a46413d87ce08bcab587132f2200c2095c4292ad9038e27e81830f1a01849888607061102762aa88ee801b04ac3b983e307420034280962d027a2ec2006c12b075606c400682bb07ce069404e878d01c61dcc39f8c5518ba276462c8a4d2a3213f40bf81832622220444586cd108a1fec41d8c631f9a06a42d783310562018c88941b1857631641f1877302560e840d883ab034a02740718645068a1e3439f83e705ae31544ec8a4d09fa05fc0c180251102222c62f90bb108a1fec41d874b25aa0f0c7e681a90b5e1eb43588305005247da0d8c5012c5a2ec49ec80f702061dbc0c092f706ae1cf20d2c00d18b5060628093d90b1e21bc45084150a5105fe2c093e282b3140409ed3d9020621bc982858f099e14a420a832708bd04ae1f18b4c81c70f8c0718b4c821f02d492b40fd8dc22dba071c3e701c603bc4ec40e381c63152073c3672f59038e1f380e127b22764073895a81a318cc39e40c787422d32062c5cd0065029e1178331009719acbc892e10e2600c64318686805b1d9c2f783f08057050c1c840278e721cdc09780de801b00342b983e707c60f7c16b802710ca4c0494293ef009600c4015802c8063012c1ef83e307ce0aec0068573004e029c1f1802727de4fb4062803120310316025800d0ae6009c942930110ca0f9c1f1802a806300c41d0800d0ef20f8c1f382bb0ae6009c9f7930101c24a14280864b2bc2209c4e685c90306031c7e682b1018a1fec41d90d1035216bc0e780630426188c17c832923b9031e42680c5922a1e52053d3ef250a4c049f688650a0227a46528ccf030600ac3258bc52df227f2015d6ef282e042c0159704813f1a7c62e404b814e19040258027001a15cc398928508364c044328501013e006a053c04b004e00342b98731250a106c1f183e727de4c044328501014e190c23793af210a1f34062987710de426c3118863027903163e6928508365cf2053c7310a024bdc04fc0cd0ad60206b9e94688097009c006857326022194025403180620f8c1f38027001a15cc94283df05764fbc5aa8b45013e2d843bd873f27da10a461c8b5b01022d7cc2b8b8116b1027e4e2818316c24c04432809f02165bbc77b409fa7da2d8c43287cd0b92118c1f68b3f10de5e6ca0b4081801a15cc942930110ca0f9c1f1841b0102426c066862325ee506a040c731001a15cc94285010ad651a42f6905b0f0500c61f183df07ce0aec0068573004e4fbc5b08b4516aa4a1498088650062012ea5a80cd0cfe51a2018c76b138a060c9f68b632602219428096dd02161f342e4846307da) (q (ReplayFast.packedGroup 6 0x1a8c014800507b2124467889ef19da2b9447488b92716086c1f28b66892313f421590011eee12441ddc029182e34e469683bb0e96189c88044918052194c8458aeb13ea086c1f28b6e87eb0fd460943d9800a0dfc0148ceb1a4e3494690874b07de0ad467d92771a29071615881c507b233546038cdf19b2060c36692df07c62d921ecc1c50dd600a418986eb056206fc1f18490838b07141f389ec862734246738d0f1a165a8432941c58dd600a40e281bf07ce27c44f789f707de27d2160c2b107d60b04189875d2ffe0f8c37583d919aa301c66f8cd90ac62d921ecc6a306fe16b46848ce71a1e10ac1ec45ad86fe1a8c1e285ad09eb302427a8b668b5b10ac1ec8c1709ea2dca1ecc02911fa194c4228c13247e2dba1e2c37f182213d45b6431385820ac41e2831307b10f1635183eb078a00a40df83e30dd612446848ce71a1e342c215865289230dfc3518409092213d4604449186fe00a427e80ef1b6200146938d210e9612421e2c02919aa301c66f8cd903061b341e244c9a02a403c2d68f76892333ec693841d8aee1eda204cb7516ce2dbc2048b6d0f7a2da2160c31305820f66166820d23150b061f582b10d4600a416083e32152274c4f689f7138e48fc42281d486ff1b3c3698d24811b0dfc399808c86ff11ec31986c307a24c621bdc06d09590bee1e885c4859702c419d42c9815218e491741a1a64216fa064d30d30761cdc0d54029805202663c38c6680531f34014875d2a921b6c014875d05f61e5404c85c90bd61ebc16483e1169a0234064878f18b6314c4ec960d18aa03bc306408d87c218cc0d0808c8593032462a86eb0f2a1f241ef87af169a318c3928acb18ba317c4ec821b01de4e2c38c851a835711ec05498030b850266014879d2a3900a63c48c610db600a42b980990c66032417d87950e56546c28487670bea535c3759347249661c406582c880531b6c37582fb06fe06ac1bd80990c661e543cd83df24ea00a40d0c0a9087a0b2c1e684ba80530bec2fb86f3012a025c3ca83dd07c21e7c70380c909de384c8518e472c764ff46ef8ddb07b216f4a6e97551bda38046fa81a100510f663ca83e1249638441e884911bda06844f6437f8356026431982fb0f2a0dfc28494d72b624d1c2e383d924950dfe3ce837b0de64e643ca82fb2bb2026406495d10f4204e4399837f261a1bec138963b024506ae1bd80c905f6167c3b385f503550dee04c863301920bec2f5879d0f421ccc986828fa67e16fa04cc09901920bec14785732a3614242fa94d70b7e107426486eb08bd0a3e17d837b0bea1b6c06480990b3e1bac147437b8f5e1b6c04c80c905f61bac002828f1c36167c2d4876709ba503ca0884ef02ca38546f9860925610a3e0028e1883571e743d040d1896e5dec00d409981920bec3ca85eb2bb21bacae883e10f5e034409d86db000a1cac2b98593035604e472481131c8e534c0b5816d1bd250246ee80111bee1e741bd8dd1013209c4704828f290e37f2395c5eb0f961ccc98689288d8317ac39b86bb0b7d06ae17d80c90bd61bac3ca95d107c21ebcaec871b0f1e1b6c002879d1bc2386c93b94c718ca04e49cc93bf1bd2383c1b3854116d103462f5872b064903263ca82fb0d82140c068852f01920f840d5934903d64d2c0078133007238b44ad46c18f2a0f740d5962c81931f340d582fb0a0603443ca80c90c665dccad1873d0eba0cae1ee962c81931e5417d850301a214bc0d593390192105c97985eb0bea515c2d341ab85f6140c068852f08524ce42b987950f9a0cac3ff81ab0dd6032436087dd18bd0326222931903220322360c2fb0a06034429787cd0dd61b0419593dd2672166c21986db0fc51ffe19582fb01a24ce42cd85030a5e1e541ee843b093a00fc1ef87ff19c22dd46938af10436375c03283e113f11ffe17d850301a214bc3ca83dd065610a499c8573169a31741d583a10fba29345d8984718bd1f8e66c84ef000a349426c8e148fbb1e3c39195f30d222252360c0d105f6140c9ee8c5a8c9747f439e432b8f2a0bec06883dd0a061f34319852f087e5dccad1873d0ed24ce42cd962925c260fc95297f10f3657620d5c2fb01a24ce42cd8c6481a30cac3ae93fb05f60cac32580e10f2a1e3c06885270f921b041ee804100761f34091940907be2b2c4ad8b4d13b2316c62e8c5300ca075c10d81aa8d830bec195864b0f9203442c687950eba140c3ee873d0fc606442e287cd0d821e741ed47e383d61e543c4813323fa25fc67f88151bc604745eb83fd2f811f761ae834f02151f261f0879481a31e541f082fb0a0614a402187950f920cac325875d0fba03442e28191103647f4bdc40d18a0614a420b847b2b46034477c47dd83d61e244bf8cff1a3220542be8df08c971d742cb87ca86570cac3d7962c85930b2432547c98bea576497987670a0614a4a6b8043082e1f22195c2fb06561f6e28185eb0b323bacad7852925e6186c3e984a10db613ca195c2fb0f9a0cac28187950fb617141e886c28fb71e5417d83df0f9a0cac07f81030a0611ec23f807f1142568c77d873d0db61da427787db020a4a94b1447db8ed2041491a80051bba382c70a849712891f363c48c608f9717ac20547c9a86e4d1a3e3c58f26711f160f38a148f3b1e541fe879d17621f143bf8c648f8b0e841ee8b4c8f5f) (ReplayFast.packedGroup 6 0xa240be82d9043a286c2e144678e960ad2225c42b0d161c7438f8a0b2945103e3d3952e87eb084c1f9c0e126350fbe1f18aca87b3139c36d87b125d90166a2b8058878b1b5427e95c6835318ac9f3405980b23152090c8ef03dd0166090805903521a8ca8c802918ba319456586d5077f239c47881ee86271b8462f405983522fbc02c83e307ce31640df8b4d18b6276462b80ef0306216c23290bc83df1b84af98c5e83532fbc09080590d4607bc36d81a918ba0fa41898c58877b09d41de80768627139c18985730c464a540f195ca86271aa401484fd09ce4f0c21490d325d906a636d83e503521aa4057857306263162057c4e71a9a188c23880af23f609d41dec01321010c4e1f28029077a060c18943bd805227e44db95b911de57cc37089f48353139c6848d2715d227cc0c183bd0ae615dc0d443bd80520c4c36586db1a450c4e27e88fd278642ec21485b708ca609a0f7c0590242139c5f783e318ba0f9c18986db18c21b1c0f78c588627139c2b98623252a4fc4ae541ef89fa07bc4ec818301de4f8c440888b21761fec2d990d10b924baa0f7c02916ea36f447795f301f90486a2b812083ab0f944ec41c598221a6c60b414181ce4c42090cc5518b231740e58c6517de1a8c0e28c5d09fa00a46318c610d9a18a447488c511ce230c46488ef0242317c0a08bb103aa2d341a2948f11962b2c3a681bf18ad07563668029069a07542b985852eee54644ad81ef0bde3baa16ec3eb2dd1071662c8c5d038a1b3463141c598ba072c0e242c197b21a6c5ed41cb98c61a6c63241c58d4631740e281ca83ab13f498897ad01c2084c1b941c597de07146328029118a23bc3b495f30ae65ddc1609518839b29341d7895a838b07140e5c6eb18bd071627e80290c4e07141a58759208507160148bdb0e960ad487c8bd10aee00b45e641a9a52a33ea02ccc5318aa016462e8c5908561b4c0ea405980b2314a0a0c34b0e9e232a02cc0590d4605046848ce71a225a8436d8d0d291a1a443708d0a828306a402c8c5d038a315437086a3039a072c0a08d3483971b4c01481cb1019073621586d3039a00a49e78d2a838b1b6c02c41a980b2304460686db182a05062348b1480b3515c02c8c5282431a6cb3286290e963aac33d81212afe0d2c1a282770b0a487a02ccc5500b235cc35180290282071416e81a91a1e34cc69c81cb8c5211a427e842b27865234acd952b0eea48aa0d4c6a300b205040e282dd085635cc0e586a300b205040e282dd08563184632846903510b766b980291a12348c27e959b11d223f48248183119221142e489f307e60acc1f38ae8838b30546088c0d182e3064234842b03531a6c22541419ae600140a081a9085607146878d33039b11a422541cb9a222e8c68641c588560f646958ba31a5d06a60028d091a46349c6928d2109fa11a47a4862b081e155cab285732a6616142e4818309aa34544bd898f13e5050660a8c11181a11a4215844a80b3515c37581a902fa00140a08cd519c2334466c8cdb19be1b343a5802900b243e415a8312828331540d4837f000a43cc0be84410f260ef42158f55038a10ac6878d2d028251920e2d0f3085605f40e280dd0331050645d8889116642ec27e92d5293e16cc28e84670a6e072c0a087e51152178c9d0860309de40420e2c02907b2342c69784fd278601642b985770b924fac67e41a98dd6314c62a81a918ba071462e81a907de343a0e2c42b00520fbc3298d0a83531bac0e280050352338466f8cd119b2336c3a586cd0e6600a415a90f919ae15cc2bb840b0bde334a0d4c005038a1a8c1bf81cd05ba339c6788ceb19e633b43a584f9005223a44818eab11721fe41a5834527162f2c5b3821326360f9407083e313de2b940c1806503510b760e2800506fe073427c84410d460ef42158f7700520b749e78d2c85bb00a432993c31a1634bc2bb85850b02060c67e897d1a2e5aa44fa41cd888230446048c0d08560f1426486f12ea107160e290c107ea314a0e2c1c508ca1a8c0e68cd519c2337c6688cd90d361b3416e874b0dd6336a16ec4fd00520ad416e90f90627335c2e485730de21ea20e6c6eb038a00a41898c550d7e00141bf84410d4600a427e81cd182e34e46968d25091e1d2c3138f771fc60efc88041cd89fa0dfc23286a300520ef421591a707b2345c4818b9505ba21d42b981cc838b071462986eb07eb00a41898c5d18aa0fbe1bf842b03ab618c5ca41c5838a07521e2c42b1832304c3a5868b0f7a303c2f78c0a877b00141bf802919d6349c6928d210e960fbc3fe82b519f615cc68a83bb8ece0b062f7840a83ab1bac629802906260dfc00284410d46317462a84fd08563f8c2648f770f3e40041dd83bd07e9071615882c10dd607143ae951d275e1bcc35e85c9059a1cf41f181bf07ce0d040ea8cd5180e337c66c8b650ac627b20eac02906260dfc35183c503aa13d401484fd085612443ea8c1689230f6401487d518250f66014865283ab00a44f889ef13ee27d40ea84fb26ad0f161e289f2838b0b043758029038a00141ec8ce119be33445718cd919b61d2c36887ef056a15dc66b927719a50f6616081c50dd600a4189837f0dd6001422086a309220f640cd85ad18122b940c180651eee3df475a848d29c23e022d6c4fd085640047bb818307ea0eea248c37f0882))) (q (ReplayFast.packedGroup 6 0x1d041df80c90052150c5a683a1118a2ec4477876906aa0ff42358395262604a42dd88fb07fa0d543b487cb0f420edca8193d303ce53d22a1c3dd077f0324837864718c63174366874117de0efc4ec80c900b200a463281cb0ca6316c0d8890311fa22fc477889d108a1af45a683a117620eac526867d18b2150c47d85ba8cfb060c8c196b718ae0fac43796e9089a092612482610cfa317a35ec74100521b34481889d020a4ce462c9183101e315a329cc5d0396191c63186cd0e822fbc1df89d90192016401493ed0b06315c62c84ff03061f5447e85c9108a194c5a681612d6e1da4ad44647819241bc4ad8c6318ba1b343a083bf13b2032402c8c650396191c0f58c5b03ae161c7d3468b8a025a5a323d3ed0c8e315a324c6492635194e082852b0a621cec21495d506e519261188225205214aa2c6cd272b4a34522c1c50326725f5c2f5959c861360a440d40c9877e01642b9830918ba318c4ec85830b1a166c2cb8c5712b6316c0eb86cd0e8200a49f993750b92172c629951d18b203249798a1b18c1160e63186cd0ae600a463281cb08d6163c2c1446b87ba5322184d4570ae6016401483090b1e31746318c6518ae072c235460d820a4c6a235c6cd2d550c2632483bf0ae600a42d3860d2c5a31746318bef18ca256c62d87410d9a0e9c0eb8bb12f5a084c98d846b01c20c2462c465187d60142324c05927da166462e874118c6319462b895b03961b34323d5550c0623ba310d76118c918361df89d88c13095400d45ad8bea16b2301c0291189125e29e8a3a891b023c0f64457812207a21bfc37f1765115622a814908ae389c24684971c490efe1f083be8b8f25ec2bf8cfa877f515c1df810783963172045c10701150efe1f28c5d00b258b486483bf11f60f9c63280290b762b2cadc88ee8b771df43a68c568b075aac62b44f59df24bca204c2ab24c60a9a1e2c2ab054e00e493141c5838a30621dfc059007e0f94b16427b8e6e09ea073c2a731460aaa01fd78b0fbe03fc2cc81e30a62188c30e803f094e16ec34f405998aa515c1e28c5d01ce0164351802918ca54642048b4d077e2764077962d07422ec41aa83fd26261b6c62b8c6109f61b1c98843d981224bb21e2d45701ce0164351802918ba31941f089d909ea0f745a685832eee0e845d895d10bd631641ec83c51595160e1ee84e70dce17bc37495d30db64b4430884ac89eb314c27a842b0c06256c2c185c718ad180e629842b09ea1614074851f110e22e43708c5f0d2251922e3c7bd062513d636d84f48b0717bc2c992ed09da079c31040e798aa0164351802901ce317463186cd0b8e316c1df89d90b060f745a680ef120622249ac93b718ad160e4ec895b03ae03a42c186cd00520764481945909f213f43fc85c91a9631622e3cc6301ce01641f0952312b6317436686a300524c3c4ec80e927c24fbc62b4141885625ca073c0590d4600a40738c5d18c631940e5951918b61b3415a871f07ba0502073c0e70ece016401485ef2ba231746318c6503962ec4366840b0e9e4b720a0cb4d0d9a05022abc6d316f1039e35180e718b914f636386cd1a65039e0738c5689931b543668aee81cf039c63244918bd64c32073c57701ce318a204c3dd00b10efe1f08058868f084cb32421d832614441a340fd8bd65f5cb6085c280b3515c62a8059043a13242488059043a102426486db0a7a2fbc351951b18ba319407e80290d520efa07ec02907c6318431486c711ce23f447895f301f914f62f586e11a9a574c2d693f10b49132602c8bef043a1a8c1f383e50ac61b6c62e853d0992319229ec5090ece17d495786e1268e171a264d51b0d5200a447388fd11e257cc630862901fb315c01484fb0e9a1eb41a280fc8813102462a448f8ed21f2a204c0590d46123c2048c5d099211ac27a802911ce22142ab853d18a517de3698c528bc71b54c47455799c2340c2598d1c892317d437085ac8813123c10e8bef00b21a8c2f586db0dc216b420483e32bfe155c2484409843a1b6c62e840909eb1b4c3638cdc8813123c02c85eb043a1b842d68c5d0db62fbc35180290812239c47e8345110a211446384f50c52178c3a396012085178e2f587a107d6586ca1083c28b5b1d9c47c8a1c892357fc0148d231a422ba431582b325c9123e02c84c90b5a31741f383e5091e14243b385e2891f1a8ca8d848f0921178e2fa92af2b76171eaef83f08b5b087402c85638bd64bc22abc02911ce22146298c650a7b046c62b44f599ba34d408d8cfe89931b6c10e449195961b5401488e727865c4c45b84fb2816086c5b4448f8856314a1b1c2b306c50bf694d85c2843b515c10e8c6485b31d3427d834b05b21924323865110a90b663a684fb21f21df447788830a7a19347c4421d98c6087462e869b0d9a016435180292a320b642fa82fd07835aac67242fd8bea039e34d86cd00525eb487c82130e3e1d3c3a69311179a0384073931b16d10b6610e80590d462fbc62e82d90ae6546c8d587670a860fc216ccc5505b21c7c3a387210e9a1e841f583f10d9a00a447e97ad2622211410980e101ce0f0c98d817d29aa2da216cc69b0d9a0a2601490f8843b315402c821d0ae61f2c3b39776843b01645f78c5d0d4600a42f5869b0d9a23f447497ad21f221143da871f0e8e1c8498887a107d655d41e183c105fa) (q (ReplayFast.packedGroup 6 0x12a41fb84ac8cfb33ec2bb8cea86ff29a42bb8a66813f0dfc04f465d97824a4cae946538f722f02301c8650c0516de34486810d5a0e1ca0a9160892f60c4295409f813e29321bfc5b706fe1514a6485450dc2125a323c4e71a9a19c498a4603888a4a122aec7370aba5e622e6c8230a5d16ee02296368a8b098409696e9279a1b84372840486ff16dc370837f2992125e130876d0c050dfe2e685b70dc2191c1bf8b69092e15cc2bb85bb16cd125e2db86e106fe15142e68b6916ee098424b8b548b9b16dc370864718ae17342bf85732eee16ec4ad45cd86c253242db8c570dc2319c1b08261092e31642a2c6e50dc6173413086d9109e194c2a2924c8ca716fc30884048b7709843b684930b75191e130876d0c8e180ca6446478b6e1b642e683eb18ce317462d8c5718c2174436388fe811703fc045446d8a0611b2301c34d07ba0e4cb8a917f2d6117363b6987309a21b9404a8545973e015c9fa437f84c21db4249834d05b20dfa24bc4ff0eda125c2ea87390a8916ee13d93dd0a52040ca5a8d5d082a5e622dbd38518b915163a49799089a15148b6945a8b23079c908454381f6006a0ecc4fb03b1125e2ea84ff07260e5c1f58117210d124e1ac8b2088db1274913446181de4d64440903128b5107e25b833c87db1e2461f43bf819a2a7a1bfd4b52f32107c6ae432390a65d3216cc23104a507165d883a5149906de285969682c3033c0864107818a0f740b040f987da03e42e6818308c10316632803385821cfc0f78029043a058462e8c6700662ec45f789d918b6031462c8107036e0f8c47e819b8daa2b2a083c9d917de316c0628c590e7e00a462a951905b2315c0cd873f11fa0dfc47f403383de319c3108c5d02c20b0410e810717620e945f789d9149a11ac1df85732eee00cc1918c5880671cfc0148033038a17243698d4d18a50efe1df88e3108e5aba235c59906f90f0e28083c287af162c94243c3a602162c3e143018bce0c021dfc17d0e7e00a44ec8c550306316416c977518ad0d1641985cd0baa33e20d2c5732f4d041e0f78029034a041c69e8d271a722f6c60c87410d9a0b044fc81c51a2223f40dbc3ed2062211446985c9036e5fca160c3e502c106de0be94b8820f058408381b6838b060c35241b7838a06940db82b10ae614ac29887330e76141c1d28373149a08949b741b783de08740e2874f07ca2fbc0d2877d11de211cbf9817d18ba319c0db85c929720b044fb81831a1d0b0639f86cd0c0507161f28bef034a07bc5e98bd90d9a0b0410e846b0ae60714158c1050c4107165ee89cf0e7e4ce45e780330b9a0d149808bd0834b058435181ef034a34f46938d3917b6234460c41a588da0f940d28005038a0efcc2a874905621a6c1e1957d0ae615dc680876b2eea179c956830087870694c2a846d038a0efc3a482b10d360f0c351802905b234041eb83e306550f5e1f6802911fa438c1bfc84510950ac61df837f078506961f2846d0d4607bc0d28c6705620f5c6758bcb11a233c21ebc46d07ca069415881ef18ce1d242b986a30aee0f5c24988d12afa0c8c68044938ae65ca41918bcc87af11b45e9837f86fe0fb4b5142b18ae63024afc85770646302a0d2c6a30926150ca0688ef06fe0ac40d28cf08563503447788470e9200a4207859111c660bc0be82b107ae337c6de84b90a790dfe423802919d634945e988e3305e36f40be82b106fe12e424b459180521c245ec454383de00a46948bdd0b2234ea249c1ef1822305c1eb8c1a88db0f940f7821d0d4600a462e8bb118c62fbc62c89d90d9a1f3a235cbdd17b20f5e366885087870b045e943bf83de34a42498d3a868b2f745e795ab17990cae26497f91a490c4e37686ef012908765d883d717dd018e159806283ab07545d841efa8ae01620ead88d16990326159954c815f060c27f83be80c711a427f8183217e16da02ccc65015e317402c86d5280d0166057806312b601640648c5d0e7e00a41ee88c511de05841fe83552626075202cc0c900b2072e2cc81478dd2051a057c063019201640578c5d12b6072c36386db18c1072e5a681cb02c207bc1f48bef03de0874373850315960eac526834501fe43242978c5711f646643a6802910c21fbc31295f118bd0876565821b0756293462d83450e7e00a462c88fd0f2223a485d8845111a22f441d88b90cfa16bc4ec80e12192197462b88fb0e9a172c3f790430a8a317c312844d2be107be39f8029118a23bc0df81d591f607ba0e5cb4d17de0d1439f802927da00fc2cc8c5713b2160c3a68c59030613fc3708c5f0c4e11b4465884d02c222641e1876927aa16ca0cdc6d507dd02be02c80c9015e00a462e819b07c6203c5658c5711f61d343f78312834f01740b8419b80c6256a057c063019201641f181d5033631745f7895b159604142cc93ff27ba14c41be8c5909f210a452681830db6085c63080af206e314a090d36f06e5018e632813b2c5a018c064802918ba0f8c5658c5b2b72161c0904063827658b409d83e30656319462e81cb033601649f680c915960e9c5d8876918ae2fbc36d857f0e9a018c28197d70dc20872031cc6105661b9c0cd813b18b2060c27f83bf10be314c44784e7283a018c23585c90a8e05140d3446ba3f2574a1dfc89b1ea5072e09d81d52c590326064906f18ba072c6328c630d9a) (ReplayFast.packedGroup 6 0x1dcc04f807b006e20f44049225108e4b84425882f0791212e970876f04061512423c84516e21f3c2f686fc908b1dbc27384e526420b94309932d08be416c984483da8d61b94419850b2b8243841a6979c906751ac418871322461b64a3b80450c621b8c40d976f1e4e0ba2418c6e50dc64b62417c6332ddd0efebef83be905b1b74a1d482b9106231428f8b06904304bc078481d8c6e09ac02848098e12198a3d8c72d2bb65c84397472d89fa13ec5c585658e5a13f427d8565140115b6384812925ed135e610857b1849035e06b8c8f0aee31fa050c129072e0174b6e8176806f027c01b880901421186952834d0466417c33283730c6a150caa740a181425322172d321010215b433184151035074e62986d70d92049e565895718c102ae3b78bb88143027c40492a50ee601ec23086b72f8e228400d8129024e15cc633809f014200dc404877300f64a9423086b72f8e006c09497050f6221043c3809f0e0a1cfc62989d918b6315c40e85d10cc61994c1f842904262b2c36b849f05ca56f447f80ab09ae074cb034461813e20244118773014200dc9908821103e546c2308c66903f04b4a8b968f0102209cb9e4461813e202401b877300f61d2404f88230e7e207c4ec8c5518b62d34096846118ad209e20a866290470d34bd248218ee6027c01b880900f6319c3b9859f025a15cc3a4809f0e7e207e3c38c5313b231545a680ef103a198cc1f842915961b5cb89481d8c665f0463083eb30da5a8a40dc66324b61992408c5210e79203655e861090130284402d77d1499133e35b86630e6e18dc26747098e721c22401c787100329945388a730fba29aa3ffc66b0cca10fc97b4037813e1ffc3b980371002200c119962c9007027c3b987ef2c59200604f87ff006e200411994c89003027c01b87ff0cd619941e297c104ba07f401b94c88fff00dc05087fb8ff61eb23fed2f726de198a3fdc3af14991fe61d789aa8fdf0dbc066931a8f5b248c34c897c8e131cc42a245df80364bdc2b3c4350cc50f2682586350a990dbe3358435231d0a7e0ce829d0e25049e0bb817500ae07b201bc3c9024e41a4389809f006e10f421a836f254a006c09483c9024e0a7c1c88057045e028425084e307f65cdcb9f41278ee6027c03d8037087a0c4421a836f024e167c952801b025205e42b3855f0e25159e1b798510339129eab08caa8793027c01b843d086a0dbc952801b02521dcc09383110b3e01ec33287312f82124c2b382a125c20c4438987732a36167c25383c905f23afc5654567855e05e42afc33503d90dbe04f8037086a10f4b8280a1024e1dcc188859f00f60dbc330855f0252412c00d8401045216d42b387730b3e05ec24690b90baf4e3c526455fae0a0dbc2ae855f01ea412a2afc55d0622199cbc885d702f21eb42af45d7891a09ac1c883df08090dbe332918f0e6e1cc41b74567a1be157e83487128abb05dc08781748a8b0e5c1ca85b5145d00de3b98127013e0c442cf866b0cc61cc401b956b2c624bdc249812904ba01740bc8177036a067425840378142027c33187310e721cdc01b92f706df04a407840378142049c04f92750cd61dcc188859f00f600dc020817b2e1207b2188c6b70872177c33186371141049e04f83110b1e049a188c09f014204b418880810cc610d421e836f254a49f42aa436fae0a0dbc04f40818c6a0202188c09f01421dbc3b98311086a10f4b828545254a59cc00d825d2626143493e932f080a134cb9f86330bad151604f8311086a10f4b8280a106df5d0c2da9672862304b43b780a1013e1dcc33192750e6e1ce431a839524fa4cbc269973e833b13ac27180948143027c3b6947728d618c402280a10ace02843b9809f00f651dca35819d062201143e0932121460cf41d44311808a18c43b68567008a18c43b6963b0886167c20a945500ba0dbc2af8176833b02843b9809f28ee51ac02286310eda01ec21c84350b3e546ca93970504ca017425d801b0bf65b749b5831101ba15140f587091f4a3c7c7c1819d13b1151604f947728d6011421a876d0c620284a93826500365c143b984390b3e0174b6e84bb062205da050c773013e51dca3580450c6202842ae876d013e18c4a3b946b008a04b42a286b70a02163cbb796628a8b151404f80a128ee51ac022963b08864c8443695c104ce101499585b7801a08f22b3c6b72a4e09943ae455d8aba1adc2808f388abb1db422193210b5221b422d85b70acd0286a3b946b008a10d4b8286310eda4dacb7780a10aba0e5a3f2d2ed173e1f8e2768712807f0f8401f47dd8d9211a4b0447cf89ce588c17447cd81de1f9a3e4c6e90dce1f0e5cf809509d61c4a3ded0b12ddd11862e884608f73596413a409f813e31723d8d30510de4e1cb9e409f8d22027c62f42418032004c12043ed8f1a0fb21afc35f1b2d1ebea5c84cb0f391eb60ba8179006a415a3d4c1711c6614ba3d3d3332fea52e23cec50330851e56814873c8eeb02442fe47678a061cf23aed0291e711cae2148f888e4305941cb4719950615ec542428d851a144a384d07929a22632288c35507260fee1fd80948a1f143c28884830326170a376c0132725125e24b91ea8a8704242a1468982ca1a2235fc6ad0d7b14ac294843311411ab62829029114210ec298463b8c7a1cdc31d88a10a551a26977809487ef)))) (q (q (ReplayFast.packedGroup 6 0x1ba404a86db013e1da421e8435033a5c1438987f301621fac330976f0ac11fae3b4836f0fd6554a415c09f1036198c31b873906c25d0c412c84b0f59206e04f863110061404404c83f00a3198c21b80509007027c31896ef10060984436931f28ce09a401c82aa9007003437080988fff164cb1347df84664c6c82f84610a4e07223e0cb730d2a2dba3d8d0290a511c66283931e8b131f7c5cc45658c6209843d89454801b00342c48565013e1db413094550c621c643d8c8271ab91dee63a86d715b900360068c628ebb1dbc31992e124ea20bcc1f92a50e5b4c7cbaa936f08320d542f947198aca027c006865d0ccd1a2620a85548ccf1624631465d8c62098443696ef263e51aa328d02903a5191e0b5861a8b9b05ec86f86228acb003404c451182be205a24fc6350c6e150a237c7310e721cdc22c80f086ff1e2455243498ee6533c53a86991a590cf62378718861b124c8254237a1c2549c13280510cc5058ea3b809e813329343508c6280a318c421f875c806f565c5a8400d813e014409e809f006e0034028816301321adcbc890290ff6074e45093dc8133058cbc8809880a300343b9809f00f600dc028871303a60cd411b84d31b5908de389833503cb3ed404a4099a0521adc04c41d3806e027c0288fb50e26003435b81632e0a0cdc85c861f0c46162c2cc96a50a064dac3fd4163801e10fc01887fe80a300dc27684e500a21b7c04a4051813e00dc3b9807b001a13b4272805109ce118435b97c7254a40a404c801b02c64f741a4416389ca479427680cf02c62e6c1f4416387f60fa204cc6311e71014601b84e70ee6027c03d84d5001a1adc41897230f0e014421486630cd600c439b8637259e150c29740518e7e014404c849f1f610266532869919b501464d6869913e900c635b86630e6e1cc42e6400d8ee6027c03d800d014e00340288713066a09e404f80370ee601ec006803100a2058c04c8713276608dc11a846103a6198c21490a3061a0e443bd8fb50e0604cc990833d02ca56bc01481e4867b3ed438184d30c3d0c3604f80370ee601ec0068031046e118404c823500a21c4c9d981631f6a1c0c0e986630852134c266932106fd074e04f87730e624bdc249962c82c70264006809f006e0144389877300f600c49d98335046e1dbc0b186dd0a225d5a0b1c76f001a027c01b80511f6a1dcc03d8031046e1184990870309a2134c19e4051806e13b413c809f006e1dcc03d800d006208dc04c8235061a1594272973f0e06097402890a3072204cc156816702c62104633878703a61874487932483a71cfc0e988c480a30144331456589ca13b4422812d0693016cc288094861b13945cf4099813e00dc3b9807b001a00c411b866b25c2409401c80990e260aa427297a08133027c33280370ee601ec0068031046e19ac21492e108c24c841868b712846134c1a480992f860dfe1f5861b0b7e15cc6d3873f06fe5abc633437f910620ac4628aaf160e0d9c2b2851881331dec9708b71013219ac851813309a610a4990861f02ca56bc0f2cc5503a607921a4c037001a027c3b9807b00624b845b884d3046e199433592250e621184990833dab065322186c00d065a0cd4b7a8036846f2f043e78085866a09e2018c76d28ee18c413087c1086a20cca93400d810a003438982f10061076e3968518806300dc04f800d010a076c18697232c665e44b8093210cd619949708429244a2dc426983e300620d2432896af11065c72018c7310ee6560c1d4400d806e02143b9809f00f6076c18697912e024c84272833d0062084c11b823906fe10a4851974712025c8c3c396330ee60f7c006986906921ec21bfc66324ea1cc497b973f2dad00c6bc8866b25c200c21a4d63306fe15dcbbc433d806e13948e58084861b1b94371830d25b21c4a186c825013d076e5e084e703b60c342668b7105e24b82186c4e705ea12b20edc4e703b5021604f8085069200640099025047a0c341ee9756861b027c1a486350cc600640098085204a08f499f877300f601fc01b865d067a5c0400b93212e461cfc186871321be0f740c985c510061a6470f8aeb19b601944fa430d813e0d2431a8663085200640098085204a08f499f80370ee601ec32e833d2e024c84b9187870e7e0c341c8975b16e213541ee92ad0b8a200c34c8aeb19b6127c4fa430d8ee6027c03d865d006e0cf418643498ee6027c03d80370cba0cf4042881b0e721cc431b970106921c4c276920307250d263b9809f00f6197401b833d010a206c31986372e020144186c30d066e5d6c2768b70810b027c01b877300f6197419e864717821f3c17485a5061e4b8436e847b0fe641a41a4808506e2199a1a4c6010d1102161c8808502e10cf6a3b946b008a0d2400b8419067a43821a4d47728d60114318876d2a4e206cb82826517820ba425d86d90dc6448c1a4465d8ee6027c03d8037101204b4097865d107a0064426483d813e00dc3b9807b101204b4097883d0cba211c389881b0c665d7232ec647231a1972425c3af075a28c2423c09f006e1dcc03d880909ce212cb1d8847109b004c31a90250a9a08f2423c773013e01ec01b8809107a139c40d884b0e7258ecb8084ed025a04bc423484b89da027c41e812f025a198c39c86372e02211e9019148907b1dbc318883310da142c1c3873c9013) (q (ReplayFast.packedGroup 6 0x1e1c1bf475da5d249da17cd76d05f10d7e5d3835e8e5b18442e1426f84de0ab237eca9b1d5e3adc7af46fb8b6e28da064c62b08d2032234fc78d0f12291a230c74b08c1046e08d8c928ccf320c2c289688c430fc45df45f9855e0ab418c86fa8beb437c335456f8a124d442df92ad2b7615ba1d3c3a7139916de1d28a448adb087c12243638d9629fa083c34b06c503261a580c8813302642b6800d0ee6041c11986650e725e943104107820e20122b6c099001a0142267c78d0f12311a230c74d0e9e2f92000c06500010fc61d38968820f041c04c43b1845640a2083c00d0ee6041cbdb81c4875b141c82543858d522ba43658d2286230c445e142378bd608da188c3a712d908e63bb8c4e846f0ec43d042038b1e14040338976823340a408c40e98c4646f430e400181d200020ccc5eb07e1058e0b18d330d962bba0b1c6c50da22bb2050c7250a31018e1a58062813f0e9c4b340518ee6014204cc00d2f3d01461ee803280631dcc083401d87ba100a006c09f014202643ef94c9013e00c4050801d001a1dcc0b186b7046a089c8148769263e5c1445081d300a1058e018809f01420074a358773001a199c3b497c7075a143435b92a52e0a1ff481488a100a304a439e839501be19841fe93331732065a018c0a1013e058c0188051069a08ac11d902926d60d22028c0310142027c1a4863103325e440284199813e028401883490c62058c00e800d0ed208da018c163014200343b4809f0dc21adc018830d01d708acb804031801a02840e5809f0d6e1ba437081630ed200c4bc8823907ce40a445097050ffa1cf40948661103a037c99983fd032d00c604f800d0ed202840b192cf04060e1437383110d6e1ba400e846107fa06640758031099e10fc33085b907d206e434f91790e2500c604f8203259e0284006876900621516330881088c31da42fc87a0870b1d9c330803082c7028404f866b087e51ac2b6866481430074006809f0ee6026405086330dd61b6c9709275307e4a9411983850c661da40b183592dba04a4249839500ba05dc0b886f10b22167a0b1c6330e59028604c801d001a1da404f877302c602841a6823310460dcc1f2844f20be010c08680cd072a0ffc1d685450b6e1da41a6823306e6208c1f2905f00860434066839507fe0f8c23085a52d3a102c31191fb08e1151604c809f014208cc1a683e5104600340f5801d0ee652942d1876906e6417c021810d019a0eb41cb80cf07c6113c1ee82d30cca1cdc0b184610bea1514900805b21960244a0e45f58ee617149a0854505423afc56c869515dd151609885448b6f17ac25b92d70b7d158639b85eb12191516a66898081430284a6443d981220cea1c2c3850f81028604c800d014214340b18666870f0c3c15640a1813e003404c81630ee600742cf86670ed20eb411a80a125ee04a424997c127660174389889302f102861d682350dce4a943b486630142177c1c3936e81430d640504387870e1b9c9768b9f2f290e1e9d9805d070e1c4c8d4817882c7003404c809f0ed2098400e82e502c50ece92586f109010b86b6e810c81330b8404c439b81b20e52172c63128aa1054a9342e1801a1b8440240eb87b242e48d48712803b0b9404f839b001a007417086e70dd25f1c5cf86b7012a5c143899417017203ac33082ae8737027c00e82e127621fea170c5010c62202200ec01d013e0e6c401854505c208cc3e042e18a8a200c04f839b0eba007400687730f82208c23086650fde19ac21e843507661cdc02485a90bde0b822a2c803013e0e6c3ae801d001a1dcc39f86e70dd22e7c3e4850d012a1c4c26a80eb08c24c84214922516ba2dacaef87890b9217d48d6822f155e239c8dc888517050a4e3b48293302914ceaab8acd0d922b6a22fc78d0f122ffa1cdc45f025a0e6c3fd445f8ac200341cd8349013e1da43b9845f0a8a027c330854d06ae16da22fc6e70cc61cdc39c86350c6e020422f85328ac300341cd809f003a1dcc33586650c6e5c042b0812d025e510c97b82cf00864c6c51845618cca18dc39c87370cd64894a348533a65a17bcba185a887370074006809f0c621b84b779615079251aa170c2e126590a4e18c839a84131ce4078401d903608249d883850412027c149843f001a10dcb8294170cc200741d6c6e70dd20e268d68094870b0eb4a658c628413027c00e881b001a1da4149820924ee17bc91295530712089c98f936f0a160e14996438988ba554c1b786fd07120f12286c6e70fc9117609687be876710d41b783418a1a02aa104c20905cb206c33342098526007440d800d0ed2027c3b986e70dd21f249528b9f012a428c38980b9068216a417291ad26de08241564341801a1b9c3748095003a027c3e493210ee6206c14992252bbe2e7c3cf8713235217d405c84290eba1cfc096881f02e246b4989857301c2084c117834106aa30d41b488391076222428f8b070f210a4e04f801d10360034075c7690cc658c439c863525ee49f4097845d2aa5007600e881b27620d84412401d801a206c1a486e70dd2025400e85ef0ffe3baa00ec81b001a0d2441592252c661b9c3748095012e1b6c04f83610a661dcc53685612c765da42db8665204a1ce400e804300725d0c2d487ad01d63c6c71b8f171dfa0a4c1d945b7808a16da2b0c81b001a0d2441592250dce) (ReplayFast.packedGroup 6 0x24ccb8549418f161e34619493f82ae24fc34d8d892302368249fc1570d360d7a49ec2cd000524ee23f9868926711e4361492b8e821d0c6b54929aaba1702491c9230da21b3c3668af69247248c59686d71a9d248e36986d515f5172e2538da30b96363a48ac4a71b6d229e36886d51b850b566c082d5114e172c6ca41b1967a2cc40d88ac88f6f118449987b709f6281c58749138da21b544ce48e58da21b545088daf188235ac0de8d9c8d4b00a42158ce3180e1a945e446038b160f5c9058602882b162c1eb84150c0519065ec88e5179115c6884857088b7116c320490d8d9643e2484c5510e7900064fc8ce119e6260c0008af0920f22545514901898e1d72358c6b1127d06de59981b7003523eea1d867491f318c423748eb8c6e19a208fd00b023e5cea471c3450bf6238c71088e589b22f42468ca392dc905ce0b9897e88ab0bf422a88d1179227b466890b719a5238e5e48ce3180e5b34468cce319aa175466948cb9a6233f42ea8d0a917739fc1418fd8916725544bd8947130223444c248b180860b82454c043088d2296491965313050a5614a827d0506399214ace5d052a3f1a213d399084d228e23090f8913f005c009810c91373e2458b42218a3e34fa052c0a50441221ebaa84170456111a1a2c3452de5212668d888713ed05ce424898082af05cc0ab48998e72109a08ecd61023a2f8a44aca8108d22a4a424c97d126221244bd488f984e0acc58241579afe36e42ea8156910f305c69d8bd901f2343a0b9cd7902e6055a0d4d35909f61d0c3ad834b035121ce1f18dcc86031dbc2c9812d060121a697b8da490bf609c244908108ae574a429d47d08725dccad0803d0a5a619403b809101661224852484d9a9a44f4c134833a62a47e4419484b8c56558c29a867881fb20f42f582fd099a120c07e8017032520f61fe81d08f8b1bd437b969d0f8a0252419c4e708e235323e3c50310d2105c2e247bba6da52d479c45b78e961d34649456f8e9a15ec87c43bb836a01dc2748622875b51f498b80f702064bda092c12517610e3608283ac824b049463042c191de23c445a838c824b16dcbcf9761101e20f404c87890ade049442982c10b260eec39f8bef309e319a160c74f0f750496160883d00625d842db81252f3e203c3a78099077a0e944ca877d106623ba3ddc7732a3243e22b7c3dd2f3d0ef62c9931509ce28246a681e7077a11c21d8c59307750496bb085b70f8e20f4bcf83e50b2615bc3c487730e7e0e941d8888114aa126450f8a4f08d21f7409287bb14b50ec641e884b0e7e1f1c2db97612f3e0ec41f2878911ce22dc04c83a50b2615bc3b9885f0fbe2134629878930be32743ee8cb4909b32044268b1490bf12d4528985f149d15be2f383dd0add20f60df85b68f8f20f43b99519110e217cbb085b7107a212c2b987890e7e0e844748873169a04143e393270852223c4ec488787c65e7a42fc3e52ec216dc864883d0ee64ac42c095f6907b217c425883c90bf0f8c3c4874f01321dcc87c86c912891f2631887c88b6f221cbb085b7018e2204bbb87890e9e02643be88ef074a0f8c50f86cb10bd221e06388872ec2041423580b4911f2b2c62c8c5308d2582a2e6c6b70ca102d62cc8531111e02d42e6488b85d22f042668b9e908b1b1487c45b79116031c2db8c81192215dc3c4874f01321df447783e31089222e2db874f0132222c36387892c3d222e47797770ef912f664684bc8b6f031c443874f2ec202643b9873f0b320414295853109f210a41f183850b6e0d2c445846b096916de1ee846b0b6d223e2cc852b02ee141c09c488b8f1218a488048878e9e5d8404c979f074a221c810877d11de0f8c419c8811065221e3c4809907c60e143f74881af4a08cc43dc7390cc90eb621c8831103a0eb429746538ca641f243ac56720960dba160c773058121a6281969f2971218e318987c90c316a4b5c485f9b7a294242ecd4109b23592419c7890e7e20cc50f485b886e5c2a42ac6c91445119e5dd8bb508ce2efa429c6cb0d8a2b7241ec09910792136634846918f9212e36586c91599211e3648c74908b0e146de483d8f12513a41cc1ef19e90c2e185827090671b2c4624831a62e127ca3e482baa5a32a2412c4d126f10206318808090471d14b41444b8b02112a34cc6c50d3108de39a82368cff1b3433f441989ce12c2208c419082111460118450903f07bc69445678c6a159a2a9c73f0aa520762829692900f1e2497247158b02201a1c6c74107190e2e3b797cc85ff1b4c1c540a381460bfa127c715049d206e39b885c8827004420948118e8a54f2404c34d2e851a6634c976689371b5c24d480580765682401cc550b0a256a3ffccad190a4d6464a472b91061caa3d7c79d090604543d742378e7608dcbeb4449a416010c22447958eca1e523efd7b70fbd1fee39e920b0a4a553a3f9c4450a611fbe81090f880671dcc01940598ee601623f5d77721f11e56a5a87948fcb34142bb8cf48fbf00c40f783dd069a1db4130814382860e4a3eac73b2d260d442a182552e1500867c28f211f4e008473e44bd897a31ea2c1cc4d0b0630d2348cc490d22310215fc25b057d1f263b284ba8f83141482543b1820a4c0219fc23b07610bce179833e8f7f13fc2ea87d488c7118c52f42bf857e08423d6c7890e151dde077987a86ff))) (q (ReplayFast.packedGroup 6 0xdcc1a88944822b1a8c10e84032faa04540a68155029222ca0a6c44f029a185421885c10e6e24f20aad7d5113e1a8c10e8403116605540da861508ae12c42408454898b0f74062823302460fe60928c6481f3495407c844080a717cc49e84a108ea11ec0294003af760f8c1ee800307f21102001d7bb07c60f941ee8597020a081c3c08731098a10c4001906712391316311861d098a19d482784a11df1095e35d8257128914e62cb934489df21ec1b94387887e216a1c1d2e10705095e435800304ae08421c1c38705aa0f8c1ee844107060dcc1fcc98d11510e1e16a800507c60e0c1b98207070d0e0e1f183dd0e720d4449e808f13390d7e97b866885ab0f7486097b70189081e08285272122265a0d8c3730faa1e9a0d1c3770a5d05260a4861902a905e6b01861e82e7081c157415784664b82029c431129d0016002805321821be2029c053046626b204fcc4305662cba002c17300a60dac118823307c60f941ee8179000a027c92a80f9888e1cc4161409f842600a4351832b18ba23a445c809f2812020c456409f90924e2c4fa8c1317aa342c69880f91a2d00161ee83e300a608940b98179046208cc1b8821308060f94814852d0a56087400290db0b3606c40f585fb0efe1cc415b834513b212947888f9b03463b62002d0290a5615cc20180051c123c4c04f858f036217ec0ab900d11460b520d8c47b261a5dac3dc41578bf6403416a853902ad027e0f5809f02a23e720abc2d502ae24fc3be86cd0da223bc1af81b082e7014c119838302e61be21c1c3e300a608cc49183e5165213bc118822506e2084c1ee840302f20d3c296821d0eea217447e88c5206222ac0628c5d18aa1dfc3c287330ec215cc320898f125205f4352434f888a5fb4ba3863f131105e6119817387ba05e2029c05311c61be203ec4b1095e02e4896405382e60dcc1a8807d07c60f941a78053128a0f749708179a1820312029c7b30072014cbc4417391c61be40b9838311c601f41ee83e307ca0fe407a810123fa05e43d980572f120b0c00d92a5115105e603e88e307ba0f941f1838302e60fe408080f511f647f4152830f027224f4103906702f2006445497bb0b3d0fe60f597d50b4219bc44f844f0cee0fe4098803500b617f404788a90c6624f21fcc403128d05ce1c188e300fa0f7420183e307ca0414418810901f607acbea83f90ae208740aa81728ae31ecc865805b0bfa12b404896590866149408a922887f323ec204438391c60db403e83e307ca0f7449589a52f761d849db83f9113e113c1c186430e7a0b842848804870717f444f9273089e19dc1c185708bfb1ecc86584b08ae317f42b843838e6e0e0c49e803b011e5e2247dd02711f524ae4718105021203ec20490270df223ee8fe83190005238e1ee83a7a1822682103d41f067602fc258407d934a430437c83e3134a5eec49190c109de0f7420183e51352087410383730e761ce41a88353127a023c049848d00fa064c3ba8eb1125223ec29783a710bb1d0442e892a874f23f48189866840f0f741f283e3134a5eec4d4821d1246100c0708207088200a43518c5d18aa239c44288e3074e16544c0952518b526060148ffd0e1610ac66948e381ea590a1d3c1eb2faa043401a814c840f0f741f283e3134a5eec86089a9043a13bc2018105021203ec0f597d5074e22cc0aa898100b6023cb2c91fd00060454a5c893d040e238c42449a9a57226923d3cdbf29061e9a4d2c9a9134a1be24d6c3dd018926a61ee92e10189269e049809100060cec10382a4934b0f744d0d46b01890f1e1ee821c87730f1c1dc499d87b25bec15349458e020f644a283190549265e8658622932735d43858d90932359dc6dc48998e7622624c7c8e92e264f0c45c940a931b18fc161c2c31265262633a809312791c0604780910e01261e31f970c87b30c3c19d438787b20c641c343d98e020f64137498589e246a44b9c05702f5223e3a0888e92a3015c0f38178922b1e1c8eb45cb8b9624524a4c0070559234e2f18cd90dae2ba22cac0290ae6165428f87e709f6334c2158cfa911f1d0c6ff888f1ad121763a1885d1c05190627785fb12920d1480388d30c810c2e157830b055525363a088e7116e4d6c69849499092347c1a294ff19c51dd63c3878d1bb2275c60f806515910ade15b86c287e3015cb83409f813e269c4d089a9133d027e4a48311013e0fc48a28970874f07ac3ba41d7874e075c658494b9d620e9a3bac741105637ba2fec5fd0eea024c4a24949929a252c4a4914512a1056e300861c829b100c10e86a312e502be0928403015e3d3c0a4c14d1e9a0524735414d829a056c71f46ef8d861bbc1664959824a02ba4a7c6010c3d24e68d5893912b2253c4d28e051e79002e0928959129e0d2c092800b127225644cf89a50e823ae24c0cf4b028a3e5a4bfc75f280525f620181eb043a05544ad4973916605564b98155028a38fa4b9cf290292392a4a1c5a1257216a21a7c34f2e160b0c4a149558e8256d204fc99f013e25224a9c0171275251e0058946874f0e9c4f449478bf6263480449458676616248ed03f054902be4d2891d1322265c4ac899f130e02bc49c4935940a1f9a489c78b0f1a30da0dec6d10d9a24d45618b0516362c8c0de89bc91cb23944894937926e27045628b09164a06f458f49438e72) (q (ReplayFast.packedGroup 6 0xd141dcc051065600341a6873f04b623bca0c877d0e3a1c6c38f88e7116e22141a880e107720dca1a8c51b1905096e45a8883118a1c8c3c689410cb20fd412d434580a21da416c800d0e7e0b7c1a8878f120a0b24444888511ee50643be874d16261f446c542c992462cac0288345078a1b446b582c91b090f160288b0505922c421a2c6cd0daa2c2458b82c9b0f60b241f942df85be0d121a8c351074f0144006873f070623bca0c877d099e1c7438f874d11ce22dc44283a70773084c32c8cb4874f4c6c07089050a36357a1c1c00d0e7e22d446287230f1a1e241f686591852084c1f9872686a30144482824f801a1cfc1a894190efa1c7438d874d11ce360c6af88b70cb20fd41274351801a1cfc47788c50f1a1c6c1a8873f11de23143c6800d17f22fc45fd844b17e50dde16c834d03f6065c12c818d23fa1cdc07a91e686db4cacbda81fa868b07442f583ff25ae0bf2164c47b044a0adc16c834d0f4612dc09497c1261a5ffc16442df8ed20d342f586c105fa12eca6e82252f7906b611b86b50f960dcc39981ad2fad09c619582df04e10ae6092878f0f1a1c6c12f82b909ba0d141a8cbfb02a31df423d93bf0582084c21488ad2812020c008803b02a20ada1a2c4d70aee160461742d59246118439f82d50f1a231447780d70efa0b7ec30869b0d2a32d216acbfd18022fcc5fa8bf117f61fd45fc412b84be1dcc39f83110656231447786212afe02bc095858c857330f43484271a1f21d2c3a78bbe84bf1e2c3c68bf684b71e2c392851b1845095e64f8c8312d24ee44f141ab8bd61b0424881ab270107e677c984483af354c36b8b30837b00a40dad5b9126106c68fe8766835f34d467084691a21068e215932304bd05566de8c8882a7149c08a4149802a61a20a2c8a716761b3459741418a564c74399969880171e9c4cc400380162204005800326ba26b2083c4e7096238c413a40c383ce09e2001c10707ba100c1f181412f761dfc39a8747043a05141b98003189a5d4c4478385005f4f2c6334003800605043bf8735028a0dcc118822507ba0f8c86097bb020e002c9db821d0e8e1cc42018273026a1d4c36f80f9214209c40a480a905860d1400d8fff1e22400c7e78fe1201a030c017840d0ce607e20a4c6a30052234c47393cb110a347c67a881f19c612cc682414587ba0f941f1814121825eec083800b043a000c3bf87470f0a03841b8810102da46b418585f900ee104c35180290dfe12c446988e7279622142ca8cf48283002c44089ac826b4d1c93e8019130d041e0058d59001604141ee815280b741a41f8400b826a016c005800307c60f9408381552c8604fc0a28140820f000c02d813500160f7420183e502aa620409f81eb0bf20504891821d020e25f448d97591d61041e0f581072eb205220aac3dd00b6054e062823309dd054639c837282830dcc1a8830a826b000c82f805b07c60f941ee8273135a1dcc3c2877f0ec21ccc39a852f06e6590c10e8141026a139c258814da2462f0209ac21308062ca43ba81348283465c83487e2826b15cc38281410d46234c09a8f0d1cd23b4c0a98857131e25d209ac14d026905068008f131cda054c09ac975028225ea02dc05b00860dc4005800307ca04d408a85270f0a000c005837100b6010c4d68135a54a06ba08ac89f1151016e1b88003022a00d48d6805a822b0dc41f28115089e002c185411586e219ac1ee81150a72031208ac00306e246b41f2810901f619ac1ee805b018a436c09a897c815f15cc94282b88017430400183dd07c60f9436c800b015e04541d38145846608c42208447082e0ba2057c1251e9e100c4a181eb235624e40eb8f98801743041ee80030db204947a7840300160454057813f07c60f7486083e5028a08cc0624145a6021b64a3581b106e60ba439d8353026a61a41dc8958822b4304262400b80060454005813f80724144a86805a80170454057800321820ddc29585a700160894118836b036e04fc34082ac827f1b8c5cf400ba182045405783e507ba100c1f180030db204947a781eb28d60dcc1a987d503264ff44a5800a815f0f8c00183dd0db243041f2836d06e2010c07d85272f6e46b41e2805b04b6006cba3868b08661e74bea80ae822b068c860836d06e203ec084840904b6001434585a6820f041c0a881451dcd041e779813f1e5102de0f4862280a723940de8936800b04243d84003800a0b5405b81070df25eec1f183dd0006014c3c087330e6a14ac08a405380064fbcbdd83e307ba16742cb844100a604561b9823101f1014e1f183e507ba1cec39a873906a2014a001c3710005041e05b83dd043a0b541f180c504660e0c0928d3502c634bc5788bdb183218ac08340b787ba0b5400283e3098a5eec05b8371044a08c4296878527de167408a91970efe023c398893c822b045410e8403029b04dc1dc41158d4622ca05bc2d50df20f8c26297bb06560f7410e82d5000a02dc3c087330e6a1d1c29483730d460454848861d0b92438c63341158f021cc439a8945134e095c33a40b7800a13149f797bb07ba087416a840307c60f942ce8597022a1ecc09b80b706e61ce41a8893d08624a9c0a4ceb113b102de3d986a31596113c01a909100b622cc04780b7059a3af416f81451f1d045600284c50b2e16749f797bb05aa0f8c1f283dd022a) (ReplayFast.packedGroup 6 0x43e20a8c57300a209641a68377263504d60288135009a07bc6268151042657fc1b6800d100643e438e874b12aa32d20a8c1ef00a24c6c1a683e5009a00343b981350ede05cc12c825d0292227c321973502a215cc8d58325080a156c9944151abfe313412d4149880a4caa09ac04d03de0144006814910823134aff873f026a19f43f296bd19de23f44749031117a22e40a8884b0fba334a09ac84102690526028804d2bfe0f940f78c4d108200340a4867d0fca33bc39f88fd11d240c446388b902a25e8ca0085c908ca0bf20a8ccdb30be33b20a4c05103de01340068135989a57fc87c40f98bde164cb75405b8e7e240c87c88890e3e1d2c1a8404d87ba016c19d800500a201340ad8192809b016c026833b04620894002877301f240a416180fb0a56169c0428bc081f30524420805b009a0cec02883710ee6001400695cb04620d3407c85a5026a1df447783e503d63e9c4159821037904d627388ad1099016e1ee833b044a08c402d81510009016e028833b026a064c1ee805a832708c4112834d0ede06341cb863f025e5a1209ac3dd067604d40028231044a05461b8852d088a5fb41be413587ba0cec14e805104ba01341188225029200141a6877300b606341f287130dba1aec09a92d90e6e250caef916f0326468202dc33b009a084c0a48051001a1dcc42083e52b96234c0a8805a809b01340a48051067600141ee8231044a056c1b882c30252124c55c83911cce09e20adc25d053d0136028814902b60cec1188225000a01341ee81050a5a1114bf69747130d056e99581fb04ba07f2026c33b06e2013202dcc3910821dcc39f88d311fa23a487c9031117219f43f2885926b6232a026c149108201441f2833b000a0f7436f86dd009a0b1c61c839300ae016c0eb83b920fe056a1dcd2110721075e006857302ce075cbb28390872725240068392858f0f9411884052de20b1a1c9c7730e7e234c01488c521f2243c2b987e52a365b0ca2d437daeaa261a026c33b000a1b7c36e829d00ba1c4c1be817b009a26121bec7730b3e13b413c41d783ae43e20b9c3e502e5075e7d781d6858747f4161801a867700148d6827885bf191c30f4207803611fc16841498db60012013c16d055500163ef8051004e05242b982df000a140429583710a0214ac07d8109069a505c29491fd08360fcc3214005804e00141128231205205242b983710a55001616f8051004e4c6c08483f300a205242b9802707ca0b7c98d83dd021203ec1be81ef000a573c204820704ba0abc19d96a506490df6281934f30d20fccba3437781f6042400d920b00090b7e01381490ae60df2013c7df004d05ce1a6839326360f748bf83b881cf21f43219414804f009c0f786f880f30d3407a840f06e500d63b483ff22d5009e1ee83e501ce01440a480792d7e0d3401a82250462063431f8573032e47f41a7802681cf0f94028814900f25afc1a68035044a08c40c6863f0ae615a44bc403580a2052416f80792d7e15cc98d83e5113e039c61c8979069e043419285c9006a248c39f88c50cce243cab189710b0a322a01ac043006a05cc12e82aa869f034c05540e780a24c6c0a480792d7e15cc46f897880f301e41b8834e80f30d3c112821301ce014416c83e505be05242b9800d06ee01e48fe893d2d0a024c161867508ca248c61c873f11ce23f445b90bb0cfa5af425e935b0b62330c2ea8c92869f014416c82df263603d48fe834f127a096415582a700ae0f621a7c25d29d1039e02882df029215cc0738371044a0b641f28079058f089425b893b2d0901e6094840f02ee1cc402e80791279039e02882df07ca0b641a6931b01ea47f41a7873330d211f423f801b04b2084416380e6869f12ec12c96f704210b7e16f81490ae60f94b5f89790bde0c9216fc14900a21dcc16c82df080608941b887690ae60d341a7840f8252124c02e817688070b643b4834d263603d420181fb04b20d3a201c76907eb47f41a7873d003241e21dcc397297a0a921a7d1fd003650b436186f305990b7e16c83e505be2414a8d41498fbe0f7402883f50292084c006832b077105261fa822500a205241f281ef001a0d341a78c4d1656100c3a390f8869f052428183f5046208940f7805107ca0d344a98543069e11ec98c82b7255a1cc4307434f869e14b21fac05103de00341fa8c4d1656096a0b9c5fd02e50fc61f8801a84b7096c87c43f580a2052498d80fb021207bc006834d23fa505c1fa8923081d0fd698d810502120b0c1fa440f908210363be88ef0e7e2314428878d1809100e28187670806579cc2144038ece4ccc858936e87eb150c1f9c25908110fc6219942d01110fb62db90f882930f940a443b9af56250487c874b1969093e38e895482931f7c19583dd049e0524028800d077230e439f885111ce43e4442874b1b46268c6b893b914310ee61278051001a054412dc85104af1d2c661424f8fbe0f74195814900a2093c006873f04b623bca0c877d0e36239c4428256874f593431643838c4e19ea127c051120a0e9c02881490ee6093c1a2c5a5091d05261ee81488593134c33a41498fbe0ee41a28051001a0db4420877d11de220c0a48151801a1df4477873f10a223141c1878d188a30b40a8840f183d05265958923059211ec399873102920ada1a2c7df06890f1604184a8868b))))) (q (q (q (ReplayFast.packedGroup 6 0x228c47786d1112e37120bcc463021f1b443678acc8193032405a837306a2000c087859f11e615749568431084a4cfa087c0c9016a0dcc99c93330a8a10a43a3810f08ca4d341fc410f8ae6000c0878c6506921df44778871074a0b6a087c00314c2000c1a4877d11de21c420189aa81930dcc0a8934d11e65dcc1c240b583de0dcc1a880030476032405a84e705d205e40cf8a1508e6043a0cfc6db054105e62738017082e106405691fb02f102d600180b503561b6c0a8c12500c5043e0f381e48193000c1b994eb06a20ce4222819f0192159c9c787b3021e495c047809109d2054416c40c9833e000c05a80c9035717ac1818561051d03260928dcd0191067e00180b50c664d340d5934d067253ac0e2845124ea4e3c252810f19962b7c18f819709321bf4142819e88a302d49a68633267d06ae0d5933e888b000c0e28a7688832f146608c9918060d2c3ac86272bd653ca19ec33d152e2a442ba8a8888634ab4bfb85c4881f49ac3384409824a2982201ca4f14be295c24d8a1e87e71e2c3c68ac087e32b7c36883d99226329464489e91932300c65884bd0e861c1a1e9d02927b90ee6b489332876711ec9a64393960e1b5c365949f1a91008e0118afd0d9e2cea027c31f009d0e2654f8498870b1c5c1d94119845608ec08c437daee609021bbc00306db0494b724351800623421a7cefb0f290cee3e286eb01f90b66b4e84ac858f5294481893511222f8c4c58d611ace42ac6b1411d8e86379408e898a858711641cb42a18dce1222028c91311ce0144481429f8da22b7a14ed2f704b7021c334415384b6154c0a2815284b71e3460142338aa605144738885193232c49ac8c8880a3221444e8233053e096c028829c853f27fc501935914190a766bd93591b35096e6b08d632306359a119cc2b18624d6461d41ad820a1f541b9416b81ea04040d685eb02d64bdc30f866909420bf2112c0e10852089448988e7110a3224502851c844b1d0c67941539976332c0a9908926b63302002c7392e1610f43344003844a000c9a9800484631d049094225a8ae00160028c6482af1c8c0ab42218e661cc433498432c765d1a04fd5ff1aa237046218a131b3e027c0c184690d71027e04f8dc08017140c005933283eb332c65d8cc118ee326465887f5191107a636186f32729075e3d7942d0f3905ce098896e82af1e2c3c68725128230740d18c22827f04fc4cf40c992262b7c5e28cc118ee322460184bd194a331c3ac87430191018e56f89e9178a31dc64c8c03194a018c663415399761a3c660413f9ada361c50285790fcd041e3c68789189501a62d491ab29a101460718cb080471b5c3688d5a800b0f8c3ef800520be00144408022809b2104bbb8c4d0e7e1df447788f1110608844734023800a054c11980512636010c011883107ca0f7408680cd009a199409f97c130a21012026c0050466014498d81531062010c1f2810d019a008c1ee804d2f825c5494b8fba809b1dcc01180050466014498d81531062010c1a683e5021a034c1ee804d08523134070800d0e7a5cd43a395cb0efa23bc441822107d9008e002802320bd00eead0803b010601dc25480912b15008e002823300a24c6c3b9800d009a054c1ee834d0ed2091c01180f5086a010c97b97bd0035008e21a82332636010c1a680350ed220c41f288b1021a102401181070dce0e22011c2331062122c32282730b4a572c7e08fe903ea008c15092011ff201a4771402384663f04322827306c20abc73e929300463e9a0a9c00520be001411980512636054c08280432049054e002823300a24c6c1f29591000a08cc028931b008603ec09ad2f70cc9041e39b8769019a02ac2d488251202477caca40e79d763b3c7148ec51d5a51e476b40a584be43e2011c45100460292057c3872bc5021e905949080db4b840924051824a01360ab80058fbe0f740268051000a02bc083808701ce03ec084806d07ca1dbc1a68135003205ca09ac76f069a006c12c814281cf20740eb406d87ca1dbc1a686e90dce16b43de956f012a2e7c0ce84ad09521ecc036843300365a141e94087800a014402680af020e04d41f284e7069a0ef404381e902a6227c22780e710bd04d61f28107015e013402881351286021e3b7834d044a4c6c0eb81e9046250bc9058086844b227c227811501ce0d3cad0803b021907a63b7834d03ae50bc1fb41d7a6361ef4b4241bd866a09d209ac10700a207ec12e814900a20d3402680af020e07ec12c80e705b21dbc00286e72ade495412e819d0951041e00280af009a014408383e5026a15cc0eb81bd262a11acb8481e883af15ccae781050c9106f63738b9f178105ce08480fb07e1041e00280af00a21dcc09a85732a364c54b5f81e303ce0b6403b810682b75c2403b4151942a122209ac04d070a0144026800d03de313442090f8815f0134028834d0ee657fc09a81ef02a21dbc280880f02e6056c2b9852b0ae60ddc91a80ae8327189497c41738ede180a0adcc4d001a096a0a8c15b00a204d42b98173009a07bc2e38c4d2bfe00340a88225046240a40c9415182b6014409a857302e601340f785c7189a57fc00681510e66064e29484290e7e4f3c0bf8d2a82a3014409a931b01f6056c2b98173069a0544ba6417385b2041429585050fe5056e0f78841009a313402895ff001a) (q (ReplayFast.packedGroup 6 0x79437580b50006002c0bc823b00be46ac0f581a902ae037406c806912ca246c54f8077010656cc80d800d1305055e000873703ca014c37580b5001605e411d8769069a144c0438495078a12bc0f24053833e07ac001833903ca06a4000873702ae07a4a528199153238647d38ff9156e20ac02980a9102a0d1c0bc4053a94a014c1f6815283d307940d48531087207ba0cfc0010352079419285f1033e1bac37b98492d3a0b64968862283cb07bc00081e5001605e411d87370ed20d34943866283cb00042828507209605e20ecc17921ca0c8a0d6c241051906a60f7800102f20cfc2d2419f83de0666000817900161da439b878304561cdc1a680030646026c13541838c265a741ff87a0800300040f74021800600820a7c6d318e500863f897008003002c1a687690e7a000c9b586372e020084005834d0ed21cf40a7852b294a0f8c319936b000605e4330823b030600a452681990dd2067c19b80b1017e12c4299800101320fb20cfc1eb0e26020c35889d88043053c005834d0ed21cf431b936b000614acb8086330016123c61a819707c6000c1b081790306572c0cc86e90dce20cc5948001012a02642768eeb0ce200820ccc33902c65b3c73e8fd71ff20fb4ba041838006017a0a7c00b069a1da439e81790cc2053a0bcd31b0015055e1f183dd00161da41a6903f2082055c39b832282af1da4379980480170f740054155966e2c643d68b0a82a702bc665414581ea040400d412b98ee0bfc644411d951228b44d98a81120e2a74032842b1db503b69c78a6081cb1bcc378809481c700f4179402d805a351436b8b08805b1b443678af280170f9401686e101c6002c072880f07c60494644814515be300c3a182b30d965ebc40340e580060db4071c6db005b00b463240af863e2b7a016c1570059018627e8c88805b0f8c0168125199600b40928dcd00062984660819f15bd00b60578ccb015e00b4005800314c20a7c08e848b09ba32c44898adf063e300c6608bc513d232941a586970eb2060c0958c890e8613f4071806111ce1c3c82180ed01ca2214302842f293d04ae00580af0006203cb72411d815e000c0168a61053e0ce46018cc119622b7c5e28c770f1a1a5c125831f09b21c3c3a08df902f232ea057c00308c6002c2d6811d005a002c12f81530d42000c09580af074a119a0a9c11d0da25952095c73f11ce22dc1d284b5156a53cc5df411d801616b4001802d143e1b4437d878d0e7e239c478811d02560d243a790f914a2160452b412b94820bdcabf411d805a002c407812b015f18cc0579274805b00b4005c3e30015008e6b68a131b0e07644cf400b80461b84005802302a6055c08e8ccb0006102419c904102aa2b7c14b951b0b3e34d460c82b31fb505566e68409020e2b7c18f870d02aa235a0abc6eb0249054e00180230eca06643759041024a0ce40cb8a6119962b7c18f89e91806331c0ab8ca480c7085c4aa400b823a054c01187650006018cb728105266605ac3d581ad001505ae31883870ecd018e08e815303de000cb72838d00c5055e15981831ed1054e08e812482a32a542b78a8e823b1bac011c3e3004503262158686818b03145f3875717d503163ac875b1b19008e0f7802306d621ea05ad33110a5014620b960e809f02643c687890e4e30a2011c00302a2008c02780510aa632ec5308c0319121e340a940518db60492027c02302a2031402780e100062a6405a805104661e346fb8a49158e085c621405180460544062804f01c2000c064811c8047054402880c5009e038401186db024a041c6588bc5198232646018c890352331a011c0e1000605ac01181571b9a10246608adf1996067e6638697033d055e31981568047000c070816b004632c464c8c0319121d0c9ef935882f316d4136416b824a18cc08e815788f602a4ac382b6823b11840bc80d7069243e43c6872717e5014608e8051018a1b6c092814515be1b2c1ec4145824a331a08ec051009e000c08286db06d90146062804f01c2000c0a8811d1532154c0ab80c9028a01420abc5531246055c02880d7114504760a880c5009e047408080f502d60794092887307b107964c683f520964cf20b5c151018a05ac01183d882d7013c08e80f502020544092863307ea4cf499f81e8823b0544062804f01c25f542d194a502d62b7c6658913023a1b44163416b8006013c0a880c5294a038412f834911460c4436887b682a30ac402740c5818a013c0fa8101020a03d40a8837102d6079427382df25ee1e6c12d41e583ca049402781f502a20dc40b5810510e608943354151809e07d407a8105020207940a8856106e20d7c11087fa83eb0ddc0f2c04f06e24b820d5c1ab0b0e15ec49241ab951a15fc493419f863e1c3446b88d9119a23041c785e1175d013e02780c482a7110456f40b5842602d40a980c980060ae480f8270816b0b540fa40ad80060ee2027c0b506e60d44001822b0476013c06486db0b3e546c2ae92ad033e12dc2e080ad081e0e22056c0ad23f605ea0cfd51b0b3e5d4c0018499024a329456f8c03198e060c9dd40c9809e0dcc1a8838d2ee61b6cb07815126724ccc979879b0a89013e05a837304260d4400180c9071a067c53081ab0766332c56f8cc11806013c66341ab87e2332a0cfc12508c20d249a683b308ca407c231825f0efa) (ReplayFast.packedGroup 6 0x42440180990012048c095400987ba0024970842900661dcc0008109013204fc0a4931b04a605442b98153086a0554a8d84e7262a04cc0ae804300550556129812d26560126024840482a70264019810908524b84001813f02924c6c0a8963b10125dda0a8c0e100061dcc000837f0e7e50344778883118a147c51286cb150d052604c810900661dcc9708009009a04ac2b995cb12f22824419412b8ee60004001813f0e920dfc09590f8809b564498d400987ba0424001877308264b842148033000202641698009086a052498d880901c201320a4c109027e1dcc3328737006602640a485732b9602ac1b7414980061dcc000837f0e7e503447780eb118904fe3b98001000629e2004c33927fa0022099c0010ae604cc0a4951a82670b7c98a83bb03ce0614256411d875e25ac4b4869912d9042608e965f021203ec1af411d87ba0474019876d0c6220c41a687fb263504760198437023a1e1c30688310e7e4b8498d87af02660ebc4b1895d12d61f744b441338f0e000c39f88008257000c075411d80661834083c7730002000c0838a62822b10fc21b8868820f1dcc00083af12e100ce1ee806d006503c62be8d54813f552c3424069a0c220a202dca8b042e2c32010ce65050e3f1a005c15314c100061f283dd00421b84000800b00d20084373812d03f6203c374834d0ed2000c404809501e2142436d956f0b6a016c03fc4eb07ed016e001800b00020084034880f03f61b9c4049783069a04b43b480f126360f8c36d85092ade0ec42da80e109f2004403f84492a3257fc2a98c3500b6047404f87e711d235bc5568b0a80b730d404c805a81d7287c3658a5c80d3008437083e303de002c1a6802100d208ac11d87690002000c37490e509261ff206cc74d0fc101a601080010dd2000c03485b504d502be3be90f911de1b2c03cc8830ffd01a6005931b01ea04141298769069a01a436d824725ee084425d406980161da41a6829c804300840f74023828a4c6a010c00b069a00840f883e303de01a403c800b00420994011834d04761f2203cc00300d202bc120800b00021da424980210dd6008c03c83390676084c06c938f109e572206ccb2b0d3e0cf4530809921f2093c0a840af80160d340108023109e4daa03cc003020a1eac0b5933280470f8c034837100d202bc010800b069a000c3f880d9035a02bc010800b069a0004034805d0fe21da434086eb01b230d427c86f504ce198c0118429025201e426181710ae650fc8b38591283a2be49e180eb001a0f62075caf907b230d41e040d98a0e141482581ee815f02bc1b88068815f0084005800100d20d343b48493015e07bc011c6310046198a057c003001600041a6806906fa00843b484932a4e1cdc31e936f0a5d01a6000802100164c6c082834d04a603d41f181ef0ed218c412d86eb048e1fa43e440218042002c0018001101207ec2da81ee804307bc010800301d6002c0008053a636094c07a81348087098c0a240218006002c00083e306721da41a683970042057c2eb402183de002c000834d26361da4249822b0476008401dd2f709750086005834d0ed20004249931b0042008c98d823b0456000c97b824280471984043402183de000c005800126360f8c1be87690619000600080210016008c0f78769069a18c443182e1116208ec334402383de002c0108001069a4dac40d81788043000c011802103fe5c02010c0210046000c0bc844f2e010086011800100160d34a0b850104160082011c02306e207bc01d8023001600043b4834d072e04bc08680430cd500ee01d81ee8013002450f403b8016008c000834d093e505a011c1ef02f2002c0008769069a0e5c09783c880030f74000837100461ba400080030076113c06c86e104d5013e5288a591242293c15d89aa80770004005834d009e1bb401d82650a85013e000800b0ed2008c3748003007609ac86c852511d607ba01dc00b069a1da400080fb2e99008e000837107c6002c3b4800100a601a40958157069a04cc070803b000652942d18b2b0672008c5958099009e43e438f874d0fce31ea011ca61020e05540118993042e02bc7db403b80a6002c1a28001001604ac1a6876900a601a40998157113e41e439e8115007504ce44f86390cee556a06cc00b01b20002095c3e3026601a4029800101c2000c19c9841207e1bac57c812b0b46529475f8a1f03320552095c00b069a01a4099903f0dd60004c208053113e038400180fd20f24dac61a8af90672067c530972d027e332c663869d0255067e04c8009143e06661d7892e82af18c445886688267002c0348001069a11649aa40d98ed20d34161406980160004029844f0ed20d340018069145e02d622c839480d30004001800b0ed20d3403480d3019a03c2034c00b0ed20d34ba6405383de002c029800101f60d3405a80690dda412c00080fb00160d3402980b500d24dac2929466816b60f43e081c880d3000408480fb00161da41a680690362075a034c00101f6002c3b4834d00d21cf4282904b0002002c1a6876900d21cf4208866880d3002c03480008107000c9194069800611ba029c00b069a0004291810901f60d3c000800301f6002c09985230ed20d34078400187ba0f8c02986e10016000439b80530dd21da41a6800303b1014e0f7800102f20c0c029819f0002))) (q (ReplayFast.packedGroup 6 0x7844b9404b83a228541ff92b48047002401194c880771dcc8aa812b0d9e564a011c02300da02643b9804b01564b8407c80a1015e16dc01d845f0fdd00ee3b4835507fa53e41ca803b0fad028604c80af0b6e40840a3409f881a16dc810877d11da40c404f8c670142318a055c04b0046166497080ab01fb062c2c180f90e7e23a44648c6318c2314c62f93f918b102ae970804b00da02ac07e81788157012c970800900da008c055809902ee0664075c78701d5066607c85b70e7e23a447e88c32062319c62b819918c105de025806d00124b8407c8023015616dc04c8147a1f22144075c7891991012e011806d0012026405780eb028e4b840258176835314cc87c41518ee61cbcb8d95ef02a215ba025c04b07d105de8108c4d0359051e004802300da02bc075902101324b840a38ca10359051e3b9806d004602bc075933d007503ae0368023015e002404c859901d64b842c181d7028e1cfc0d6817711d223f446190310351075e09e83e8835b16dc87c81778ee614cc09e81770e5d03ae0118599028e00240368023015e19ac07583df087e10dc9708533194216dc04c873f21f223a447e88c3206206a49528650835316dc3b9872f2e3656640ccc84b18bd03ae97080ea80770d5401d41798ed20d541fe8293302a04a418a83b6826b5d2c294404b8dce472c025403b8a06569c3b39569007618d421f815681d710fc075813482ef1b246294157a69e4ccc45085a681d706443e340af8b1e05e2055d3b1015502863678c6d2c7e31c2016c633105a1b0a011c06d0012026497080a1004602bcbbb80f90b6e43e401680fd194102be970802301f2028404c977701d5008e00480a10b6e4b8401180990ee604f439780af0f1243e40a8c6c92bb503e607c8847198903e636786c518e503ae42882570511014639f805111de1df438d963480a3220c02840a1837e008a04fcc970d9e31aa03cc6a716c5008e011804d80125322016d0f90efa1e244778b5d110627948bb87fe8047008c970800900da02643b9802d15f201344ca809f09be167c2db90f90efa1e246fa88ef16ba0d9c03c409f994243e43a58c5e809b03f404f8ca10b6e5ddc026409f8eba17bc268845c805b008c97080990ee6027c017951b0b3e16dc0168e1921f100b600480990efa23bc441866b085200b2017c06d0dd21da400480990ee604b4373802f00d657bcb10872f03321e2433484290e29027e970802300da1ba4004809901fa1b9c07c802f00d602bc2db8ca121f101ae5cf8152805f002455783ab012a46b4075402d960e2abc7c4968913bd008e9708099004626540168af910a2095c0ab402d813200249708023132a00b4928806b10821df44778151204a19ac01c82ab060a00ba035c06d025a008c970866b005f002404c8773085201ac01795990352503405088ee805f409401c81530abe05c2011c02d07d64b84036809900462be40d6876f025a1abc6d3809f0ef22be439f802e813f369c87c874918cd008e03681d72eee19ac004806b00da4b8401681d7108249441f58099013e409400980390556054c990830502ee05c48bf8615101a16fc6d388dd0045027e214809e83af04cc33241adaeee21040abcaf9051105463b995ef2c4256640508787056900b633592e1001201b404c873f085201acb1d90a302ae2be4016812d2626052c1aa8151189a15cc87c88e710a21c7c4428519191506a63b995ef2c4256643c3871482af06b4004806b00da1dcc0d4902502a600e419a81ed02ad06a60d68429001202643b981a925c2075cb848e3283af06b4b1d800900d601b43b981572dd2123413541ada14658ec004806b085201b404c81ad005a04b42c9814b02a106c6096859302ed06b6970806d0132199439b87390e6204cc9438841007206b4b8482af2f862e7c272907d0362059430f41b1ab5e369c29987ea835b199403681330852002404c809faeee027a0d4d51b013d02beb1085772e3500b6bbb88410efa23bc44180af0e4a00b204fc7732c425c6c04f9598833f08e44c841998e6e08220c5d84526724d3c20b87ae82f31404982886f2e7a10dc294416b9a3e15ec682415782f6121c0b841558c3e1524311410b86ae1fa2050c73f155e0eac05040aba6022194280858b031602ac0854153855e409401c866a82a304b40bb968f00725c7a0a4c7090cc904fe01a9814826704b42c9808082631cfc3a493ca825704ac55886d716f504ae36786d1155102860508855145502863c7868306c5013657c90f8805b43e401680a11f12013208ec47b019619d426982fc821b081cba384b705f501360268d468213568c1f440d388f619d438084c704e902be28c802d10a2322a050c6d10a3e3e244dc805381de2aaa028c0a11189013601686d7113500261f183e528d60022021c2650fd200ae97e96e680130f7401980530cd60424401802b00664b8408380090e9204243b98001013250344778883009a10d421e8043021a034c05587cf0b5101363b98001189a10a48518051009a1424c34404da1f20e4c583949f15ea1b2458e402b80664b8408380090e921dcc0008c4d0006510c08480990b4a572c026843d0086043406680e10ee6000401581eb026202bc4974043a63600ca004c11d001100ae2739709016d008e59c90f8801300cc0048669005618dc31a80228057) (q (ReplayFast.packedGroup 6 0x1db4249800d049e07d43a0962511de225c46286cd0b5640cc0cf424f8a0621f441f88a10c110936006855703ba092c2cc8033045a088c10982610eda124c0068645031240a429495c1085207e4104424b8066084c2ab90212f5501d69a7816d2665011e03a81030876011a124c43308f2109a123c24306b204a48a34243a052006c325843308f24e6444c4123824610cc23c82ed095d053e81e814f2f5509062cc902905d64f7429480f723120b4211cd0210066084c119c5f72f55052e202814a844b220c41a88b50e82196cabb83650a2e23820f6d63f03d908463668b5f00d3279c64b8777190d013e001803304260034322806904221e1c02742118aae01a44aa908b0c4e10ac641420b8066084c06b97aa8413422c0fac7870f16329a0ebd6c901a101b603681d683db503447a87b5118623bc45a87490c4e4d6ca32955f2af619ec33c8867227e21e20eec64503dd030e061931483b3166431140638daa018a0e8ccb3191601e49ac8c9a83471d0446293bd0376086c1f9419388f60ba2018c645006104c691a97c882170964b394033804600cc62e40c9837e0fa204cc5d50131027645a88d72ae901a62db95db04e61cfc5a78c6b18f231c463a87870d9a2cd4098891527a6077410d85db0bba43c202dc9db18d22d3c63584bd01de107202cc9db18d22d3c63581d118f100ce0198c52806f0274a064033806e00cc006877300d2016400180010c1a0f8c06480d70da60764428805b2f5503261ee877300024cac10581fa80b3016401b86d30066003442880c9204103e65ab856f16a50326369803300d2032498285c911fe0facb7496ed10de113439f86d30f0e231445f8248819300dc01986d3001a26544284069806e1b4c019800d2992000c1a681070f0e2144369873f11ce22dc2b9800d12f203240d583af00d22592064c501282e14a4312862e80d315bc4b04037806e0166011805918cd013e001800d10721b4c39f81d90aee2d4c4ef81a3192500ee3fc8918806f00cc00686d3006e0d3401d87870e7e239c45b804f10a215cc1ee802303e9013e1eb8193282d00ee019803726361e1c369873f11ce22dc034804f04a603d407c87870da61cfc4738885116e003498d80e107c60f741a6800301921db4123810b083e12f40f6803b159e613464241ed94ba617c528404f800600cc006804f075e25acc2f895e809f00cc006802314ba18a40274069806e00cc1f183dd26360d343c9806904a603d40f686390f76010c00d84230ddd07b6019803700d203e400683e3000603263c386d30e7e239c45b80c9159e2944a798c8281f34cac07c831703f501a636981ed006500ee215851c806f5bb4369873f006600344288573006e008c01d94c900d2121411c83eb11fe172427a8c572b563162034c00d0da61e1c39f88e7116e0f7c08d403b8da61cfc019800d10a215cc120803780661b4c034800d0f0e1cfc47388b7006e084401d885106aa08241128355001a214498983eb11fe17242b995170a161174829861a84231dccb10985f0e5d00ee019800d00d21e1c369873f11ce22dc01b800d10a215cc3c99777025a08444a897970b9217b41198094806f00dcc2f803a80d35bb4369803300d20f7c1218787090a0fac09842438f0e1b4c39f88e7116e003408d40698da61cfc019800d10a215cc0348241804653240fa8239882a21ba0fac1f90f0e27645f78c570f7e316208dcc5f169a1e945654069adda00cc0fa86d3001a21442b98793044a0c04096821112a21cec39c80692d1d03263c386d30e7e239c44280c9023508ce47f825d05b908963698221aeee2142108d6732626082e18b840484130984b39977683eb1b4c0f6c00d10062142019c1ed006657820f8cb5307422eda0f6c0032f3d07a648788d709b6557a0f2c8b929f9078610d97aa8347189c06480ef034507662158050809b21440268051107101b6bd58851043601b20ebcb9d1712112c5bf41d181de5ec20d6c8f10fa106962c2885083471c940d14199817213ca0c5c8ff034a214207cc0f904990136322804c815718f40554177802e0d02050d0c9014105460018808821718f408541238c7e24ca033c50500cd03e6a918000815f1e243ee40838106489a055c35b057d0286b3a85888127024c210409f86124ce204cc4ff2cd501b65938aff08962c32026c42b1071008ea358022805f043c56e402380460f9c017403bab1e2d72017c04d005e008c04c90c901fe16dc01d8123266614c42998ca125b900ee0178023219200ec01f9020807700bc01190c90b6e026401d853300d70f8422f90f8807701ac01d802f00464324036809907c200fc04f80ff2ee610fcb8286330ed200d4050873c813f16dc04f406b805e008c864800901321dcc970872f0f1200fc0a8403b805e008c86485b701321dcc01f807b07c2408436d806a80731cc424992f6805f19ac01183e700124b842998429004601b404c802f00720f844ca845f21f21d2c0288c82807300ecbbb94c903c600e2035c45f035100ee1f0845f0a6610a401d81e307da00e6b1d8593025a5f3c0ba80390d12553a017d2e10046002404c877300f60f8405580af0dce00bc03583a8815f265422f853307d902ae00492e100461dcc03d853308520264373806b075258841d8977700a100ee01b803b00a1028629086f101ca) (ReplayFast.packedGroup 6 0x343a0876d04c21b8424986d9009e02ac2b9962511de1aa40914035adda011c03a804d0142166435f825900b2037c02b82130182032c2cc86bf04b20d5c3b48035072e5a7405640c1808e132400686450a6210a40f7820880af0a9c15580c100ae14ac94b96e681bf096402393ff0fb6030410980cb98ce315c6318b3518bd030615382ab10ee015c94b8390815b16640ae8622814300340568047014102b6810804700ea013400686450eda098424980ab065603040f0800d015a03e2060cad115aa2b4c3c5856e815b07d4c2381ba8157140c12780ab2b8220fc45040ab8a06093c12a83550f7501d6b76804d007e011c00680750143066c81085b70efa23bc45a811a81172b2c01495b880eb03fc40e876d04c209ec6ae84930c7a022a026c075001a011c2f186452eee01346294075808e191403a85990142000c30681052d2214c2050c04700ea00fc01985990c8a04c429485310a0a22840ff8201102e057401f85990c8a011c0198131269e14c410983e90bc60034050830717360fac1fe81f503162532050c047007e0fa41aa8645006608fc10985e30b3200343b6826126aa611c23681f5211610a4298815d01d101d6023800d0ee6191403a800100e218341ee8105042602b461c85e300fb43e4b43908a80eb003403a8239001a16dc810804701fe0f842f180aa80eb0034b76902100ea011c36c853300fa00cc1f080ff04c246b437082ab02825c1c0b3832d2f8901d6b768047001a092c03a80ff07c2030405084292042191449180cb0e3a195c45c88f503de5892065c047001a092c03a80ff07c2030405086450852408449187ec814309843b680ff014214c439d903b2dce1c840b3831b09560b2c15240c1a042191449185b701571df447781a3266610a43f64075a042003403a40718ee6000414e404787c6011a027c0670eda013a023c047299101663b6859900ce013e31d952704ca1afa023d6ed037e011c0278331001a098436c82a704260ab437080590dca1c4c272951080b34084b1288ef11da22d4818946d192a32b4a898cc8809f011c3b682610926013c436818901bd013e1f3804f008e003402c8071015609b41898270815701640ee80aa80b30934119404f87ce011c3b68261092619b416b800d0ee60dd4810804f0b3e01647eb827305563f0402a81f3022609447908813101643fa02cc2132f5a318a027c04f008e09840ee819e809f00341254047837e5bb41f38059008e0cc45e0800d0066084c0e98059008e0cc45e08033045a088c38984e50c8a16641ef81f90482072c381973f30a209741e9815f0721011e1f396ed009e16dc00680472eee0774b1288ef11ea22d446187b50182084c6318c5f07061794aba40c198c64e2c62f409d8ed2060a038c4e900e20cbc0604047813a08b4023409d80b21664033865104b2088c15382ab063a032c2148c6318be027433f40cb8a521444298404f8066088c11680cb0c8a07bc02740cb8066084c2ab8059001a1d042cc902907a6194429480f708525d1c20d865f117222dc07e811d019603ac473411d8e8219140fc81f511d103f601987690ff60d5407e82eb0d8501660df805881bf59cc12b82aa80fb084cbd5405980b25bb203ac213051901661f3807501ae16dc006805903ba58940a3826311de1e3c36386550c9a2d741128c8480b301f4198807501ae00343b987410c8a1b6cb1288ef00b2167c70c80df08f60f7c43e88c5023a0abc7e080550caa111c809411d90fa088c1169551096e12a4494976b2535037e00680d72c4a23bc44188ed0bf640741ef81d080b3082c369805880fb01d42db80d7001a1dcc3be88ef110608443a088c50b3e386203ac3e7001a1d04810807d06620474b1288ef116a037c63086c728da504c1098429055e01d4091c1f51189037e006811d047201f406f8503261a596413c40df801a047411c807d0662037c02382af054e0f7c12c824320521cc435e824902da091a06fc11d001a4084b1288ef112e22d411c8213044608b4091902903122284b82812901be14bc0be84290cb61ca43138cc3094e16cc64f411d80fa0cc4810800d0dd21b6c389819d0066084c2db814e80fb40842db800d0efa23bc45a8239023a0d5c12c822303860a9c1558c610652504c21482f500f9047600681dd04721dcc1ef90210b6e1df44769031038e011c129887d02ae10a49f4811d195a3324662853d03da32fa08ec11d0e62090a129c00d03ba08e40e38047204207d4129902907be090c39882491142091e0cb801a8487091c121825d0925071e00681dd04721dcc1ef90210b6e1df447788b5042640f40e3887d02ae10a432f865b0d9a1894313811d1b8d071e006902103ba08e41ef81f504a608b48148123031222840cbc197038d011e02a8046835706ac1d795fd12c90a763a495e885271db40a1428f8ede164c096903b0ad617bc171428d8aae5eaa144c00d10a109c6bbb962511de1d0429e9535028d09b637a86f72d3a025446d80710181098e3be93e911de32544418f891909097e30095d284b71b1c63041d18b6e0de42e5862703a212f441196de84670034019821303a75ddc11940ab8b32019c130876d092618ec0c481d3063610141aa80ab0d5a1cf212bc0552e09074e13091692dce0d5c0e9419f87be067a129c7412c4a14f48b9419fa042)))) (q (q (ReplayFast.packedGroup 6 0x16dc3f5402b81d203dc0178037008e00ac0b14047806e02ac05e80fb01d200bc01f9777001a5894477888318aa058c64680fd0a3100de05580bd01f603a4017803f2eee03dc00685b7006e00ac0a34037801a16dc0fa90f8805f03a407d80ab001a02f401b8033046a089c2e680470ed2014c03385330dd616dc01786d700b5019ebbb800d00ce01a401490f90e9a2da2034cc8d18b21e2c87c87cd2b59019e63e878b0781014e2b082370975011ebbb962511de220c023812b021e01a2023c73f10a2231464580790e4d00de07480fb0156003405e80f70b6e019cbbb80472c4a23bc4418c55006e2b8402986d100d22ea2029c14721f2034c0fa4037aeee0884631962511de225c36881630c66022c069867515a6119427e80370b6202a42ea805280cf166403340e5825a052206ec64f060e4f72054c9bb137217544e14075ad4a01d204ec13302ee021a027c1e32f9e05d41c0804e810f06040968593080206c402a801b104e1552039c04d0302164c039982d2f9e078c200407380aa177a037c1e301260f843b480e50c66263403784e900e6434cb8280870e7a037407940938ed20272023c76907d20d541fe883d01d60e543198129010e49d2015c63308f602a402382c90126063c1669395005503ee9a9962c813b1f2c04e8a1481a718cc06940bd817a03669a9972a817b316c055800d26a6041c07d86e9022e1b9c3708b9f012a07bc06c8713005258b45658c5f18c202f405c874b0d964b74be74117820e03ec36d80ab0dc216dc006802920422b2c4868c6081f702ac08b80e901f6317c3a58c6315961b44014800d0e7e231487c88d70ae62654033828b18a5045e08387690156003439f80e9022e611c13086310dd6117ca93816318c6159c62984d927a5045e05585b7001a00a463190212a762b2a083c0ab01d2041c08b865d01b200349a9962d1596317c0ac874b132a57b40a3411798ce02ac00694fb18ad041e633811701d21e1c055800d01f6318c5658c5f0da2041a08bc0ab001a1cfc0148c6320422b2c0d69624820f1cfc08341138efa23d43da83a6820f214446281e881f74d4c07d962c81d71da407540d9a54a18cc06c810682174a943ec85de820f4a94970882f2e6e5d5493a410594b20eac5ac40ff8eda51dc07f876d28ee51ac17280452f7d040e01e957081ff098417240fd885249d207cc50301f103eea358261046a0e2a07cc49d296d03de31885671ab903c63b6856481d70d541fe813e80cf019c0e48719307903a60138c5c81bf1b449e296488093003c00b812f00923c0206cc3550cc61994022818c81af10d421e970481971d8c21f8521086e373a061c7430e8a2e12060c25f090102d613e8ffa815b099c20240aba6a63192050c0292785024622780b5145e0b0a045c09108ea138413a407da05e3192036c4fb0f9a0f9c50b405789f610b4385404f82d206643114027a6a6009c632402b84b200aca234047a61a11ec1644035a51e4c6a013c047001a009c01a8003020e015c1d78a1f0daa013c0d28a50809f00d40018057075e013c1a6800d00da1dbc280886526020f5c07d84290c9605fc52e406d808e00d40018057075e287c36a8027020e1d243c3800d14a615fc87c4057804e256a027c027006a041c3c38003008e0034027805711de50340368979125e248428086d5042e2554312973480db0ebc2c38a5680af1d040da83af141e287a027c027006a041c3c38003008e00343a081ab281a23bc47b88af009e00ec5078ad115aa03c4497404f87ca00d6a648027804e1dcc01a8001265607ec18b81fc806b5bb402b8047004e00343a0804f006a0c0414783b103ea016426488e91172046a02cc59301860ef201ac0470069013e0138645008e013c01ac19b0069013e026812d0b2625440f183b107025f3c02a8245012a0974b74978d22fe0a9a01ac0270c8a011c01a800d132a07bc0274057adda011c2f18645004e04b4006804d00ae00cc10982452f5615cc10f4057804e04b402b859312a2078c1c0809504ba0c6cb744057808e178c3228027006a00344ca805703ba01b202bc0470bc60a22026c357021500d601a93b104060d5c1329672806b14042c790c9025a1dbc019821f0105009e013807107ca1dcc000804d008e00343228057006a016436a86a906562b3c5688ae1136a064c1ee84fb0aee2b4c55f877d0baa501202cc02700ae01c4bbb805880eb44f413a403580e20d343b98001008e003406b877d11de23b44419031111a016436a8acf15aa2b4457093590ba213ec01a80e109ee151c1b981cf022e069a02cc00d008e016456582172f5501663b98001000643e4428878d07ba292a02bc027069a1dcc000804d0c1a0f7408280570b324f7435f873303fe050a02bc027020a011c306821300e21dcc000800d03365eac0b5878700f9009e013864503de011c00697772c4a022c477404f90a2319a01ac00d0f3217441f5968b01b1009eb76803500ea013402380270b32072c27386bf262a35340f382750996061430093ff07d2057456b4027808e066c02785b7001a40843be88ef008e01d43a082c10852009c09183e92ca25742013d021009e16dc01a804d008e00343b986452666040c02b80270426091481e82010546318202bc25d04b2055c0ce9732804f4d3c0139332809f00d40238075009a) (q (ReplayFast.packedGroup 6 0x130431992e12876620c28180412972010c3b08049044e08acb1440499aee18cc93a92e1098250ecc418503008252e402187610ed6105c27880bf017246a4006975512ee033c06a826f1c5a2292023ce21271e38b448f40438e7a421406d97548083130402184f1017249d49708045098250ec20b8633007e010cbb5976f0ea6620cc03855900821544b88854f2e4a011c537868d001a09bc07c40478db25bea020c04100871b7c96d4041898249d4a1d863331064ce420b92e10b721cd401f875300f616f4bb583b507b60dc4064403f8db6584201ccaa31542225441b4037800e049201ac20107ba0b3436f9752806708041228003297500beb7280031ded00ae28a8f470a6a3d0a013c92d0ba22492012c9af14f61fdc513400d811e49b2004c9b11452019453e4007801a002400381f701d10036004876f000e00340a881fb025a0f749db90d9000200aa006c007001203a4013800d000601040124027800e0024074800d07ba4d4c000876f0cd601241b781150221009611580250a9900361a6800306e608ac11d802503190026003800b0012001c1a680e926d60034318834d04560f74021400d800e00243b680e9004e00341a6814524160dc4335402780121db4003877f0002001c1a683dd00120a4c004876d01d2001c1a683730c620f7411580ad004e013a006c0090eda1dfc023400ba8ae0002004c00707ca00340038371001a001c074800926a6000c005802f02024092017c8f92b2219a2005c0030c1a012a004c00701d200349a9800901ea21d2004c831001200041f1834d0006024447c87330cd2510c21e85a5001600d40b080cd005e139c6a680b700ea4c64b84402f83d605ca006c00701d20f8c1a6837326a600cc026802f006e08ac11d85cd18ca0034bbb8c5300522b2c36b803e806f0d341b980030aba04a443a402f81d2001c1a68373045608ec019804d0b9a0f8c1ee93530002000c2b9802f006e00e4006807111e631340d440398b9a0f546449701264223cc01c8d57267e198c21490a330d226fa01bc34d06e608ec11583dd07c6000c028803710ea1f3c39983b3032d0146c13841902b6040c1d9808b131a0302017c033009a03a4003834d06e608ac11d85cd07ba4d4c000802f11e61be2017c0e9000e0d340269353000600041b9822b04760f8c1ee856710ea00bc39986f901a6065a026d353008f001c01dc0030095002eae5833900165b3c7fc4033808e001c0749353000200ec019834d06e608ec1ee80030aba04a497b904b0cc60004a8d823b07c6221c21a934d009a0034632404f8242198a026cc670a6621446324047800e03a49a98001007600cc2cf403f80e243e2019c34d06e608ec11583dd000640a4bb9852b006604a4825403b800e03a49a9803f294a168c1a681eb06e608ac1ee800107c6000c02f9701008e0a54891975f22920e441df803b13d1012e0e68c64808f07ac55b8a61001a3e9a01fc34d02320dca019c03f0065001e00380d8807f12340b2826b2f8900beb82802e806f10d406b843d005d00ce0b887a900ba5c541c840258e6e18d4012402f803604a42498a2f072900963b797051042006a003c007037e0092015c09b029500960038025027a03a2012c02f01f6001c074822f0066008c1d69777004a16dc006802b192a00fc64b402b800e03a4117802501f600ac0198023075a00bc02397770b6e318c1178023075a0034012877d11de220c025803707ce117c87c86c516ba32143bb89e480971df447788831916330c7c4842902263322023d7770b6e00343c98047192a325c3628146808f318c006940d11de220c3c380230e7e011c6418f8930f613ec21486690c4a23841b28b5a808f0034a0688f50f6a23bc4418c551f1210a41d38c60806f20f40bc4033805601f407d402b8066325c01b800d00664d4c015951b000e03a40128957192a16dc01fc789108900de0199353193100ce63193530056546c019800701d2255c006874d005221146304033a6a600aca8d800701d200941178957006637246b78ba50f121b140364033aa361d5c01986690c4a54fc0148b7519e634d436280568067546c2148cf31a6a13ec36280a0805f001c4ab80e880574d4c00380e901f608bc1d6802318c9009e1cd873c800f009c05e80ab01f6001c2c9802b020a14fca3580e4805703ec003812d017a164c0558773004e0a3c4a8802b25da05dc017807b18b900be026812d0b260164019802f0ad900ae05e800701f604b42c9802b009e00ac05e80fb000e04b42c980ab006601342b6828f013900be0998086805702f400380fb051e164c0bb80e9026601ca003c0ab2dda02f400380fb015600343b980e90a1a03fc03d92a50b6e222c0118213046a1734bbb802b0a661df4bab927511de10a48518883021a076c64590331606175463d402baeee16dc00688511916014407e8146800f00ac003810f0ef5001e07480ab0056008c1138235017a03ec01781e3006e00fc2f58a152d92034400384c703324fd4025403f806e1da40748565015602f407d802f007e5ddc00683e10b6e029201bc0e9015600ac01180bd01f600bc01f9777001a00dc07885b700d6089c11a84b70c66075c164847f0b7a4c7cb82962a806f5ddcb1288ef0e7e048a015c0ab017a03ec074802f007e078c00680f70056024c03781631942) (ReplayFast.packedGroup 6 0x409200fcb7d00da2e5a00ac0050076139c011946b1982078c30c801500122df45d58b9716ba02bc315953f013204d421f84373046224c5c7801f0191005630b84e509ce1cb428785c0801313942738ccf198e185c66086190c56329463b81af00121b2435996eb119e2f141e18061108500266638ca51932026463b400580122f0400280bb04f1001601a8085006a1b7ca4280090dbe014c04a800909ce12b423d95d30832001436d96a4800b00d41998009086a10f431984e70db64fbc00a807b000a042201acbc1001100ce0238a76805b0f8cb954009806600d431992e10cc60024c4194970db600b41e594b9000e485a01ac6330d861b7497082e7173e00d483140338fc609e200ac61f02aa2424311401187be0f7400883e1002a08fc04680330c2216fc399808e806700441f0803d00661c4c89184ac806700441ef83dd07c2005401e803f008a08f401984e309d64bb402085090bfd010684280870bfd00fe03f84a8807b00cc00883df07ba0f8400a823f011a43842398819309208fc6a18089001a1e7c2ff860b00bd00ce1ef801107c20f7400a823f011a4384174803310321842019c3df00220f841ee8015047e0ba4273808d0e5a17ac2f498491a8602245b8800d26d6485200ac01107ba0f7c00a847b009e02340198067093a024a00ac09100fa612400883df07ba0054033881908e6022403a846d0106010401e8045096213ac02a81250efe00fa02ac3fb173500fe2398073083212c426a85c903be015401f4089840242b203ec09107be005400883dd00ce0ba403e84e301161274044846d00e608142ff976f0ec2049404bc02716c1024e04595510951024600883df07ba00540338611064e01f4045d55100ff450c257401587be004411390ad046a12dc2b38011046a568c08581910b8a0f6c239831b0f850046008808d002200540c8836e802b004400383dd0e5a199490b94ee8023001c00a804f00fe0f7430884771032004490b83db0e6a023a03fc015009e004403f84e707ba0674374808b011f1dfcb95408b87ba1ccc2df976b010f1d84b95407f87be0f8415e404f88f612e4151804f0dbe09e40ce837a80fb06f4389401180220f7c1f0807d066a0cb40ce827480fb1c4cbb8819c80f35c2413a403f97c223f48188cc117d246e4ab19580802300541ee847308ee18442de8075007e00441ad8eff00be007a03ac6110e6a0f6c02a805e807f11cc01f80558dca1f0a01fd5e707ba1844c24847708e60f7c1f0873d06aa0d74ad180730efe11cc5b884a10f9e04942e484772b3e01545f08157007d01ce37487c2807f077c5b884d5007d0156c2485bd08ee11cc2f394d516e22e7c27584a330de061c03982a900aa218201fd51b2372347200ac3d107be01d423d90ad058a083c1068015214e11cc03c984921ce01f41ee84e72eea2f048f295030a762e7c05884b123321a34bcc875f080e04e4092803f059e0c84521407d87be01d423d847700f242b4239807d0e262dc4107820d0022473c2ff80b130fa09a4258407d87be01d423d90ad058a067203cc3dd0c2101d61e885c32a060f442e285030e660f3403f4073840600ea002c35320960012038c007176101be0038453149a000c0ea403b807658b2036c0af16b901ae05c871280d35f4c9c740678032004c12240658a96244202fc4d30f3e5cfa02ec75328ae134c981405b8b6a40aa02cc3e7014e009202bc4f90b8a5cb2029c47522210146b828398809f0644103404d8eb21d445f640498006011e00381c48087001c0f88c9880831d04061403f946a00fc10a8219156500fe54e8215165d00ae22d81b6804b001c6318025169a009c5d8839f12b600ac62e93b718ae1b34013800717620e7c4ad935d18b6515c63387550e8a174448a402b969a009c0038bb1073e256c9ae8c5b073a2934a2b8c670eaa1d149db8c570ba2245436886c5024d009e0038916804b001c5d88c6307de001c00181c518ca293422980250b3631543a180272182317a013c003149a1a5c0018a4d0052037a012c007000607146328a4d20de319c3aa906b18be1a5c6338003149a001c01288d520620f1c3cb40258da25922010c2850536396200fd5a307b50026004803f0e263ed426694230cc61994a1d8417008a038c24183b505e20084bba801f0ab219c45cf8623004a00340dc8527267d009636c9725000e1d4c3b840218b7a4e6c30f401f85e2187c2e090b9044e12da006c3e91a860f6a004cd77001213b436f912c801335dc93a92e1008a105c260943b008218ccc4191a909e2140ca5c80b9008600240ff9755092e033c06a800d2df605c44bf400d81965dbcba44009800e35dc93a8417098218cc970943b3106140c02094b90086424c36c84f1017e02e405980972352003435584d5007e01249b38771076a09bc00487850a4e166c0234009a9724d9c21480090a4e166c716938f004e249a004d4b90a06125c11594b926ce05f42818497267208a407081b3013e04ec0048e2f0382007c25f804d191e181c08f802128f60a6472e401f803e009473a82811cb5009614c827f1fa9007e7f98e63050e3f12004c025009a007c027800900563fba027ce730a6e390200fcfd30a6e3cda004c0091daa521c75340098012007c2e985cf0145013629a854101ce3d0479d8e4323663d12024cd7724ea))) (q (q (ReplayFast.packedGroup 5 0x36ac4800c804719ac3318635263d0046008802326a601ea011c00107ca001400480230c3e17a431180110e262dc45cf947700b648e4b6a9454804700440008005001e139403d8ba1003e61fc2df401f8a064c82008c563000100360078009000a2af4aeb861e800301bc00280370002167463240018002002430e4001801a1ba400092db0e250006000800d0be22e7a006c011001a00049528003000a4fbc2f685ef00f604f4856801f0e2613b404a86e5004605dc0ca80550191008e000801f0e26003c2f684ed012a1b9400293ef0bde04f495280030b92008c6ab8cc1009a01bc016802b199d00b643285cc805754fc48a4023800a049200fc0010bda2e7a006c0010c261c4c2698b9e80030004006945700210006006972b0002004200ac1d900dd0046b5291bd20f9003600281bf002217bc2f68b7109da003c0df93ef0bde01ec3098005002217b42e4800d0c6e0204b809579003e5cfca7780c9002a495c719866a802b18d43988737002a08ec02883f8802b008c0328d570029007e18792da801b13b40df93ef0bde01ec3098005002217b4004866524ae1994b9f800d06e205ec02540118ed651dc318946b001e004498086b70b710046022863108864c84b1d90e12e6a00aa007c00909ce003c50a95d3000a194a007c0092ba6139c02e807b001e00e400280092ba6003ca3584e7003e01e40089709099601dc009803d0911007e02c802c8023003c00484e72ba60014a3584ad09962dc2007c0092ba6139c002814d095a10642388417309220642658661008a00445e0907d16e22e7c17897151e720fa40928f4f06e23ac424c40098012186438980bb1f6a18542b9803b001e0014003806f03c616642c99123012a4bb409286e3099a2f840628cc1095a4c8417885bf2eb6355c67980030e86010c485801e8013002430b86708013001c004400d8112003496781948013186c4cd800f000a00ec7758d4d0c3600d4037803f046a4a94001803b000a04946608d4d25da1734a9f8009003d00fe388812524ae016c07640358fa600d201dc03b0c321e1201dc03b0ce2186a01dc59d00dd003ebc3800f007300ec33287390c6a18dc0a28372802b00e4553400f807e0054007803b03ce078c30d816f0b2605942cc8041008e222cb95404780b25caa020c61b0ae60104053972a808300140118be124a251ac6ab871324e249a4335830b2f86061c21483cb00ae4f0c679403f801e19c201ec01107d100569f8803a801f186430b800f267a102a007c00509ce00ec30b861909ca079c04a800f0fa6005201acd7703410056b95832d02a5003e01d81e3002a139c06e8195001e) (ReplayFast.packedGroup 4 0xdcc834806b24ad004613990c1000e01a4009800b04e6001ca78801907ba0874008401980160072009c01b1699000600d8b4d000201c41d28c648003002c0098001276e0064633978118b5004e0008071074a0e8c1398007002621fc4b290c10efe515cbe983e30e621d844b8866312c2510c2e880692eb604dcb5685ff1c410066139800721825f4c00c976b00b9006e1ce80708033006c142827700323f0a00dcfd905220a6c14b8fad1cbe41a47e4401991763f6483480b4802f001c01840158c4e1a4c0314013800e00ba008c0211cda0a0c7e8400f98ba00360068027004a01bc000800717a21dfc3c294571ab24edc398857317ba2f2c62b964b0e56198a006c02500020034013877f0f0a515c39887610ae6198c62b84291f12220c633964b18b50036013839f0013256c002cd5918a900060068001001e007c2df85eb0002003c00f800d0b8a16fc2f492a10022001c0028019002e004c31a86b730d2409433183dd07be0f3c870936f173e1c4c30992db0dca1e143b840058002003c00f800d0b7e17a42e28011000a000c09e8b9f0e264b6c18c85d9254a008c2dd801a800b0024000800d2542003c00f85bf000e001430984ed002a49740374015a4ae17d2002c001001e007c00685bf0bd200240028b7128d651dc02280150885)) (q (ReplayFast.packedGroup 3 0x3c0068c5d0e821d4400480170cda0004526935307be0064629821d00290066007935306620be4ae682ef094649fc36140158da65e3a004c00f00522b2c0068c5d0e82189c36a8015169a1e4447e821b107608c49a98bb1068620441cf83690a2e002200ac00d18ba2b2c0148003002a293200bd457001d0046860800f801e317400b8010801f001c00880190c8a031c007401980920042009c0030015004600080330006025a006c00b000600345a6400f801e2d02005ca4d0003009403883a518ca004c005800100e20e8c860801112ce25c44b4874107c624bc36a81e529e5004600982730efe1cd43c2801102da) (ReplayFast.packedGroup 2 0x88c5f0006003462e8741000a000401488c50d8e004c5ae4005800200a43a28003118a003412d8c5c8007001c0018017121e4e7410e83df0011000e00b8c668003005c633802500160024000821307be003c00493531762000c5a6801717de08749ce890f106a0f9c1cf85af13b2256c07780048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41900 : (runProg 6 (evenMask 217) (s41900,get4 s41900 0) p41900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h79 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s41900 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7774 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5518 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2453 u79 79),Z6479,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 Z304 7),Z3707,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z977,Z5146,Z977,Z977⟩,⟨(R Z1919 u69 69),(R (R Z5611 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u119 Z2652 119),Z6884,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R u7 Z1137 7),Z5268,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R (R Z5677 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u119 Z2876 119),Z7096,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z605,(R (R Z4846 u36 36) u100 100),Z605,Z605⟩,⟨Z1359,Z5374,Z1359,Z1359⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7390 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z888,(R (R Z5061 u36 36) u100 100),Z888,Z888⟩,⟨(R u65 Z1701 65),Z5542,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z6720,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z3750,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1002,Z5185,Z1002,Z1002⟩,⟨Z1951,(R (R Z5628 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2684,Z6905,Z2684,Z2684⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4755 u32 32) u96 96),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1203 u32 32),Z5290,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2164,(R (R Z5693 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u57 Z2941 57),(R Z7168 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,Z4896,Z657,Z657⟩,⟨(R u28 Z1398 28),Z5404,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2290 u100 100),Z5827,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7470,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z5097,Z913,Z913⟩,⟨(R Z1759 u100 100),Z5574,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z386,Z3787,Z386,Z386⟩,⟨Z1056,Z5227,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R (R Z5645 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,(R Z6957 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z550,Z4791,Z550,Z550⟩,⟨Z1235,(R (R Z5315 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2207,Z5711,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7234,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4934,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1469 u30 30),(R (R Z5439 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5858,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,(R Z7562 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3644,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z952,(R (R Z5125 u32 32) u96 96),Z952,Z952⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2596,(R Z6816 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,⟨Z1089,(R (R Z5246 u32 32) u96 96),Z1089,Z1089⟩,⟨Z2058,(R (R Z5661 u36 36) u100 100),Z2058,Z2058⟩,⟨(R u119 Z2856 119),Z7031,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z576,(R (R Z4829 u32 32) u96 96),Z576,Z576⟩,⟨Z1288,(R (R Z5350 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2233,Z5759,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7298,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z795,(R (R Z4985 u32 32) u96 96),Z795,Z795⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5460,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2425,(R Z6163 u116 116),Z2425,Z2425⟩,⟨Z3427,Z7657,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7791,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5036,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1605 u79 79),(R (R Z5522 u36 36) u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2463,(R Z6595 u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z315 7),Z3713,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z981 28),Z5155,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1923 u69 69),(R (R Z5615 u32 32) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u119 Z2658 119),Z6888,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨(R u71 Z1158 71),Z5274,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R (R Z5681 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,Z7124,Z2897,Z2897⟩⟩,⟨⟨(R Z625 u5 5),Z4860,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1384,Z5381,Z1384,Z1384⟩,⟨(R Z2267 u36 36),Z5806,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7412,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5066,Z897,Z897⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6727,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1019 u116 116),Z5197,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5632 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2692 u36 36),Z6911,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z522,Z4762,Z522,Z522⟩,⟨Z1209,Z5298,Z1209,Z1209⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5697 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7193,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4903,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1408 28),Z5416,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2294 u100 100),Z5836,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3321,Z7490,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨Z917,Z5113,Z917,Z917⟩,⟨Z1763,Z5578,Z1763,Z1763⟩,⟨Z2563,Z6782,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z398 1),Z3800,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1064,Z5234,Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R (R Z5649 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2780 62),Z6978,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4807,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1245 57),Z5332,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2216,Z5728,Z2216,Z2216⟩,⟨(R u57 Z3019 57),Z7259,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4944,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1475 94),(R (R Z5443 u36 36) u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨Z3375,Z7585,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z964 u67 67),(R (R Z5129 u36 36) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1879,(R (R Z5598 u32 32) u96 96),Z1879,Z1879⟩,⟨(R (R Z2611 u118 118) u122 122),Z6848,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z453,Z3841,Z453,Z453⟩,⟨(R u94 Z1104 94),(R (R Z5252 u36 36) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2071,(R (R Z5665 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u119 Z2860 119),Z7049,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z583,(R (R Z4833 u32 32) u96 96),Z583,Z583⟩,⟨(R Z1313 u30 30),(R (R Z5354 u36 36) u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2237,Z5775,Z2237,Z2237⟩,⟨(R u121 Z3057 121),Z7332,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4989 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5480,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2429,(R Z6227 u116 116),Z2429,Z2429⟩,⟨Z3443,(R Z7683 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7810 u116 116),(R u65 Z22 65)⟩,⟨Z859,Z5044,Z859,Z859⟩,⟨(R u1 Z1672 1),(R (R Z5526 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6659,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z985 28),Z5163,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1928,(R (R Z5619 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2668,Z6893,Z2668,Z2668⟩⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,⟨(R u71 Z1167 71),Z5279,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R (R Z5685 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u119 Z2914 119),Z7142,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z644,Z4874,Z644,Z644⟩,⟨(R Z1388 u92 92),Z5389,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2274,Z5814,Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7430,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R (R Z5076 u36 36) u100 100),Z904,Z904⟩,⟨(R Z1736 u36 36),Z5557,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2535 121),Z6735,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3763,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,Z5205,Z1023,Z1023⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5636 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2738,Z6923,Z2738,Z2738⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4772 u36 36) u100 100),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1221,Z5302,Z1221,Z1221⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5701 u36 36) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u94 Z681 94),Z4914,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2316 u46 46),Z5841,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z7508,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3609,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z941 u3 3),(R (R Z5117 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5586,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2572,Z6793,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1073 u69 69),(R (R Z5238 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5653 u36 36) u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u62 Z2787 62),(R Z6990 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z558 28),Z4812,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1270 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z5741,Z2221,Z2221⟩,⟨(R u57 Z3029 57),Z7266,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z759,(R (R Z4966 u32 32) u96 96),Z759,Z759⟩,⟨(R u94 Z1481 94),(R (R Z5447 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2407,(R Z6023 u116 116),Z2407,Z2407⟩,⟨Z3385,(R Z7603 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z289,Z3672,Z289,Z289⟩,⟨(R Z969 u67 67),(R (R Z5133 u36 36) u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1898,(R (R Z5603 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2621,Z6858,Z2621,Z2621⟩⟩,⟨⟨Z461,Z3860,Z461,Z461⟩,⟨(R u94 Z1113 94),(R (R Z5256 u36 36) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2078 u100 100),(R (R Z5669 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u119 Z2865 119),Z7069,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4837 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u94 Z1331 94),(R (R Z5359 u36 36) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2241,Z5782,Z2241,Z2241⟩,⟨Z3069,Z7366,Z3069,Z3069⟩⟩,⟨⟨Z811,(R (R Z4993 u36 36) u100 100),Z811,Z811⟩,⟨(R Z1574 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2435,Z6335,Z2435,Z2435⟩,⟨Z3449,Z7715,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,Z7843,(R u65 Z33 65)⟩,⟨Z879,Z5050,Z879,Z879⟩,⟨(R u65 Z1694 65),(R (R Z5530 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z6695 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z335 7),Z3737,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z989,Z5178,Z989,Z989⟩,⟨(R Z1945 u46 46),(R (R Z5623 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,Z6897,Z2675,Z2675⟩⟩,⟨⟨Z499,(R (R Z4738 u32 32) u96 96),Z499,Z499⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5283,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2157 u46 46),(R (R Z5689 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2936 57),Z7158,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4882,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1392 u92 92),Z5396,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z5820,Z2281,Z2281⟩,⟨(R Z3234 u64 64),Z7457,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R (R Z5089 u32 32) u96 96),Z909,Z909⟩,⟨Z1755,Z5565,Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R Z6746 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3780,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1049 u5 5),Z5211,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1986 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2744,Z6937,Z2744,Z2744⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4782,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1230 u96 96),Z5309,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2198,(R (R Z5705 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4928,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1458,(R (R Z5435 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2332,Z5851,Z2332,Z2332⟩,⟨Z3351,(R Z7520 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3620,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z945,(R (R Z5121 u32 32) u96 96),Z945,Z945⟩,⟨(R Z1791 u3 3),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2582,Z6809,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z428 65),Z3828,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1077,(R (R Z5242 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2044,(R (R Z5657 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u119 Z2852 119),Z7006,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u28 Z565 28),Z4824,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1277 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z5749,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z7279,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1490,(R (R Z5451 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2417,Z6067,Z2417,Z2417⟩,⟨Z3413,(R Z7630 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3690,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z973,(R (R Z5137 u36 36) u100 100),Z973,Z973⟩,⟨Z1903,(R (R Z5607 u32 32) u96 96),Z1903,Z1903⟩,⟨(R Z2634 u55 55),Z6870,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,⟨(R Z1125 u118 118),Z5264,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,(R (R Z5673 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u119 Z2872 119),Z7088,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4842 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1347 28),Z5369,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z5793,Z2246,Z2246⟩,⟨(R u28 Z3081 28),Z7379,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5000 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1579,(R (R Z5514 u32 32) u96 96),Z1579,Z1579⟩,⟨(R Z2449 u79 79),Z6405,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3456,(R Z7728 u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,Z7779,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2454,Z6581,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z305 7),Z3708,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z978 28),Z5148,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1920 u69 69),(R (R Z5612 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2655,Z6885,Z2655,Z2655⟩⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R Z5678 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u119 Z2877 119),Z7103,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z609,(R (R Z4847 u36 36) u100 100),Z609,Z609⟩,⟨Z1378,Z5375,Z1378,Z1378⟩,⟨Z2255,Z5802,Z2255,Z2255⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7392,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z891,Z5062,Z891,Z891⟩,⟨(R u65 Z1703 65),Z5543,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6723,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1008,Z5188,Z1008,Z1008⟩,⟨Z1954,(R (R Z5629 u32 32) u96 96),Z1954,Z1954⟩,⟨(R Z2689 u36 36),Z6906,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4756 u36 36) u100 100),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1205,Z5292,Z1205,Z1205⟩,⟨Z2166,(R (R Z5694 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u57 Z2942 57),Z7179,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z663,Z4897,Z663,Z663⟩,⟨(R u28 Z1402 28),Z5406,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2291,Z5831,Z2291,Z2291⟩,⟨Z3317,Z7475,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,Z5100,Z914,Z914⟩,⟨(R Z1760 u100 100),Z5575,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2556,Z6760,Z2556,Z2556⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨Z1058,Z5229,Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R (R Z5646 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6960,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z551,Z4797,Z551,Z551⟩,⟨(R u57 Z1239 57),Z5325,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,Z5713,Z2209,Z2209⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7241,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4936,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1470 u30 30),(R (R Z5440 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5860,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3359,(R Z7564 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z954,(R (R Z5126 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1817 u67 67),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6832,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z441,Z3837,Z441,Z441⟩,⟨(R Z1098 u30 30),(R (R Z5247 u36 36) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2059,(R (R Z5662 u36 36) u100 100),Z2059,Z2059⟩,⟨(R u119 Z2857 119),(R Z7032 u116 116),(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z577,(R (R Z4830 u32 32) u96 96),Z577,Z577⟩,⟨(R u28 Z1290 28),(R (R Z5351 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2234,Z5766,Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z7303,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z797,(R (R Z4986 u32 32) u96 96),Z797,Z797⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5471,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2426,Z6175,Z2426,Z2426⟩,⟨Z3428,(R Z7665 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R Z7792 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5038,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R (R Z5523 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2472,(R Z6623 u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3715,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z982,Z5156,Z982,Z982⟩,⟨Z1924,(R (R Z5616 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2659,Z6889,Z2659,Z2659⟩⟩,⟨⟨Z487,Z3880,Z487,Z487⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R (R Z5682 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z7126 u116 116),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨Z631,Z4866,Z631,Z631⟩,⟨Z1385,Z5382,Z1385,Z1385⟩,⟨Z2269,Z5808,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7419,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5069,Z899,Z899⟩,⟨Z1729,Z5549,Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z6729 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3759,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5199,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1973 u118 118),(R (R Z5633 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2719,Z6912,Z2719,Z2719⟩⟩,⟨⟨Z523,Z4766,Z523,Z523⟩,⟨Z1212,Z5299,Z1212,Z1212⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5698 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4908 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1409 28),Z5417,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3595,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z926,Z5114,Z926,Z926⟩,⟨(R Z1764 u100 100),Z5582,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2564,Z6784,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z401 1),Z3801,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1067,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z1067,Z1067⟩,⟨(R u71 Z2018 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),(R Z6980 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z555,Z4808,Z555,Z555⟩,⟨(R u57 Z1248 57),Z5338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R u57 Z3020 57),Z7260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1476 94),(R (R Z5444 u36 36) u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2402,Z5868,Z2402,Z2402⟩,⟨Z3378,(R Z7586 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3661,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z966 u67 67),(R (R Z5130 u36 36) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1893 u5 5),(R (R Z5599 u32 32) u96 96),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6852,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z456,Z3854,Z456,Z456⟩,⟨(R u94 Z1107 94),(R (R Z5253 u36 36) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2072,(R (R Z5666 u36 36) u100 100),Z2072,Z2072⟩,⟨(R u119 Z2862 119),Z7055,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨Z585,(R (R Z4834 u32 32) u96 96),Z585,Z585⟩,⟨(R u94 Z1319 94),(R (R Z5356 u36 36) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2238,Z5776,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z7339,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4990 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2430,Z6277,Z2430,Z2430⟩,⟨Z3445,Z7701,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7813 u116 116),(R u65 Z23 65)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨(R u1 Z1674 1),(R (R Z5527 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z6675,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z332 71),Z3729,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z986,Z5170,Z986,Z986⟩,⟨Z1931,(R (R Z5620 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2670,Z6894,Z2670,Z2670⟩⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨(R u71 Z1169 71),Z5280,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R (R Z5686 u36 36) u100 100),Z2131,Z2131⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7143 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4875,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1389 u92 92),Z5390,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2275,Z5815,Z2275,Z2275⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z5082,Z905,Z905⟩,⟨Z1743,Z5560,Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z6737,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1032,Z5206,Z1032,Z1032⟩,⟨Z1977,(R (R Z5637 u32 32) u96 96),Z1977,Z1977⟩,⟨(R Z2740 u55 55),Z6928,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4774,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1224,Z5305,Z1224,Z1224⟩,⟨Z2189,(R (R Z5702 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z7206,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u94 Z684 94),Z4919,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5432 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2318 u46 46),Z5842,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,(R Z7510 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3610,Z179,Z179⟩,⟨(R Z942 u3 3),(R (R Z5118 u32 32) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2576,Z6795,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z422 65),Z3823,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1074 u69 69),(R (R Z5239 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5654 u36 36) u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u62 Z2789 62),Z7001,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4813 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1271 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z5742,Z2222,Z2222⟩,⟨(R u57 Z3030 57),Z7267,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z762,(R (R Z4967 u36 36) u100 100),Z762,Z762⟩,⟨Z1484,(R (R Z5448 u36 36) u100 100),Z1484,Z1484⟩,⟨Z2408,Z6029,Z2408,Z2408⟩,⟨Z3386,Z7614,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z291,Z3675,Z291,Z291⟩,⟨Z970,(R (R Z5134 u36 36) u100 100),Z970,Z970⟩,⟨Z1899,(R (R Z5604 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2623,Z6865,Z2623,Z2623⟩⟩,⟨⟨Z467,Z3861,Z467,Z467⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨(R Z2079 u100 100),(R (R Z5670 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u119 Z2866 119),Z7073,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z594,(R (R Z4838 u36 36) u100 100),Z594,Z594⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5360 u36 36) u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2242,Z5783,Z2242,Z2242⟩,⟨Z3071,Z7367,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4996 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1575 u32 32),(R (R Z5511 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2438,(R Z6343 u116 116),Z2438,Z2438⟩,⟨Z3451,(R Z7716 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3506,(R Z7844 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z882,Z5053,Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R Z5531 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6703 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3738,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z990 28),Z5180,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1948 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2677,Z6898,Z2677,Z2677⟩⟩,⟨⟨Z500,(R (R Z4739 u36 36) u100 100),Z500,Z500⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5286,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2159 u46 46),(R (R Z5690 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2938 57),Z7159,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z652,Z4888,Z652,Z652⟩,⟨Z1393,Z5399,Z1393,Z1393⟩,⟨Z2284,Z5821,Z2284,Z2284⟩,⟨(R u119 Z3254 119),Z7458,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R (R Z5090 u36 36) u100 100),Z910,Z910⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1050,Z5212,Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2757 119),Z6942,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z546,Z4785,Z546,Z546⟩,⟨(R Z1232 u96 96),Z5310,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2200,(R (R Z5706 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1459,(R (R Z5436 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3632,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z947,(R (R Z5122 u32 32) u96 96),Z947,Z947⟩,⟨Z1805,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z1805,Z1805⟩,⟨Z2584,Z6811,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z430 65),Z3829,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1079,(R (R Z5243 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z2052 u36 36),(R (R Z5658 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u119 Z2853 119),Z7010,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1279 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z5750,Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z7287,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z780,(R (R Z4980 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1499 u125 125),(R (R Z5452 u36 36) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2418,Z6087,Z2418,Z2418⟩,⟨Z3422,Z7639,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3691,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z974,Z5139,Z974,Z974⟩,⟨Z1905,(R (R Z5608 u32 32) u96 96),Z1905,Z1905⟩,⟨(R Z2635 u55 55),Z6878,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨Z1129,Z5265,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z5674 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u119 Z2873 119),Z7090,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4843 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1349 28),Z5370,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,⟨(R u28 Z3091 28),Z7384,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5001 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1590,(R (R Z5515 u32 32) u96 96),Z1590,Z1590⟩,⟨(R Z2450 u79 79),Z6435,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3458,(R Z7730 u116 116),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3473,Z7783,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2459,Z6585,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z306 7),Z3710,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z979 28),Z5150,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1921 u69 69),(R (R Z5613 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u119 Z2656 119),Z6886,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R Z5679 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R Z7105 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z615,(R (R Z4848 u36 36) u100 100),Z615,Z615⟩,⟨Z1379,Z5376,Z1379,Z1379⟩,⟨Z2258,Z5804,Z2258,Z2258⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7393 u116 116),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z892,Z5063,Z892,Z892⟩,⟨(R u65 Z1704 65),Z5544,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6725,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1017 u92 92),Z5189,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1957,(R (R Z5630 u32 32) u96 96),Z1957,Z1957⟩,⟨(R Z2690 u36 36),Z6909,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z518 u3 3),Z4759,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1207 u32 32),Z5295,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2171,(R (R Z5695 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u57 Z2943 57),Z7184,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4899,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1403 28),Z5410,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2292 u100 100),Z5833,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3318,Z7483,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R (R Z5102 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1761 u100 100),Z5576,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,Z6775,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3795,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1060,Z5232,Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R (R Z5647 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2774 62),Z6967,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4800 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1242 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5714,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7244,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4939 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1471 u30 30),(R (R Z5441 u32 32) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5862,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z267,Z3647,Z267,Z267⟩,⟨Z958,(R (R Z5127 u36 36) u100 100),Z958,Z958⟩,⟨Z1871,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6835,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z447,Z3839,Z447,Z447⟩,⟨(R Z1102 u30 30),(R (R Z5248 u36 36) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2064,(R (R Z5663 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u119 Z2858 119),Z7038,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z579,(R (R Z4831 u32 32) u96 96),Z579,Z579⟩,⟨(R u28 Z1291 28),(R (R Z5352 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R u121 Z3055 121),Z7316,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z799,(R (R Z4987 u32 32) u96 96),Z799,Z799⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5476,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2427,Z6217,Z2427,Z2427⟩,⟨Z3430,Z7674,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3491,(R Z7794 u116 116),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R (R Z5524 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6639,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3716,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z983,Z5158,Z983,Z983⟩,⟨Z1925,(R (R Z5617 u32 32) u96 96),Z1925,Z1925⟩,⟨(R Z2663 u116 116),Z6890,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R u71 Z1163 71),Z5276,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R (R Z5683 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u55 55) u64 64),Z7137,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z632,Z4868,Z632,Z632⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨Z2271,Z5809,Z2271,Z2271⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7421 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z5071,Z902,Z902⟩,⟨Z1732,Z5550,Z1732,Z1732⟩,⟨(R u57 Z2521 57),Z6731,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3760,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5202,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5634 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2726,Z6913,Z2726,Z2726⟩⟩,⟨⟨Z529,Z4767,Z529,Z529⟩,⟨Z1215,Z5300,Z1215,Z1215⟩,⟨(R Z2186 u122 122),(R (R Z5699 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2947 57),Z7202,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,(R (R Z4909 u36 36) u100 100),Z679,Z679⟩,⟨(R u28 Z1410 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2310,Z5838,Z2310,Z2310⟩,⟨Z3323,Z7498,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3596,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R Z938 u3 3),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2566,Z6789,Z2566,Z2566⟩⟩,⟨⟨(R u65 Z415 65),Z3803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1070 u69 69),(R (R Z5236 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5651 u32 32) u96 96),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u62 Z2783 62),Z6983,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4810,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨(R u57 Z3021 57),Z7261,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4953 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1478 94),(R (R Z5445 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2404,Z5869,Z2404,Z2404⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z286,Z3663,Z286,Z286⟩,⟨(R Z967 u67 67),(R (R Z5131 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1894 u5 5),(R (R Z5601 u32 32) u96 96),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2613,(R Z6854 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z458,Z3858,Z458,Z458⟩,⟨Z1108,(R (R Z5254 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2076,(R (R Z5667 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u119 Z2863 119),Z7059,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z587,(R (R Z4835 u32 32) u96 96),Z587,Z587⟩,⟨(R u94 Z1320 94),(R (R Z5357 u36 36) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2239,Z5777,Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z7349,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4991 u36 36) u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨Z2432,Z6279,Z2432,Z2432⟩,⟨Z3446,Z7708,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7815 u116 116),(R u65 Z31 65)⟩,⟨Z875,Z5046,Z875,Z875⟩,⟨(R u65 Z1689 65),(R (R Z5528 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6683 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3733,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u28 Z987 28),Z5172,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1934,(R (R Z5621 u32 32) u96 96),Z1934,Z1934⟩,⟨Z2671,Z6895,Z2671,Z2671⟩⟩,⟨⟨Z492,Z3886,Z492,Z492⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5281,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2136,(R (R Z5687 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u57 Z2933 57),Z7148,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4876,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1390 u92 92),Z5393,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2278,Z5816,Z2278,Z2278⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7442 u116 116),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5086,Z906,Z906⟩,⟨Z1744,Z5562,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6739,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1044 u5 5),(R (R Z5209 u32 32) u96 96),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1981 7),(R (R Z5638 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2741 u55 55),(R Z6930 u116 116),(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R Z543 u67 67),Z4778,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1227,Z5307,Z1227,Z1227⟩,⟨Z2194,(R (R Z5703 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7211,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,(R (R Z4924 u32 32) u96 96),Z689,Z689⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5433 u32 32) u96 96),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R Z2319 u46 46),Z5845,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,Z7513,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z181,Z3611,Z181,Z181⟩,⟨(R Z943 u3 3),(R (R Z5119 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2579,(R Z6804 u116 116),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z424 65),Z3826,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1075 u69 69),(R (R Z5240 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,(R (R Z5655 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u62 Z2790 62),Z7002,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4814 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1274 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z5747,Z2223,Z2223⟩,⟨(R u57 Z3031 57),(R Z7270 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z769,Z4969,Z769,Z769⟩,⟨Z1485,(R (R Z5449 u36 36) u100 100),Z1485,Z1485⟩,⟨Z2413,Z6031,Z2413,Z2413⟩,⟨Z3388,(R Z7616 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z292,Z3677,Z292,Z292⟩,⟨Z971,(R (R Z5135 u36 36) u100 100),Z971,Z971⟩,⟨Z1900,(R (R Z5605 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2629,(R Z6867 u116 116),Z2629,Z2629⟩⟩,⟨⟨Z469,Z3862,Z469,Z469⟩,⟨(R u94 Z1116 94),Z5260,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2081 u100 100),(R (R Z5671 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u119 Z2868 119),Z7078,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4839 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1341,(R (R Z5361 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨Z3079,Z7373,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4997 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1576 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2439,Z6387,Z2439,Z2439⟩,⟨Z3454,Z7719,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,(R Z7849 u116 116),Z35⟩,⟨Z885,Z5055,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5534,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6713,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z3739,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z997,Z5181,Z997,Z997⟩,⟨(R Z1949 u46 46),(R (R Z5626 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2679,(R Z6899 u116 116),Z2679,Z2679⟩⟩,⟨⟨Z503,Z4749,Z503,Z503⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R (R Z5691 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2939 57),Z7163,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4891,Z653,Z653⟩,⟨(R u28 Z1396 28),Z5402,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2287,Z5825,Z2287,Z2287⟩,⟨(R u119 Z3255 119),(R Z7459 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,Z5092,Z911,Z911⟩,⟨Z1757,Z5572,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3784,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R (R Z5642 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2758 119),Z6950,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z547,(R (R Z4786 u32 32) u96 96),Z547,Z547⟩,⟨(R Z1233 u96 96),Z5311,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2204,(R (R Z5707 u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7224,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R (R Z5437 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z3353,Z7553,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3633,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z948,(R (R Z5123 u32 32) u96 96),Z948,Z948⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2585,Z6814,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z431 65),Z3830,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1082,(R (R Z5244 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2053 u36 36),(R (R Z5659 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u119 Z2854 119),Z7018,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z573,(R (R Z4827 u32 32) u96 96),Z573,Z573⟩,⟨(R u121 Z1280 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z5752,Z2230,Z2230⟩,⟨(R u121 Z3045 121),(R Z7288 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4981 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5453 u36 36) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2420,(R Z6095 u116 116),Z2420,Z2420⟩,⟨Z3424,(R Z7641 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3694,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z975 28),Z5141,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1911,(R (R Z5609 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2637,(R Z6879 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z5675 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z2874 119),Z7091,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z599,(R (R Z4844 u36 36) u100 100),Z599,Z599⟩,⟨Z1352,Z5371,Z1352,Z1352⟩,⟨Z2249,Z5796,Z2249,Z2249⟩,⟨(R Z3092 u64 64),(R Z7386 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z827 1),Z5013,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1592,(R (R Z5516 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2451 u79 79),(R Z6443 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3469,Z7772,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7788,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5521 u36 36) u100 100),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2461,Z6587,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z314 7),Z3712,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z980,Z5153,Z980,Z980⟩,⟨(R Z1922 u69 69),(R (R Z5614 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u119 Z2657 119),Z6887,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z484,Z3878,Z484,Z484⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z5680 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2890,Z7114,Z2890,Z2890⟩⟩,⟨⟨(R Z620 u5 5),Z4857,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨Z2261,Z5805,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7407,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,Z5064,Z894,Z894⟩,⟨Z1706,Z5545,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6726,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5192,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1963,(R (R Z5631 u32 32) u96 96),Z1963,Z1963⟩,⟨(R Z2691 u36 36),Z6910,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z519 u3 3),Z4761,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1208 u32 32),Z5297,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2177,(R (R Z5696 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u57 Z2944 57),Z7185,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4901,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1404 28),Z5414,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2293 u100 100),Z5834,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3319,(R Z7484 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z916,Z5111,Z916,Z916⟩,⟨(R Z1762 u100 100),Z5577,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2561,Z6780,Z2561,Z2561⟩⟩,⟨⟨(R u1 Z392 1),Z3799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1062,Z5233,Z1062,Z1062⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5648 u32 32) u96 96),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u62 Z2777 62),(R Z6969 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z553,(R (R Z4801 u36 36) u100 100),Z553,Z553⟩,⟨(R u57 Z1244 57),Z5330,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z5722,Z2212,Z2212⟩,⟨Z3018,Z7245,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4940 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1472 u30 30),(R (R Z5442 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),Z5863,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3649,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z961,(R (R Z5128 u36 36) u100 100),Z961,Z961⟩,⟨Z1873,(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),Z1873,Z1873⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6837 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z452,Z3840,Z452,Z452⟩,⟨Z1103,(R (R Z5249 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2070,(R (R Z5664 u36 36) u100 100),Z2070,Z2070⟩,⟨(R u119 Z2859 119),Z7044,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z581,(R (R Z4832 u32 32) u96 96),Z581,Z581⟩,⟨(R u28 Z1302 28),(R (R Z5353 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z5772,Z2236,Z2236⟩,⟨(R u121 Z3056 121),Z7328,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z802,(R (R Z4988 u32 32) u96 96),Z802,Z802⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5479,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2428,Z6219,Z2428,Z2428⟩,⟨Z3441,Z7682,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7806 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5043,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R (R Z5525 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6647 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3718,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z984 28),Z5159,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1927,(R (R Z5618 u32 32) u96 96),Z1927,Z1927⟩,⟨Z2667,Z6892,Z2667,Z2667⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5277,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2126 121),(R (R Z5684 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2904 u64 64),Z7141,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z635,Z4869,Z635,Z635⟩,⟨Z1387,Z5388,Z1387,Z1387⟩,⟨Z2272,Z5810,Z2272,Z2272⟩,⟨(R u62 Z3181 62),Z7425,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,(R (R Z5075 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1735 u36 36),Z5552,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),Z6733,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3762,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5204,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5635 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2729,Z6919,Z2729,Z2729⟩⟩,⟨⟨Z535,(R (R Z4771 u32 32) u96 96),Z535,Z535⟩,⟨Z1220,Z5301,Z1220,Z1220⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5700 u36 36) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2948 57),Z7203,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z4912,Z680,Z680⟩,⟨(R u28 Z1414 28),Z5429,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2313,Z5840,Z2313,Z2313⟩,⟨Z3325,(R Z7499 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3606,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z940 u3 3),(R (R Z5116 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1782,Z5585,Z1782,Z1782⟩,⟨Z2567,(R Z6791 u116 116),Z2567,Z2567⟩⟩,⟨⟨(R u65 Z418 65),Z3805,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1072 u69 69),(R (R Z5237 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2021 71),(R (R Z5652 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2786 62),Z6988,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨(R u121 Z1268 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z5740,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z7262,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,(R (R Z4954 u36 36) u100 100),Z758,Z758⟩,⟨(R u94 Z1479 94),(R (R Z5446 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2406,Z5871,Z2406,Z2406⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R Z968 u67 67),(R (R Z5132 u36 36) u100 100),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z1897 u5 5),(R (R Z5602 u32 32) u96 96),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2616,Z6857,Z2616,Z2616⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R u94 Z1110 94),(R (R Z5255 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2077 u100 100),(R (R Z5668 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u119 Z2864 119),Z7064,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z590,(R (R Z4836 u32 32) u96 96),Z590,Z590⟩,⟨Z1322,(R (R Z5358 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2240,Z5781,Z2240,Z2240⟩,⟨(R u121 Z3060 121),(R Z7351 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4992 u36 36) u100 100),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1568,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z1568,Z1568⟩,⟨Z2433,Z6313,Z2433,Z2433⟩,⟨Z3447,Z7714,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3503,Z7837,(R u65 Z32 65)⟩,⟨Z877,Z5049,Z877,Z877⟩,⟨(R u65 Z1692 65),(R (R Z5529 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6691,Z2489,Z2489⟩⟩,⟨⟨Z334,Z3735,Z334,Z334⟩,⟨(R u28 Z988 28),Z5176,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1937,(R (R Z5622 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2673,Z6896,Z2673,Z2673⟩⟩,⟨⟨Z493,Z4737,Z493,Z493⟩,⟨(R u71 Z1172 71),Z5282,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z5688 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u57 Z2935 57),Z7154,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4881,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1391 u92 92),Z5395,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z5817,Z2280,Z2280⟩,⟨(R (R Z3233 u55 55) u64 64),Z7456,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5088,Z908,Z908⟩,⟨Z1746,Z5564,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1046 u5 5),(R (R Z5210 u36 36) u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1984 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2743 u55 55),Z6933,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4781,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1229 u96 96),Z5308,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,(R (R Z5704 u36 36) u100 100),Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4925 u36 36) u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1447,(R (R Z5434 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z5846,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,Z7518,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z184,Z3613,Z184,Z184⟩,⟨Z944,(R (R Z5120 u32 32) u96 96),Z944,Z944⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2581,Z6807,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z427 65),Z3827,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1076,(R (R Z5241 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2032,(R (R Z5656 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u62 Z2792 62),Z7005,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z564,Z4816,Z564,Z564⟩,⟨(R u121 Z1276 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7278,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z771,Z4978,Z771,Z771⟩,⟨Z1487,(R (R Z5450 u36 36) u100 100),Z1487,Z1487⟩,⟨Z2415,Z6047,Z2415,Z2415⟩,⟨Z3390,(R Z7628 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3689,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z972 28),(R (R Z5136 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1902,(R (R Z5606 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2633,Z6869,Z2633,Z2633⟩⟩,⟨⟨Z470,Z3863,Z470,Z470⟩,⟨(R u94 Z1119 94),Z5262,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2082 u100 100),(R (R Z5672 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u119 Z2869 119),Z7087,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4840 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1346 28),(R (R Z5362 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨(R u28 Z3080 28),(R Z7375 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4999 u36 36) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1578 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2441,(R Z6395 u116 116),Z2441,Z2441⟩,⟨Z3455,Z7727,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R (R Z5060 u32 32) u96 96),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5541,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6718,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z3741,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z999,Z5184,Z999,Z999⟩,⟨(R Z1950 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2681,Z6903,Z2681,Z2681⟩⟩,⟨⟨(R Z514 u3 3),Z4753,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1195,Z5289,Z1195,Z1195⟩,⟨(R Z2162 u46 46),(R (R Z5692 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2940 57),Z7167,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,Z4892,Z654,Z654⟩,⟨(R u28 Z1397 28),Z5403,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2289 u100 100),Z5826,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u119 Z3257 119),Z7464,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3583,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z912,Z5095,Z912,Z912⟩,⟨Z1758,Z5573,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6755,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3786,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1054,(R (R Z5222 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2761 119),Z6955,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4787 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1234 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2206,Z5709,Z2206,Z2206⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7227,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4933,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,(R (R Z5438 u32 32) u96 96),Z1464,Z1464⟩,⟨(R (R Z2342 u110 110) u125 125),Z5857,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,Z7561,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3642,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z950,(R (R Z5124 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2586,Z6815,Z2586,Z2586⟩⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,⟨Z1088,(R (R Z5245 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R (R Z5660 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u119 Z2855 119),Z7023,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z574,(R (R Z4828 u32 32) u96 96),Z574,Z574⟩,⟨Z1282,(R (R Z5349 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2232,Z5756,Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z7294,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4982 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5458,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2423,Z6155,Z2423,Z2423⟩,⟨Z3425,Z7656,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3696,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z976,Z5144,Z976,Z976⟩,⟨Z1914,(R (R Z5610 u32 32) u96 96),Z1914,Z1914⟩,⟨(R u119 Z2651 119),(R Z6881 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z479,Z3874,Z479,Z479⟩,⟨(R u7 Z1135 7),Z5267,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z5676 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u119 Z2875 119),Z7092,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z602,(R (R Z4845 u36 36) u100 100),Z602,Z602⟩,⟨Z1358,Z5372,Z1358,Z1358⟩,⟨Z2252,Z5799,Z2252,Z2252⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7388,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,(R (R Z5517 u32 32) u96 96),Z1597,Z1597⟩,⟨(R Z2452 u79 79),Z6457,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3470,Z7773,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41900 ok41900)
