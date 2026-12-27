import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8191075026037589147668) (lf 90117) (lf 90117)) (lf 1107989974287311026) (lf 15504007331) (lf 119856968712256)) (node (node (lf 647185) (lf 936857580050448454) (lf 647185) (lf 647185)) (lf 125907840311491) (lf 135255098540210) (lf 9150404810258172526636)) (node (lf 10805813397) (lf 119860459299010) (lf 3326231) (lf 1117004865827602496)) (node (lf 101166882259080) (lf 122060220809414) (lf 3178841) (lf 136347898544234))) (node (node (node (lf 1597603) (lf 8191246162823429537812) (lf 1597603) (lf 1597603)) (lf 12416622745) (lf 61029942616103) (lf 963882480644571212)) (node (lf 1812111379) (lf 98531217821732469624815622) (lf 8121032793) (lf 9150422829054728552500)) (node (lf 123156108116120) (lf 13758931085) (lf 3326247) (lf 1117018059967332416)) (node (lf 792728653582860428) (lf 12691900403601495457864) (lf 3178857) (lf 7674728314962298044424))) (node (node (node (lf 11074183301) (lf 7305739403486046912544) (lf 11074183301) (lf 11074183301)) (lf 69823216672815) (lf 13282160193960349040712) (lf 117657945751638)) (node (lf 7822230218758660702340) (lf 48933703852103) (lf 991329) (lf 1035926878798266420)) (node (lf 15369281699) (lf 101553901350691461298454544) (lf 3473723) (lf 9150548940839411433544)) (node (lf 11216124826914795126800) (lf 1745101) (lf 3383707) (lf 6493920523659648335884))) (node (node (node (lf 106507) (lf 8781478932684030279718) (lf 106507) (lf 106507)) (lf 14161584323) (lf 132507191877809) (lf 9150404801462079504412)) (node (lf 50031738724379) (lf 114912455614661) (lf 3326221) (lf 9150566945342316298294)) (node (lf 15503515811) (lf 1744981) (lf 3342663) (lf 1008922873220038740)) (node (lf 6863008549520194945170) (lf 53332690018337) (lf 918833290231250996) (lf 7010591487311040937996)))) (node (node (node (node (lf 155659) (lf 7010591491709087449108) (lf 155659) (lf 155659)) (lf 35737953558581) (lf 1603338648727339076) (lf 131951596798016)) (node (node (lf 9961593105863934033926) (lf 114356189331536) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 125908377215173) (lf 8121147447) (lf 94566456229932)) (node (lf 1564833) (lf 44535388921869) (lf 3440925) (lf 1026937269984591936)) (node (lf 102266125508770) (lf 1108007568553951430) (lf 3473755) (lf 5903588682303826657288))) (node (node (node (lf 2483101701) (lf 936830092259754004) (lf 2483101701) (lf 2483101701)) (lf 1531963) (lf 135805726941383) (lf 112160387612748)) (node (lf 14161191059) (lf 127008023060679) (lf 13872496543862660726840) (lf 981883680853590068)) (node (lf 2886000675) (lf 6376005711) (lf 3244337) (lf 136347495776320)) (node (lf 3288719399) (lf 52232909840411) (lf 3457387) (lf 891787498916200456))) (node (node (node (lf 188423) (lf 8191237162221244547104) (lf 188423) (lf 188423)) (lf 12819316918) (lf 1630363545429098570) (lf 119856969007194)) (node (lf 1252047976952643590) (lf 48933166964745) (lf 3187075) (lf 900819985864589366)) (node (lf 15369347237) (lf 132506252353737) (lf 3350935) (lf 1008916276150272072)) (node (lf 16107577516) (lf 53332690034775) (lf 963856092365504540) (lf 7305577262904345001996))) (node (node (node (lf 1155085) (lf 7674701319752812838968) (lf 1155085) (lf 1155085)) (lf 15235342531) (lf 974931) (lf 8265042150715703230492)) (node (lf 981886983818403986) (lf 114362699792580) (lf 3260687) (lf 100064014712886)) (node (lf 12416508069) (lf 1531270608053633044) (lf 3440973) (lf 1080980467258097748)) (node (lf 1387137825643986964) (lf 15101321425) (lf 98966248079412) (lf 7305793435686459179020)))) (node (node (node (node (lf 548883) (lf 8191183112428646236180) (lf 548883) (lf 548883)) (lf 1405158271937331252) (lf 125909316706469) (lf 954873082366558280)) (node (lf 2214731785) (lf 8412670170696942895236) (lf 7986667575) (lf 9150548925446248644652)) (node (lf 1827007) (lf 1495237412451287052) (lf 3211553) (lf 116556688949312)) (node (lf 12483649698) (lf 53332287348809) (lf 3342687) (lf 7453151213295266594824))) (node (node (node (lf 4630683653) (lf 999880488116797460) (lf 4630683653) (lf 4630683653)) (lf 104466155454634) (lf 1071983720075411622) (lf 1035944472729141332)) (node (lf 10182981046450943836164) (lf 1035945575462789314) (lf 16712122552) (lf 8265042163909842763828)) (node (lf 12013854883) (lf 7449731147) (lf 3391797) (lf 136347898544192)) (node (lf 4228243499) (lf 122610245001371) (lf 3424627) (lf 74773770731528))) (node (node (node (lf 1188959098322862084) (lf 7010591501604692099110) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737953509409) (lf 69826438324327) (lf 126454038610022)) (node (lf 88520954912905) (lf 44535120437257) (lf 3178761) (lf 981884780365217846)) (node (lf 125906229436549) (lf 131956429430984) (lf 3227973) (lf 9150539935839179931724)) (node (lf 12550840499) (lf 69825364451415) (lf 85772108546076) (lf 8191020978444014092300))) (node (node (node (lf 81000834017446539126980612) (lf 891820484265033796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 46734412161093) (lf 679987) (lf 9150539909450900865052)) (node (lf 15944730714125) (lf 114362699792520) (lf 3195157) (lf 9150485882748046737466)) (node (lf 12416508041) (lf 1761367) (lf 3244369) (lf 1026938371241181270)) (node (lf 828761849185206420) (lf 1859683) (lf 1116992773347541046) (lf 828743699054903316)))) (node (node (node (node (lf 1335429) (lf 882786896731209748) (lf 1335429) (lf 1335429)) (lf 136901614297269) (lf 125909249589412) (lf 1035937875659374664)) (node (lf 5436088337) (lf 56630687899719) (lf 16577781975) (lf 7822239241346715402292)) (node (lf 1297089471455658000) (lf 112713566560397) (lf 3162407) (lf 119855223881792)) (node (lf 97318390292645) (lf 66526963769429) (lf 3424613) (lf 6789149491433807593480))) (node (node (node (lf 13221568645) (lf 6789149501329412243482) (lf 13221568645) (lf 13221568645)) (lf 69823350956091) (lf 57731273498697) (lf 1008923974476496982)) (node (lf 99516071190661) (lf 44535120453701) (lf 1040497) (lf 9150548929844295155764)) (node (lf 1351717) (lf 1712209) (lf 3522869) (lf 8265096218100487585864)) (node (lf 7449600047) (lf 1794205) (lf 3449251) (lf 5903624713299868942348))) (node (node (node (lf 1188989885118226438) (lf 7674674288259443916838) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 5033730115) (lf 1974385) (lf 136349643423864)) (node (lf 101165808427156) (lf 57730333810761) (lf 3293449) (lf 9150503894947532996662)) (node (lf 10847144912192639614982) (lf 14430150867) (lf 3211591) (lf 8265105231896812109908)) (node (lf 12282388643) (lf 15101321431) (lf 94568201568300) (lf 7305631306099873546252))) (node (node (node (lf 112161729912964) (lf 936856481612562500) (lf 112161729912964) (lf 112161729912964)) (lf 97926090784102505085681668) (lf 2023603) (lf 1026906485403975708)) (node (lf 88521223397525) (lf 99739700883462732043010058) (lf 3211543) (lf 963880277192015936)) (node (lf 12416589961) (lf 52232641372183) (lf 3424597) (lf 1117012562812010586)) (node (lf 34638441930775) (lf 15504023779) (lf 109961363914816) (lf 7305604288900155785236))))) (node (node (node (node (node (lf 155653) (lf 6789140490831622602772) (lf 155653) (lf 155653)) (lf 1107986675685277862) (lf 1035953273856082082) (lf 123155503644736)) (node (node (lf 385035) (lf 936857581124190278) (lf 385035) (lf 385035)) (lf 125908377182403) (lf 8523817079) (lf 819749698637578284)) (node (lf 10805813389) (lf 14631395522) (lf 3162395) (lf 112158642372672)) (node (lf 1400875) (lf 135254830145746) (lf 3277145) (lf 1117024657439916144))) (node (node (node (lf 106663500726404) (lf 891794097059708948) (lf 106663500726404) (lf 106663500726404)) (lf 16711622837) (lf 57731273252903) (lf 1008918476918358092)) (node (lf 1812127763) (lf 98531217821735768226848774) (lf 8121032761) (lf 918833285130879028)) (node (lf 1335331) (lf 936861435992506508) (lf 3195179) (lf 125352782102592)) (node (lf 96768634470540) (lf 12691900407449987498056) (lf 3342697) (lf 882780299661443080))) (node (node (node (lf 13221666949) (lf 828750299346173984) (lf 13221666949) (lf 13221666949)) (lf 11732417495893935570990) (lf 13282196222757368004680) (lf 1008926173499752538)) (node (lf 7822230220957683957892) (lf 57729796874311) (lf 991297) (lf 98964503085108)) (node (lf 125906229436579) (lf 123709085556937) (lf 3162431) (lf 963880279876485192)) (node (lf 11216124835161333678096) (lf 1745053) (lf 810733705034629148) (lf 6789068428839538032652))) (node (node (node (lf 221195) (lf 828755795830571050) (lf 221195) (lf 221195)) (lf 15235326147) (lf 16175186128) (lf 819740902544556060)) (node (lf 10404224881745549475850) (lf 110514274869385) (lf 3162383) (lf 9150611981338590085174)) (node (lf 15503646887) (lf 48933972254741) (lf 3162443) (lf 9150611997831264501844)) (node (lf 1482805) (lf 53332689952801) (lf 963869286505037876) (lf 7305739392490930634764)))) (node (node (node (node (lf 286731) (lf 7305739396888977145876) (lf 286731) (lf 286731)) (lf 66524279136309) (lf 1603338648727339044) (lf 136349643374656)) (node (lf 1140957193) (lf 125907571875973) (lf 8523800663) (lf 9150485875051465343020)) (node (lf 1826977) (lf 42336231399437) (lf 3490077) (lf 1035944469373550656)) (node (lf 11544125602) (lf 53332287348821) (lf 3211615) (lf 5682263782215928414216))) (node (node (node (lf 4630585349) (lf 8191291198819703324692) (lf 4630585349) (lf 4630585349)) (lf 1414164371814629418) (lf 131407143297191) (lf 963886878691082324)) (node (lf 12013756563) (lf 127008023044291) (lf 2040054) (lf 98963160563764)) (node (lf 11208532131) (lf 7449747535) (lf 3260721) (lf 8456585280)) (node (lf 4228259887) (lf 1558297154224275530) (lf 3285391) (lf 891787499989942280))) (node (node (node (lf 319495) (lf 6789149506826970382372) (lf 319495) (lf 319495)) (lf 35738356228145) (lf 1630363545429098538) (lf 1117015863091724384)) (node (lf 10256777044238822162438) (lf 57729259986953) (lf 3252619) (lf 918834384642506806)) (node (lf 12148056197) (lf 123159329734856) (lf 3547567) (lf 9150611991234194735176)) (node (lf 3691421747) (lf 69825498701915) (lf 1008892088639291420) (lf 7453151215494289850380))) (node (node (node (lf 42334217805837) (lf 855785090176237624) (lf 42334217805837) (lf 42334217805837)) (lf 14161633475) (lf 974899) (lf 9150485866255372320796)) (node (lf 1286173) (lf 936859236700815496) (lf 3293455) (lf 1116992771602710582)) (node (lf 11208532105) (lf 1531272257522401300) (lf 3457357) (lf 1117009264277127252)) (node (lf 1387139475112755220) (lf 123710025113761) (lf 837769596450062390) (lf 7453367388276404027404)))) (node (node (node (node (lf 548899) (lf 828743702276407316) (lf 548899) (lf 548899)) (lf 1405189058732695606) (lf 15369781444) (lf 963880281621315656)) (node (lf 3288473609) (lf 8412670172895966150788) (lf 16712130791) (lf 9150620983040286703660)) (node (lf 122058542678170) (lf 114912724082885) (lf 3244321) (lf 1117010363385823296)) (node (lf 1417261) (lf 66526963769431) (lf 3514795) (lf 909801896485765128))) (node (node (node (lf 9463472261) (lf 828753594659684374) (lf 9463472261) (lf 9463472261)) (lf 104466155454618) (lf 1108012517094375590) (lf 1117009266021957716)) (node (lf 86321931657363) (lf 126458200129735) (lf 2039992) (lf 9150485879449511854132)) (node (lf 15235080355) (lf 6375989319) (lf 3424565) (lf 8265060189303468556360)) (node (lf 7449468971) (lf 1843419) (lf 3506547) (lf 999873891047030792))) (node (node (node (lf 9740205138888510980100) (lf 7231952430489609371686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4362543137) (lf 1966319) (lf 126454038773862)) (node (lf 101715631349897) (lf 57730333745221) (lf 3211529) (lf 1116992771199598646)) (node (lf 8412526040113556504708) (lf 5839167571) (lf 3260741) (lf 9150566957436944203852)) (node (lf 12148170915) (lf 12913153249393756520526) (lf 94568201060396) (lf 666609717644263436))) (node (node (node (lf 112711552966797) (lf 891820485338775620) (lf 112711552966797) (lf 112711552966797)) (lf 55530505183301) (lf 1666396739890462770) (lf 9150548916650155622428)) (node (lf 18143888187405) (lf 114362699776136) (lf 3227925) (lf 9150539925943575281722)) (node (lf 12416589989) (lf 52232775721031) (lf 3260753) (lf 9150621006130030886998)) (node (lf 101167217803412) (lf 6913040483) (lf 100065759707190) (lf 891794094777614356)))) (node (node (node (node (lf 1597573) (lf 882786897804951572) (lf 1597573) (lf 1597573)) (lf 12416639129) (lf 15369535652) (lf 109961364193352)) (node (lf 5436219409) (lf 56630687883331) (lf 16577781943) (lf 7896026217641687826484)) (node (lf 1297089473536073744) (lf 13758980237) (lf 3227943) (lf 1026943867054456896)) (node (lf 97318390292621) (lf 66526426865737) (lf 3457381) (lf 7453232278088559411208))) (node (node (node (lf 10000375941) (lf 7305739400187512029210) (lf 10000375941) (lf 10000375941)) (lf 35738356211759) (lf 66528037642343) (lf 1035945572240769110)) (node (lf 117110136316053) (lf 48933166964805) (lf 1040481) (lf 9150566944242804670516)) (node (lf 55528894341157) (lf 53331750412361) (lf 3277113) (lf 9150539933640156676168)) (node (lf 1450033) (lf 1843413) (lf 3187075) (lf 6051198665889813790732))) (node (node (node (lf 10268778629) (lf 828753596807315494) (lf 10268778629) (lf 10268778629)) (lf 5033746499) (lf 62129856913489) (lf 774704906270769180)) (node (lf 101165338624136) (lf 48933703852041) (lf 3326217) (lf 918834387998048310)) (node (lf 10847144912193109417990) (lf 14698602707) (lf 3227975) (lf 9150548947436481200212)) (node (lf 12282388627) (lf 123160269373654) (lf 819754098428919860) (lf 7231862344203410636812))) (node (node (node (lf 112161730035853) (lf 999906875724726340) (lf 112161730035853) (lf 112161730035853)) (lf 97926681079912863791333380) (lf 1859795) (lf 1116978477548781596)) (node (lf 88521223397517) (lf 119860459299010) (lf 3227927) (lf 1008916274136809536)) (node (lf 101166882275492) (lf 122609976631495) (lf 3473749) (lf 1117015861346893920)) (node (lf 31339772698647) (lf 15369789635) (lf 112160387203136) (lf 7305631310497920057364))))) (node (node (node (node (node (lf 286725) (lf 6789149498030877360148) (lf 286725) (lf 286725)) (lf 1107989974287311014) (lf 1876069) (lf 125354526933056)) (node (node (lf 385031) (lf 108858631192646) (lf 385031) (lf 385031)) (lf 117111747322053) (lf 8121147495) (lf 954857684640202796)) (node (lf 10537312397) (lf 1679437) (lf 3195163) (lf 963886874261880896)) (node (lf 58827831877675) (lf 135254360342726) (lf 3342681) (lf 5460866824533992112136))) (node (node (node (lf 872488965) (lf 7674755343157132083220) (lf 872488965) (lf 872488965)) (lf 16711622809) (lf 131407143526599) (lf 1035940074682630220)) (node (lf 10403094675) (lf 118210990497987) (lf 8120901689) (lf 954862082686713908)) (node (lf 2617548835) (lf 5436465227) (lf 3457325) (lf 1117019159478976576)) (node (lf 96768634421388) (lf 12691900407449987481672) (lf 3359083) (lf 882780300735184904))) (node (node (node (lf 13221798021) (lf 7674728328156437577760) (lf 13221798021) (lf 13221798021)) (lf 11732696719620923899950) (lf 13282196226605860044872) (lf 1035947771264024666)) (node (lf 7822230220957885309060) (lf 44535120453641) (lf 925761) (lf 1116991672091082804)) (node (lf 12148121765) (lf 132505178579145) (lf 3277119) (lf 9150566955237920948296)) (node (lf 11216124835161333661712) (lf 1679517) (lf 85772108038172) (lf 7010429357724455305228))) (node (node (node (lf 352267) (lf 7231979454286396899370) (lf 352267) (lf 352267)) (lf 13624729795) (lf 16175186096) (lf 1116978477548437532)) (node (lf 10404368996933625331722) (lf 114912455614601) (lf 3211535) (lf 1026920779055136822)) (node (lf 126456052375714) (lf 1531272257522516036) (lf 3195211) (lf 9150621005030519259220)) (node (lf 1387139475112869924) (lf 53332287299617) (lf 1035926880543096884) (lf 828739304229896204)))) (node (node (node (node (lf 548875) (lf 7453313349478921994260) (lf 548875) (lf 548875)) (lf 66524816023607) (lf 1603336999258325028) (lf 10201579584)) (node (lf 2214731789) (lf 8412670172896167502018) (lf 7986798679) (lf 9150539918246993887276)) (node (lf 1564827) (lf 44535388872717) (lf 3522845) (lf 1080980466318344256)) (node (lf 12483657899) (lf 48934106603593) (lf 3277151) (lf 5903624711100845686792))) (node (node (node (lf 1409392645) (lf 999880487445659668) (lf 1409392645) (lf 1409392645)) (lf 105015911276715) (lf 135805189808295) (lf 1008922874964869204)) (node (lf 1220629) (lf 117661167575234) (lf 16712122552) (lf 1116991671687970868)) (node (lf 11476967587) (lf 5302214727) (lf 3309873) (lf 1117024657037197376)) (node (lf 7449485359) (lf 1558295504352788506) (lf 3482023) (lf 936823495189987336))) (node (node (node (lf 581639) (lf 6789167522324991524902) (lf 581639) (lf 581639)) (lf 35738356228129) (lf 1630361895557480490) (lf 123155503890528)) (node (lf 1252047979033059334) (lf 48933703852101) (lf 3260675) (lf 954863182198341686)) (node (lf 15369412773) (lf 131955422757064) (lf 3178821) (lf 1117002666804592712)) (node (lf 3959857203) (lf 69825498701911) (lf 1035913686403563548) (lf 7674512144379207122956))) (node (node (node (lf 80999653353768227677749252) (lf 8191210153817619808312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 15235375299) (lf 811091) (lf 9150503880653881835548)) (node (lf 18143888236565) (lf 936859236700815496) (lf 3326223) (lf 1116994970222854202)) (node (lf 12416589991) (lf 14295802005) (lf 3490125) (lf 9150566962934502342742)) (node (lf 101167217918116) (lf 15101206689) (lf 100065759199286) (lf 891789699013197836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7453367392674450538516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416639157) (lf 15369781412) (lf 981894680130830408)) (node (lf 5435957257) (lf 8412670172896167501956) (lf 16712130775) (lf 1116987274044571692)) (node (lf 1318945) (lf 14027432139) (lf 3277089) (lf 117656200593472)) (node (lf 26941055131685) (lf 66526426882121) (lf 3375461) (lf 74773770190856))) (node (node (node (lf 10000343173) (lf 108858631045142) (lf 10000343173) (lf 10000343173)) (lf 102816283967642) (lf 1108016365720617126) (lf 116558434123860)) (node (lf 99516071190675) (lf 126458200121538) (lf 69826438225983) (lf 9150503893848021368884)) (node (lf 12013887651) (lf 7449731143) (lf 3473717) (lf 9150503904843137646664)) (node (lf 4228243495) (lf 1794261) (lf 3252619) (lf 666609712141336588))) (node (node (node (lf 9740205138888510980100) (lf 7305739406784581795878) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1597507) (lf 16108085478) (lf 136349643374698)) (node (lf 828750302635262088) (lf 48933166948361) (lf 3227913) (lf 100064014368822)) (node (lf 10846928735012479320070) (lf 6107603027) (lf 3342661) (lf 9150611993433217990732)) (node (lf 12148170899) (lf 12913288357932668993614) (lf 954857689203769388) (lf 8781316788803793485836))) (node (node (node (lf 94568470126724) (lf 936856480538820676) (lf 94568470126724) (lf 94568470126724)) (lf 55531042054213) (lf 2023651) (lf 9150566931048665137180)) (node (lf 10477894764999764770828) (lf 50033081294923) (lf 3326229) (lf 1116994970625966138)) (node (lf 11879620745) (lf 52232775720983) (lf 3342673) (lf 1117010363788755030)) (node (lf 1499191) (lf 7181475939) (lf 102264782454842) (lf 81370839957524)))) (node (node (node (node (lf 1335443) (lf 7453376399873705295892) (lf 1335443) (lf 1335443)) (lf 16711622839) (lf 1892455) (lf 1117002668952191048)) (node (lf 1204243) (lf 98530627489893313900199942) (lf 16577650871) (lf 8043600170231632674868)) (node (lf 15100813465) (lf 114912724033677) (lf 3260711) (lf 1117015860944044096)) (node (lf 97318390243469) (lf 66526963769417) (lf 3506533) (lf 7010591485112017682440))) (node (node (node (lf 11074117765) (lf 828747000811290650) (lf 11074117765) (lf 11074117765)) (lf 69823350956087) (lf 66527500755017) (lf 117657945587798)) (node (lf 7822122132367603810436) (lf 57729259987013) (lf 1040449) (lf 1026919679543509044)) (node (lf 11611185315) (lf 101553310987325458780586000) (lf 3309881) (lf 954873080621727816)) (node (lf 11215908654132681342992) (lf 1843405) (lf 3219847) (lf 6124985642184786214924))) (node (node (node (lf 13490135177) (lf 8191183122324250886182) (lf 13490135177) (lf 13490135177)) (lf 13356277955) (lf 62129856913457) (lf 9150395794262824747036)) (node (lf 101165808427144) (lf 57729796874249) (lf 3195149) (lf 9150539923744552026166)) (node (lf 88859811120685952352403462) (lf 14430134467) (lf 3260743) (lf 963886876946251860)) (node (lf 12550824099) (lf 1843297) (lf 98966247571508) (lf 6789149493632830849036))) (node (node (node (lf 918828892453707908) (lf 107759119564868) (lf 918828892453707908) (lf 918828892453707908)) (lf 97926681115941660810297348) (lf 1859763) (lf 85770363551772)) (node (lf 86322065875085) (lf 13691871426) (lf 3277079) (lf 1117002666804314176)) (node (lf 101166211170440) (lf 135804653068487) (lf 3490133) (lf 1117018060370149476)) (node (lf 34638307581975) (lf 15369789603) (lf 116558433779776) (lf 7674566191972782178324))))) (node (node (node (node (node (lf 548869) (lf 6789194534027151147028) (lf 548869) (lf 548869)) (lf 1515577) (lf 57731139018789) (lf 126454038577216)) (node (node (lf 647215) (lf 999907975907491910) (lf 647215) (lf 647215)) (lf 125907840344261) (lf 8121147479) (lf 1116987273641459756)) (node (lf 1319067) (lf 44535388921925) (lf 3244315) (lf 1008922871206674496)) (node (lf 90068884478223274941366282) (lf 135254830145734) (lf 3359067) (lf 5682227753418909384712))) (node (node (node (lf 1409359877) (lf 909808495569223700) (lf 1409359877) (lf 1409359877)) (lf 1116994424628740248) (lf 127008828350631) (lf 1117004867975446604)) (node (lf 12013707411) (lf 127007083520195) (lf 66527500640313) (lf 963869282075672628)) (node (lf 2885984291) (lf 5436465223) (lf 3178801) (lf 126452293746752)) (node (lf 3288719403) (lf 1794139) (lf 3441003) (lf 7674737322161552801800))) (node (node (node (lf 73735) (lf 882793493800976416) (lf 73735) (lf 73735)) (lf 12819325111) (lf 61030076604459) (lf 1117012564556841050)) (node (lf 1252030384766599174) (lf 57730333745223) (lf 794689) (lf 9150422830154240180278)) (node (lf 11611185285) (lf 132506252353741) (lf 3309887) (lf 9150593976835685220424)) (node (lf 16174686381) (lf 1826911) (lf 900805697582202908) (lf 7231790286609372577804))) (node (node (node (lf 614411) (lf 7453367404769078444074) (lf 614411) (lf 614411)) (lf 14161600707) (lf 16174940336) (lf 85770363207708)) (node (lf 10404369013426299748362) (lf 114912455598217) (lf 3244303) (lf 9150620988537844842550)) (node (lf 11879637157) (lf 1531272257522515988) (lf 3375437) (lf 1117009263874359380)) (node (lf 1387139475112869908) (lf 6510288929) (lf 1116991673835913268) (lf 7231979437793722482700)))) (node (node (node (node (lf 286739) (lf 828743701202665492) (lf 286739) (lf 286739)) (lf 66524816023605) (lf 1603338648727093284) (lf 918844285347528776)) (node (lf 5435957261) (lf 7822338331541218279556) (lf 7986798647) (lf 954857687458938924)) (node (lf 1826971) (lf 1495239061920104516) (lf 3178785) (lf 1117009263874179136)) (node (lf 102266125508770) (lf 66526426882133) (lf 3318163) (lf 6789068426640514777096))) (node (node (node (lf 4630618117) (lf 81370840498196) (lf 4630618117) (lf 4630618117)) (lf 105015911211163) (lf 1108016365720846502) (lf 1026937273474383956)) (node (lf 46732801187861) (lf 126457260597442) (lf 16712122552) (lf 98964502741044)) (node (lf 11476983971) (lf 6375989323) (lf 3375413) (lf 131949851967552)) (node (lf 3154468903) (lf 122610245066955) (lf 3359091) (lf 936823496263729160))) (node (node (node (lf 1122313) (lf 6789194543922755797030) (lf 1122313) (lf 1122313)) (lf 35738356162593) (lf 1957999) (lf 125354527146084)) (node (lf 10256777044238822162438) (lf 57729796874309) (lf 3318163) (lf 963870381587300406)) (node (lf 15369281669) (lf 131956429430988) (lf 3195205) (lf 1117002667207360584)) (node (lf 12282405043) (lf 52232909938767) (lf 1116978479696379932) (lf 666609716570521612))) (node (node (node (lf 81000833945388945089052676) (lf 7674737355146901635140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1613893) (lf 811059) (lf 918820094346887196)) (node (lf 18143888236557) (lf 110514207752328) (lf 3178773) (lf 102263037624378)) (node (lf 11879637129) (lf 117112082825364) (lf 3178833) (lf 9150593984532266614870)) (node (lf 101167217918100) (lf 123709957996704) (lf 900819991233364022) (lf 909804097522712588)))) (node (node (node (node (lf 1204357) (lf 7674728321559367811092) (lf 1204357) (lf 1204357)) (lf 101717107974297) (lf 125909249589412) (lf 1008916277895102536)) (node (lf 3288604689) (lf 1630279) (lf 16712130743) (lf 7527091336166825705524)) (node (lf 1297071879269613584) (lf 114912724082829) (lf 3326241) (lf 1117012562409111616)) (node (lf 1351104630041640972) (lf 53332287332425) (lf 3391845) (lf 5903651732698609958920))) (node (node (node (lf 11074084997) (lf 7305631313796454940698) (lf 11074084997) (lf 11074084997)) (lf 35738356244535) (lf 66527500755045) (lf 981902376712224854)) (node (lf 117108525703317) (lf 1646665) (lf 1040505) (lf 9150539922645040398388)) (node (lf 15235113123) (lf 7449862223) (lf 3506485) (lf 7896161336625625464904)) (node (lf 7449468967) (lf 1794253) (lf 3408249) (lf 5682263784414951669772))) (node (node (node (lf 1188989884648439812) (lf 7453313359374526644262) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4765294659) (lf 1958118) (lf 131951596912752)) (node (lf 87971199090824) (lf 57729259970569) (lf 3260681) (lf 9150485880549023481910)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 3162439) (lf 1117004866230616140)) (node (lf 12550856883) (lf 123710025195735) (lf 1116987275789402156) (lf 7305604284502109274124))) (node (node (node (lf 112160656171140) (lf 8191291225207982391364) (lf 112160656171140) (lf 112160656171140)) (lf 55531042086981) (lf 2023635) (lf 9150611967044938924060)) (node (lf 1279039888305586188) (lf 58829979623499) (lf 3162391) (lf 954873077803057216)) (node (lf 12416491657) (lf 48934106488855) (lf 3391829) (lf 9150612001129799385178)) (node (lf 34638441930791) (lf 7181492323) (lf 102264782962746) (lf 6789095454835348815892)))) (node (node (node (node (lf 1597587) (lf 891794095985967124) (lf 1597587) (lf 1597587)) (lf 136901614297241) (lf 61029942616135) (lf 109961364357192)) (node (lf 1543675923) (lf 98531217785703672605851654) (lf 2039929) (lf 819754096684089396)) (node (lf 123705863938201) (lf 14027432077) (lf 3309863) (lf 123153758814272)) (node (lf 96768634470564) (lf 12691792317210438565960) (lf 3539301) (lf 7305793433487435923464))) (node (node (node (lf 13221601413) (lf 6789149504627947126816) (lf 13221601413) (lf 13221601413)) (lf 69823216705591) (lf 66527500738633) (lf 1117010365533585494)) (node (lf 7822230220957885309074) (lf 40136939708425) (lf 991345) (lf 9150620987438333214772)) (node (lf 12148056227) (lf 101553901350691461298487312) (lf 3440955) (lf 8265105225299742343240)) (node (lf 11216124835161333678124) (lf 1843357) (lf 3416479) (lf 6272559594774731063308))) (node (node (node (lf 109961364447364) (lf 828753597881057318) (lf 109961364447364) (lf 109961364447364)) (lf 13624713411) (lf 62129454063665) (lf 819740898383806492)) (node (lf 1269787) (lf 57730333745161) (lf 3244301) (lf 9150548930943806783542)) (node (lf 12282290339) (lf 14430134419) (lf 3293511) (lf 9150593983432754987092)) (node (lf 12550824083) (lf 53332690018385) (lf 900818891721736244) (lf 7305676342096147333132))) (node (node (node (lf 385041) (lf 909835983359918150) (lf 385041) (lf 385041)) (lf 125907571876035) (lf 1728691) (lf 1116978477951549468)) (node (lf 88521223348365) (lf 14631403723) (lf 3293463) (lf 109959619084352)) (node (lf 101166882275464) (lf 1108007568553951430) (lf 3539285) (lf 1117019159881777254)) (node (lf 855785096552530086) (lf 15504007363) (lf 117657945423936) (lf 720657310145576980))))))
set_option maxRecDepth 524288 in
private def p15881 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f1a4b8c5790b4d251e4a3829c92df0e8c2c284da92db0ea417c496b885605922dec0310b7913c616a836309e2014a47dc09f01461eda278c4f10161156e024855a81c7038c47d80c892d30cd420f829e91bb2374066422f845e062210cc497043212b24b3c3f30815031624b84ac817f031400b80be92cb099415749638b26169a2b3c1e908de103214ac56706210a36146801b0529258625584750829257e29c81e486df0d641b7495d8af20d924adc1cf03e1256624e82008b23017417945678b22159a4abc49d070525561fe83fb0045254e2b5858892a30fd4226455f8096157c47188c70996002c0ab494f80ce0cc42b1494d807e01da4a5c4dd0ab101b6079806c929300ac04982d700a5251e2b28052928b00cc03b494383f2031a4a0c375019510a600f80a701520ad4212c4250852120249fc26904ce120247bc1fd11ee13f40aa48e191c2056249ec1cf03d924ee029893991f201ba49bc4f711a124d61f2833c9267095c14e4931808a0a3a497c11900de1374288492d83f62492470c8e1054524ae27984de92530b9c1a5492780b2242419e491385b60f9402c88e9023116c626a84f309f616c4029490f839a08aa47ec30d00dd23d61f28118802b03244518014820b041418f807691cf097414748cf87c20dd408c88f50191231627b84ee91570de406545c18ac623422dec363016116ee12e82b48b73133429745b5868a119a2d9c25d052116c6058838d0191098613182610901081602888cd124907fe0ff8479040916be25382128b5b012c46245ab812a244a2d4c329119d16960d588fc80e306d4487406180c201c20c3c2db11550146023805080af011c02b4053808e014a071c06301c50556025815480cb01940c340e580c60392073c06301cd0a8602682a0853f013414f406d80c201b214ec04d05390a8e02682a282b3012c0ac415d809605720adc04b02b5032602480c88197012406540cd8092033217cc06705f101be030806e8b3316e42d845938b721662279c5b509e5158e2dd88e68a9716ec2b145398a9614e2286c54b0a1915f62c9857c8adb164c2b6450b8b26142a2d1c5ad0b5115ae2d6856a8b3716b42cd44cd8b8213322c8c5c10b4915262a485a28b1f15242c845858a9216122bac5490ae915562a485548a7b163c29e458d8b5616322c1c5ab0b0514ee2d5853a8a2b16ac28a454f8b7a153a239c5b308e513362d78472802b133400a49258146031e02480c6920b00fc48244af892a12ba491c4930955248613282ac8a4b16b4292491f892a12aa48ec1ab012e093c0de48f7809607f447b491b91be151e2c785468a0716ec2814919803e0a4a48bc4c50235114e22c8452912f00e444b41578096055a044c04b03fa022248ac04711a9045e127811691b70d2423345658aae1342296c8f502350226296808889c716f42b24055808e022427185bb09a2015400288c48ab7022446d80c889cf022427184e70b7616d4268855b00a6001c14e491385a20cf2488c34708cd243e031890e8a3f07f428f490f814607f40674071804a01c2276c4ed011124361b882ac9217011c064490989aa15c2264c2cb008e1322462c8c502ad24060238900920f13542944905863a01da481c25d055901660238058920300a402848ff883a115a478c04711e123f612781c2919f0f8c1a0451f808e237c2c7851f02aa003c00288ce91bf011c26c84ff11bd14b6296815a8a8b16ac2a248fb89f6141a2a8c5b50aa115862a4856089cb1394044438781120d041c384e291f3135426f48f78146031a47ac4fb0a2516fe2ba854909c101d60ce807489d713ac04445778b7e15da479c12d031d23c616b802b00a923be261878091db0c7403c44f189e216f426948eb89861a2228dc5b50a3523a628984d58b6a1352067c0490112236c06748c38e5212dc39548a7806a229a26ec5bd09b9070646181c091cf138c0444075807a01d2291c5bd0a452396172805e8a5b14b428d48d9806601d2265c4e70111132604484e309ce132426584d10ab6236402a48e38b6a156a470c51f0b1e157a46fc0510006031a46ec8db011113a6274808889f716d427d48db89f614b62da84e689d313a445180c6899f133c29648d9800e0a7a27bc5bb09ed235e02480290122235602888c18112230426848d384a206f228cc5bb0a3114162de85048aaf16ec2ab48d18a1e046227ec4fd0b561472467c0c700a2233627b85bb09a1232e28888c98b7a13c2463c4cf0a3d231628f8089099e13aa461c0890a4e23062dd84e2917f00ec03a413388ae1192098c13102661202298c5bf0a6122f60e781ee8b6316c423945098a1215e62dc85788b0f17042c345338a1216e42994403803a007c20148bb88ea12aa45cc38d116f0d4c1b248b5802e007c14748b3846a22c6096818a915f099417d48ad84ca0c0a3d3c7a70f5a0b0c3d447a791561ebc16387a68a8716ec2a148ab85b20b043d548a9855e126415648a781a2017a452c55d114716ac27e48a183a207b2258c4ab0926125415a4477892612c21c3c5bb0add0e061c384770701227e0a6841a912b097c44a489d85c2226e12e82ae91330b94157489785ce017a44ac31305f5224e17282ac82a30b941a8414382a2050c01145978b7e165a448c47f08ee086c447c16304050eb617b83ac911b10ac445c12f02c9) (q (ReplayFast.packedGroup 6 0xa9c21947a784ee277c3d345bf8b7e0cf24a9c38f0c711d663ac89749193258c3d3430f92a60c3a2dcc1cb0b7116660e584910b310f361e583cd0c6d22e609d8992905b1624224476f86d2258c235476185ee0c3a3afc13b13ed1d662c385948e7f09dc1b2873d92c6103a383c9f909650e461c886108d6f1adc30b46f786ba1202366c8c90ab11ade1c6863887230e4431544ad88f212b234cc271117118f62b5857a8be30d541d640198032008414745db841e1b321cec761073a1cf21cac707073a1bda1c9c5f10bb6177410685e684671adc352820d0d31077e119882d0726077a119c3950c7a08ca1cac7590ebe0e5439c463d871e0e6c39f4431855a10c22f8ca110be2182a119c747071a1dba0efc75b07221cea0eec23303ba077c01145f1841e08242f846218c7a0bdc3104a118416083c2f64417829e105a507c2ad086509b61368412846b062c11a486f85b20b4c163886e82830ff40a08414941b1c0c03586889417071c0d2476d86aa0d4c3b64509815e142238dc4c109861c6a504c74f09761d1a503c3bf0cfd28163be84bd0e41280e02e82f0940303c418849ff80d603da4b3c4c30d0a1c2438586cd027610dc0e5820b12cd27f61bc87d09307260c1b549fb89861c0a4efc9df0b3927e60b98466939b072c2dc89cc8d7f10e435f49f7839607924fac39b073219a24f9c1d70936080a4f8c34708c527be0e5820903c927b60e5820902760792145c311051610324f5c03d00f927a624f88ee92bf257c3d346c3893e230a355c6c3097a1aaa475c4b711d511461fb84510891279e035831093cb0d2423149e3815e19fe33f87ff89861ffa238c59d0b3e14e42be847103d1278601e807688e311c41b449df8afa0daa243c4870e2919fe33f84bd0cc91d5e38084bd0ead27760c089450349276e12f82fc92bb08d408682308e331c6425e84b70e2d1c6638c84c30ef123be47784bd12b923be38884c30ed5230e46184bd11dd275e4eb89d98982130c25b871e93af275c25e84c70ef5275e39884bb0e3927564ea882b898620aa4eac6c5097a1ab24e9c35d0045258e2be859c86ff11ec23a837e850f0a1c4ca41e78b6e14c42bb81e708e20d9a39bc0af0ba10e4e1c9839d0e6d1da61af8480858b0fd43b48984830f0b140c347ff896e199a3fec7fd0ffd1da64b1844c8e1b1da438884b90e191da625e84c50ed11d763ae84bd098e1d823aec70709761c42382c705097a1d724e8c2751171273e10384ac939b08244c645b5838e16d246ec04911b926f61cb83990cd514ce29981ea936726cc1b549bb8e22257625b870e90ef12dc3914849826a0642422c0a5018520b61cb839907161d02309c3970716184a414c3930c5520061a9895d0b4d1ffe3ff882907c620b23fec7fd07be0f94424836310011ff63fe887707c22112415c4b70d5d1ff61b1882b07c21ff2489c095122526a604a89a8933b06ac4ce487b809621ea4a3c0910231234e04b88d291ef06d447b492b814226ea15fc2bf125523f604788fc81c7028c071406d805a01b22d4c0990b51169604b85a485f30c9417c44e7805a26f2082c03b0209065e09d81968003139c000800d128d272e12b82a08faf010406147a784ee25d2162c2c50f4d061e16287af030e1ec2162c2c50fad272624e8202900f108c0ac851d11460332130c48104c21006200802285f3096418382f8900704ac0b2478f900e1e3c0ba8802870f06ac04d845f070d0d961aa8364938f0de406449c5862622544e1c3b5051d27060b98414937f024402849bd81e6023403749bb805a03c405849b9861601ba3c5c02d011a1e2a4dbc3d30b1e14024dac12502a926ce2bf853903d51e7e16382d30f3d24ae495887105be21ca495c2d505ae221215fc2bf05960b2443e4837827607ac4c7840e858b0b2416582c511111f663d582bb0f491ea63d487a3057a1ec23ebc7d705b60b7444247d791020b7c44147978aba238c45184cb001203223c6c3f90829147e23d8475070910d60da851e886310d423a84308f1703cc49547898f1220dc07887d88f1303cc07687d68f0f1e1c3c6878501de1e2a3c3c7870f1203c43cb478781e603b43c349b18276103a495c06f125602c213dc27b0a9e134a4a5c94b00dd087e24b821f0959259e4af8966935f089425949ad82ba13f406549ab87f210ca4d4c4d70aba0b1414e800700a5269e12b82bb0539269609281b702ad268e019805e8b87173c2e2820f0b85268618c899f84be0bea4cec24b0385266e05180ca89d7012427543b1876222ba4ccc12f031516262d185888a1301ac2844997856a0bba10ec497043a12b24c2c27508d70fd4204446988d211ac4c2499587f2104a145c56d0b3909fe13f828b0045142607b850906d1246600b891893270fd4205895f92be167a239c4730afa0d924c8c40b131f166c29a498d8396079a4c5c3f50815262617b83aa930f0bdc226498586ce260e0f385390afd23e62d1854091e3166c2044061804a014c47c8060826f23c446680c6826b04d409b84809303028c2ad497f85fa0edc181487b836a132a0f9c0b903e5212643d83df07ca212243dc87b07c6211a4bec19b00f125ee01b805e92f309d443e4783896e130c393472d92ee1e0c25c84bd0e591e0e3c184c50e6125de25f872f896e130c397497587ea10324b9c309060e) (ReplayFast.packedGroup 6 0x1f5421081b70f8e07dc3e782d3031205d40bb87c10f86033e25384450b4214645208157019e07043e241f78f8e1f4c3de842108ba1f040bc81750f861eec52a89a50a4215243e781bf85a6129c22141898f762954220412d82121f140da810b020e1ed43e881fd11f6057427f8547099e231c4da87bb02ee04b43e181750f82092c0ad8243083a08a422a818908b2064c0df415d92821f3a067c0970f7201fc0ad8157024a1eec0bb87c303ee002e08487c4801301240fe80090996033c28d800f02b90026004800b135913f60ae84fd13351ab63e181690f7515be28e88a3019a03240fe88fb021a1f122b2c1b7134a056c3dd81fb02ee1f0a1c3c5710ade13ec37a429f85960a7c2b280588683099444942a3822227f214dc3770f9d026e3568327009a1b1c006809b05460a6c08581090fa21f141ef83870f8205e41a087c30a02129c2c283a285471ab419385ad05451b1e356832701360a742d6c3770f69026e35683270aba238c451857106821f042d6809a868305e408581090f861f443e281070f6a23ec0fc88aa8137026c22f83408b5b0f7c11ac10b0fa108be08387b8845b0c4c4ed41c188ba108400581110fa20cdc0d4804b0b5a0704091812903261efc1178189045a08d2356c2c10f9d0df60f688bd008202f21bdc37b06fa04c21e8c5eb07a218322f5c5eb0be5182630486c68bf71c3c33280af0d5917462e8863487570d5c1d545e18c4e178410785fa92e725cc40b482594ca209418587cc94cb0c3418387ca92d3095c4b44a6386ee0332530c32707ca0b041a04a5f808a0a4a030c08b00c1297602180c294b70d04484805294b3004414e4737823a0fba2f5c5eb0bd9174639b85e8863f0c7c1a545c58b8a12f42e845f98c3e12f42fc4881859e220252bc06b015e03da1b3c353071e0d9a416c14d0f191fe60e3815287570bdc41683aa8f131e243fc4a558f76101c3e345a781de04622ccc35705ee16642d3844888d709dc2354a53823e19fa528c2090dad293e25b8714949b11bc0f24a4b8aae1602513c5651459288632c8a19897a182a4a5c5570a9918ae0478a2d0612252a2edc095144108ce2ed82330dba082438745e38436036a2e4c4bd0ee90f362f185c9015e18aa1d7c031144d0c0e1e68a190c9909ae13583af0605292601d807c948f052420a46a98d52008a483c90712012916019807894870d644ab498986ae262249ec215127929060fb8a3c947f12dc3064a3d836a056a51dc377088d09ee0158259061609ec3fdc08b00a513b604c84ec8ff31f243fd80ef0ff128e60148052946f028c064483181460392411c83106f2208a41ac2df059220d2483c907037928d61bb839e931b0b84481493580d6175a47ac5050a2114b629680c68d97069c0e146a38aaa138234bc09911e9030601a80c08abf099415a44418842269429085490881004e2af829f001a004c2d64433858224d21ffc3ff0d96083c34b43ff841a082c3514263815e26320f7c22104c502d60e98023016a07ba155c3ff055610ca44fc34905e5098e0a68141113e10540f88263008602d40114a3388fe11e41c1458b87a60394282858a91cf009c05080ed01220394473805294630dd422349a78666269a517c32706ee269a516c32d04b60a72515c0a101c924ee16a830b127528a61f0894689e3009c2784a2784ae0aec512c36304f1288e18b807700360bea144c289132926a619389a880db0234036480786ee201a274c04909d11e5e024879694430b4401580529303018c4c04347868e0bf250fc03500bd28760a281ec92c7010c147488f88ae118a20bc1db03b20fe44b1827f082e1b4a3d4c2bf0f511cc615783848da3126c44746a98da61c7234fc69f0daa082c357469d8d3a1aa410586d08d3b083c106869c8dd7126c0b18a0e8d8b1bac39882090d890a0e1fd82830825286e25b839691fb106c20a83fb051d1a7e106820f0d3d176e2ed823291db1c9c1fb872a840307fc0b3841508fa11d410048e78a0a134a3d5c35506d117ae11c85ea8f2b1e341fc81630f2a053c473439d897a0e723cac49b08651b1e363873087fb0ff420a46f7893a1bda3b4c4b709861832218c4990ed110be21784308f0300bc47e474984be008a37ac0c90012158a223c09f0191019622380648d2b1d2434a46c78dea08dc37546098d8e18223bdc6ef030a1caa3a4c781030a1bd238ec49d0ed1075620a847d03d9074e0e981d500451b4e0ec86d28ddb00fc47646d383b6008a309c79506f21eaa304c6ed047e1b4a2fbc6090c15120624e835f03b612021cec6130bee0e72321c3bf13ad0e5e3068659041e17a21cac3950dfa1c3c1cb871c872b0e541cd83990df5184e3a7876b072e1dea2fbc39b07321d221e8c2370bed0f361e6864307a218e21c8c6130721286632483c90c81000602680008d8f08f411c86c68caf029c05484808c1317f41c785fe898b087439644b98972131425e86568973182425c860c8bb7176c24f820b046510be24c842e8eb3190425e85fe854b0a9417843ad8eb20eb250bc25d05612856154834905d122e60e588b89327264c0f649ed84ee27b2509c2770ead284634384bd0d2927e63a789f7897a1bf24f6c2750e6916e624885b913d916262c483ac8803126424083ff08011b8638b82090dc1264e09f814b0045258e24d816307fe))) (q (q (ReplayFast.packedGroup 6 0x43de81110051021e04380010f7a108c199815b0fa204443da80cf83fa1f12006c51909ee021c00087bd001a10740ab815b001e1ed40fe87c5022205743e8400d89ee020400087bd001a00a63e284350f69003608681110f6a23ec3e8890b065e0dc42af87ca8003058427b80010f8205bc0b687d30f0a039c3e1818900521f143e884d70a2a00343dc8091049a04ac08d400d81a606da000c001012e024c005c7b901961e12000c7b500161f0c0b880e70f8a06ac3c2802909b2133c3e981890fa2135402380cf02d21eec0b0850309ee037c00087d50f72041c00688fb037a271c0ca87c9111a1efa073c16109ee033c08681ad0f6a23ec3e480df01921f54094896a801b041c08481b70f6a1edc47d87c5047608dc064806301ce0f3c265400b801a0944125800b0f7100360b084f7001a14a429584d50a2a00a43c280cb02d61ee43dd811b025e1f240988112825f06b43e28137025e1f4209bc10f0f6a23ec4a1412f81961ee4095c3e10f9d044e06581bb019e04dc0b58165111600840d082af056a226402e82e306f60dbc3fe85d4801b081c0dd80cf025e00343e48181025625ac3e981130fa90036097878500521354023816109ee033c0d687c50356069c40187d3083a06243e883330996003414f41a7840e06ec0c0412f82c213dc06780cb02d61ee43e987bb02261f540d387bf025e22343e481ad0f8a24740c9818a835b043408887b511f6271c3e84161819e134428785270b4200a43c280cb02e205bc0b587b90f861f043dd8251012e046c1ee816111161efc0d3c1a7032a234a0b0c7d302de1f040b887c301961ee4128809702d610740b081ad038a1b2c0c9818b0f7d06b622c845f0f9a0d4417387cf0f8e29540df4113835a0702014c7d302261f040b387bb0052081402b82cb0f9204de3da842b01be1f52089c093026e0162067c163035e1e1406781670f821f4c049811309a2252402c87c705ba0b2c0fc87cc822706bc3e981f509ee07dc0db8112819f06bc3c2816303ea1eec01487d3040a134427b81f7019d08160288057012a0b5c16587cd0f8e07e644e87c8819f1f140d787bb03f21f043e9816d0f861e1401481f509ee06dc3dc824d137e135c29d80ce836f041c0db41f9835e1e1401481f50126014426884f703ee1f4c3da8205000208bc3db41f7821a06de10987b4835f07d4065817102de1ed406c87c301961ee43e082510fa606dc1b881af019906de3e180cb0f721f0412881b70f6e043c3e8812d0bfd06de06587b904a224940d7c4ff0a7a033a0c4c1110216044e3da80010f71037e089810901be1ee2089c7c50372044c065816f02e21ee43e987c10f86093c22e809703f2070c294852709f6150c49282450f6e12d40fb41138312018c3db810702261ee20c4c7850f8a06e408987b9020e042c3db87d1066e062401487bb02ce06bc04987c08313042c3e88337020e23ec0dc804911aa024c3e0816d0fa61f0c4a188a309ae015c09bc2df0f9d044e00087d281bf043408887b70fa2018c06f833702de05c43e987c10f8606b422e809704a213ac26781c281bf04443e88337021a1edc3c2809103120542000c1b70f8a04dc3c2809100021eec014820500a21edc268810f09ee1f4409680cc8003037c3ea878501221f1408987c90596000402c87d109a2043c27b8213924a1eda0dbc0df0faa1e1404887c50f8206ac12781b703ea237c2678453038507de08787d0836f1e143e2824f035602440db87bb120e04c60c9819513321efa06fc78501221f140c480df0f6e043c3e884b503ee1f0422e81310b4a07d429481b709aa24043dd41f78f0a024406f87b7021e06243e281f7026f07e409b41f78f8a1f4425a809111be151c122824d026f05b43e141318122093c48d8244822706dc0fa8785012204543e2842b02ce05a43e087c301aa237c1278607099e14f4109843b1339000604882cb06f20ccc00081ab02ce1f0206fc1890f0a018c06f87c9083e0cd426440df822a037c089806303121e1409b802102560dec3dd82b5085a235c098833104d61f2a09bc0a30f8a06243c281af06560cc43e687cb026e1eec014820500a207e426c87c3099e05b43e0824f038311740e1413784ca1e140db81f5026e1f1c022889d05c21d2436984270e3a0ab20dbc1150f8a059c0b487c10f86035412781f90bd906be051806309d224540fc80290d5906263c2807f037206b43e287c1021a04443da88fb0fa2059c3dd802900a2134427b815d825a242a0a8c981025b0dd43e74129825210ac15187c882530dc401082b505361f22069c1f90f69032e11a87b5019613fc29e809b02121f143e9817102de1f0c3e081f90496033e2d787ce8197026c08487c5020e23ec0ae81f902e21f0a04dc7cf01361ef409687bf035e04a40858109020e1ed43e887c50f6e0dd40fe88ff09f9026e3de87d30faa10840c480390f9e026c069805d0f6a1f0c0fd80cf0aca0b64163851d0f9a1f24451889d1206097424c842f06e211ec23e80cb013a0982067c7d303121f3c04d80d30f86129c3de87b503f6017401c87d50842033c3dd8125134a14842a48807088a110c3e4845908b6101412e87cd05220eec0a8409b8f9e00e43e9805f112e0b8c3e6809b0f91033e3e787d30f7a1f5421081b702ea05dc3e087c308ba033a0c4c7d30f7a) (ReplayFast.packedGroup 6 0x10fc39143478436058c0ff433b84360cde02e811d01b9076e0ed8202866b1af41078722866312dc33c408982960222190c35d08010c7e05280bc861f0af44fc422f87ae08ba15ec4b709861bfa09ac135031d065e1fa853f0a82164c29285a3081a065c185844c85630ac42e342b992e20da2158c0af0bbd0aae0e8822114390a8e1a9848d07e611ca150c8230fe90a7e10585ee8537282426184c10df509fe39d89ed0e95060613a83f3030109f6193829c80e701cc0d2426b919a28da133c3bd1289098625b865a84af01ac0004251857a2202127c87d110a0ae4444424d893a0e1428f847f04971bdc354424586c600c413e42438fae297420c423f8642253211ec6130f6508de1ba8a36846b0f2c1e48742845f0d6c1c1422b86ee28b2114c8a5146d056e01389be813709dc4ef809a81c30d5c070815a842f26bc2fe421380ba0372108c149038e106c2338905034908161ec895683f7007c00d80c283f30abc28f41f78726089c3fb41e38a2613ec51b41c98392078c33341f1916a29720f1c23f0cbd078631985cf015e179a0e4c239046e198a0e2c4bb0c0506d61ff86b50e02082436c41b1836a06c442641c388f211fc424412f805604ba009c327002507061f4831e837f00943fd41bd89320aaa0dbc373134d06ce0768a2a835f03fc06741ad813e16c20d4c9b7088d069e34e86e10d75068604685a6832b0af44b440cb88ea11f40654181830227420c4c79513290606478857a82e309bc4ca416d815e0daa0b4c69f0d89059638880af0ccd05861c886b70c59057625681ec82b70bdc2c4844882b300bc13c86a300dd055e09d85970a620556526840a82a311f40ed81d904fe104a0a3c5cd0c6202bc2f24137815e26ca098c33307c20dcc14e8a4b073d04be16a812d945223a4004412b8d2e232c2de4129814213c2089c32f12d9039e13b876e815302a44e940c78436031a06fc44b11f208aa067c03b00ed032e49f82b0818f12640b1820303fe11fc08883828173051c505409b84ee1022044c1cf042e02e40f84087839e085c4ac4083808200dc06d4081839e085c4e44071828a24f2032c0650c9618cc1c5863e80cb01944a9862c80cb0e64414406385ee0c3c4c4405582921e32025c5eb07a208f411f85f4805311840e4400d87c60f52005c2db07be296a004c09100a500160d98064800300043de80050f9a002c014804b0f0a032c3dc80090fa2044408787b50f8a1edc47d81b503fa018c274833b00a900263da80050f9a0ca401482b7001600343e480010f7a01c408687c5036a07f4004841d056625941b887cb00ce2372038c04b0f0a00043de807103521f0404380010f7a00a415b804b0f0a01c40d487c102ea1eec09287b7000a1f3406587b907c60ca400687c903f624b427f8501118e163c0ac841d056625941b887cb07520f4a038c7b7000a1f34194800b02a1012e01480050f9a0b6c3e74029800a1f34005804b06521f4403880290f0901c63e780010f7a00143e6804b06521f4408887c50f6a07f408587b9021e23ec00583e500ab01c4296404b800a1f3402a87b900961f1408681110f6a23ec3e883e30f9e0dd406485010aea16142d484bf0745012e02580090f6901c6127824d010e1f02004c0010f7a00143e6800b001206d40444009800a1f3400580010f7a018c04187b7021a043c3da87c50fa204b40044055800a1f34005804b00021ef404d810702121e143db87c500c606d402a400b812a0264005404b883a00043de87d30842115c3ea4013857224ca006c7b50f9e00143e6832700021ef41bb800d0f72026c08381090f0a1edc3e2809500e1003600287cd01320f94025850109f615d4289891714c1001600987c1000a1e140bc800c809700043de8a63035a033a006c7b50f9e00143c280cb0f86003400987c10fa600043de81fb01b205d43dd812502b2201c04087c900362392006c0130f8200143c280cb0f7200043de851d0a42228c29d85450ac2012c3da81790f86003449681fb0fa21edc06380cd021a02741b883790f8a07fc3e481b5049a090c1598893048a0844114802104ce12d40f181e1084a1f52043c1790f85012e3e980050f0a00043de82b705ca0b9c3e787c90f8e108c2d689ca80271f4c002878501961ee400087bd0352025c02582b705ca0b9c3e787c90f8e108c12b8013010e14842b085ad0541012e0258351077a0d32040c41d08460202025c4590095020644c87c8809700043de80050f0a1f4c04087bb024a032c3dc80970352012c3e787b501be14a42d287c5021a04443db87d100c60dd4265856f010e0cbc0ab87c90f9610744b240df80021ef40d484fb0a3605540ab81fd083a108c3e287c9021a0acc47d83710191020606587b9012e00043de81a902ee1f0c12881c30a5214ac27d85150236003409587d0801b044409b87c4800b1f4c00087bd001a02443dc810702121ed43db87c503fa06dc47b84ff1146001446384d7040a107451e405988c20d42006c00d00021ef404087c908460b2c00981b50f8a06b44668058810302043e58067001a1f3c00087bd00521f4416f805909a2135427b887b0f8a04343da837511f60322040c26512fd003604080290fa20ccc19787c90f96099400682b705ae1f1c189834b068e0d32006c08100521f4419987c9001a034e26880588053)) (q (ReplayFast.packedGroup 6 0x9fc1408a1311dd0a0605682690e5a29244eb824f06fa1024180427f8e5a24644eb837d017909a6502826911de09fc3b682b884ff051446187190eae0bdc228869512a109a6502875704e627e2128c8f313d60a3403e82ff049d01f603e827e849f230c38c875705ee1fac21a88668493085445e8020831f09dc1d641898f120b2c3c34089811201c40f94089811204fe1e481f281130a9410a81f3039e06244bb808906f6276206ac28113ad02261eb81f3031e092c10a8769010304fc043808102d6042406a835d0111063e0c781f302a2092c09c89d9093e0ecc1a68248831f07cc0a8824b13b225dc0a5818f0766093a125c93d03e502a618888c2811312740e78089010e044412580a9004609a41c4424f857a093c24f84b709861c6446182f70e05093e24f84b70706130c47788c305120b12124c4b7093e0e0c261871911de08c639f8702844704440ff42218e2a0e3c3884215842a07ce11880210442088c32c84bd03e508c626181f38042088411180e70c1507b61dd88ee833b062c4ae418f831e0672010c021077e10620c2c4b300c905763b381850de5051639284bd0efd00862128021055608c209ac4b713ed02d609a886f016a21e41608872826b093c1288875058621c205ac2cd0576220a010c021028a05744eb83bd00420514215872c80fb10b42178762804312cc010814d03a9008620c83bd084a07cc20c83bb086600840ce830f051a01f412480e7016a182421687e7026a23cc21d4135885a07b423f8479026a10ea0cec349033a0df2198c38314090086219842508320eec0f98021031f01741a48330804310641dd80b5051a008418740b581ce2812010c0e70c1210940f9807d08320eec124842d0fce02d4010818f0877219421ac6950cfe12f4343806b0e0110ce259872c885f09c413a8754885b09cc13a87508857071c4ee41d183a2287411844258966039c51044198966275a1afc01f06bd0c8e212841905be0b4c16c87a0857f1ea415f879f06450c8621883210045109e41289731029109620c842505aa0b343d744258f4a0b6c43c442181b2268a20cc41908420b3c16887b088431eb416b8888883321f443a82dd0f45102600f801b01790c8e15f87d8862309d44ef8984830b0614346426381de20ea117c2750e7a27420f7c49d045d002e01283290015039e073832282e3083c36740e78d86039c1de89d881cf130c4ec876902e20efc1d983bb026e07bc0734171898627641ff83b30832122409b849f08120f5c25b88ef02d21abc38c82830cfe1c0c0e5826306aa0bdc29a852f0ad61334188817111d9102624f84b702d2102220cc4c3093e1cb409b89d907ae106424f8643042110661df83b301cf12dc24f88ef0e461ffc381871908d609dc1aa82f70b2a167407385870ada28042f841ef83de053423e8414881312dc24f89d5070622e43444403896e1c0a1b3c08b06cd07e61fc81f8801b0ca400642a781320a9a1dbc3d90e6d089611280d8870f01241c3400b812a002a1b3c02f127506b601381ac854f0c9c21942a5905a1da44bb89d907760a941de82bd026e0a3424f88ef07060e6c4bc42a580ba0d2444f8a03054e0a941de8292854b08840f9c14b03e5074e1cd8634816b08840e980b5003a264a0cec05d0b220a941494079833a01e21a6c4c30bed04de24f81370e590d161a889d686630bc417982a7052504de1a6813705db0d444ec419983322572154c17505e504de09b89d907960d3209bc3ff026d0a263bd8688826f130c09b82890462088451f42898942063409b84a3096e1bbc344872b030a18341108862846307440c4c8a103120434459418983a222844588230826f20ac1a681890f1a04e44ca826f0512127c1db820b094204dc477418987ae0622130c3bb13ad020e0418152831327a441582a9031209840a882ed0662072c10584b70cde257c33e426185520cc409d826085db12dc33142a98552082c0c482ed094202bc26184b713661c8c13b870285db02bc10582630a6e15f41b3834d0942072c10584b7130609bc203871b142a1dc2154c1890552054425080af096e1b9437487a70db50aa60a884b70d0604ec37241898782127c477849f0cfe0edc24f89d50416072c13180af0a6e15f41b3818904de12844c14189869a0d140c488d905da0aa42618a4e876f0544191c4c3096e1b520c4c34506460edc0c4440180f6095a1a6c2bd069a10f43c143ff893e190a1a6c34d07af0eec4ec434d893e23bc1a6882d0942127c1a686430f1a04e44ca826f094604de4ea81370cfd0f560cf81a383460efc4f043cf87f226ac12e8a0e86bf0d7c1e743c9829a24f20a8c4bf02a21cba1a3c78d0282053c0114189915a0ba20a8c34713b2062446d815107920f2e1a4888e8793126c3c6816302e6080a141c4c3141a1ffa0c4c34713b2062414183c907f21bac140c359040906264ec8347079226540c4828107f20ef41e543d1848e07fa1e7c49d0e610f2e209893108290f2625b84c3079107e61fd81f887931c9c21e86fe8733071c0994391856601ec3f14347868e0e0e261887686fb0d2450185bb0b210d1e2618437068e12dc393437b88ae27c21b5c1cf06fa0d76201848086b7041c06e435787d2118a1a3c347069b130c25b834c86a3071c46d4347898628fc10d834700ba042406e434d8dfe) (ReplayFast.packedGroup 6 0xecc1dd83ef017e011446d835105d20bcc03d8107115e05bc0bc8109096607fc0f0819103ee109c406881107521d4a022c3bf077602fc1de800b01360adc1f788db06a206ec084804505e2013c0b78179096606440f0880b0f1e20144078811102620243f883770666049421181fd11c101161df8351077a0eec005809b04ba12c4035400b877e0eec1de845907de236c03a81cf008a1cdc0ba82f104ba041c52f84b102e6032c084820103ba012c00541cf8552236a0b8c00102e21ae436f82090e25073644b80d9007e225c173831d120a1bb405980b7051a255452341c3877e0d2a0dec02113a9065e28885050a2613ec0518a3701ca0dc40c6c3a707b5060607787e482f7000414f861c82d300040b4820f14a105a600086c904161bf20b1c743097a1be20a6c3bb0299057e25e85f282bb198434089ff0db1002e3ce886d0fc221a4005886a81bf0bf4116826c81ab104c1fd82fc819700041c94089864a0c1c2d5408387860f044a6408189ee155c1bc833314b2271a03cc85506662172000c021000101ce338808102ba04fc3ef405b8dfa1c3c38086650e261a1c03c805a804708640f04001800213140e3808300460524108807303a1008e04180df043a12dc0114083898a000406a8083077e0842041c21d01be1c8425e8023866a1df2000c08901960354000849f040e070c19d835f0c86057c1de809b010607e401140cb81120354103833701aa000424f80cb02ca190c15983bd00f6054425b816909860af4141871505321fb2065c00101be0e0a044c1d30001016e34c827103190006103817b0002016c0b1878c80b7035404483cb02f602240a0800101aa087432183bb06f606440fc835f00470eec12185e300b6008c126825d082500060bd82070002059420b86d08003022406a8181043a00041be83bf037900060bd818101aa08741de89d5032e032c32188ef00f628440e689f904a61d5c33f81450bf600020e6ca1113f20d4c3ab867f04e214220dec3bd032317842eb85c3017e0784200418187760352044c207011105ee06f821d140901ae0bd85d680030a640358271000207c43f4417b8c4e02fc0f0807b04ae173a0b1c14f02c606f436986d082cb126c4ca8163079d032e0658a17082504d647788c3026a1d5a06fc0df092e273a09ac8c90419037e06f8165004228641cb40df82f60cec0c880df0732073a06fc19101be075c10f81d9004205941038135048e256209ac8ef030204d435f86b2826b23bc0c081350d1610e4349418193aa060409ac13b02690606345869103021a4a0c8c0df040e058c4f940df82f60cec06f413d838e244206fc0df02f6081c0e781c7077a04f40c883d481bf087c01089d5040e05940ec817b039e037c10f8405039a051450883f3027604d40f783bd0e3201f41aa840d0b3a15f41b480ad015e294c06c4135828a065c10282030269073610f88ee81bf087c01081c3077a2754202807d01be230c0cb8a11027625d42ce857d13a227e20cbc5c90e25037e387876b0d1a1bcc0ae8767047207341fa80df121e113c0cb89f10ea108163a787750efe080e21c822e83b30eec0bd41cf843e1cb20bdc21f13ad059601081d300421294103816502f627640a881cf03de130c25b849f13aa23bc3448719077a04ec118415f83b2057c4e441cf87820f0c101809a82f727641de817a8347120c243417b80420f5c0b284a502a2130c25b849f11de275434487030e2a09dc45b813b039d04f60af813d02f505961028977038e126c0b1820702f6276448883d102ca068a102c39912ed080e5218111021607fc0b580dc839f127c2bd859b1316230a0e1c891040905a6360820f0e4d05960e182028297127c0108168815309d40a5409b83a20e0c12889d90776130c13484b7039e081c0738151093e129404d816304960af401088ef02ca02a204dc02101ce054424f88ef0e4e0fcc0b2809a84d312dc0e7849f00420e5a106c27706d1073e1288021093e09840738151096e130c106849f0e221cb44eb81cf06a20e6c15e420d8d5e1a24388816504ee20da0b8c20d041605c2106c6a7041a1a6a128c4b713f5093e010882a849701740be4249827601ac3ed41978276065a10cc4b70ba108564c789b083e709dc20741d18f1a07420edc47503b625520e8c3ff13b20eec0e841e783e2035a0b2c1650d5d07460e8876883a7127c50d41cf893e275447781cf0ffd074624f89d703a2127c1e5872c83a3106c01081f101ce086c47e803901b5073e057846903ce12a20c6c63d13cd05360e9861e82970e6c1b2413f8ea201ac34640c58c8e0bdc31340798e021ca417b8716807b00f403c407180e21b7c24686e680e3123c24887728043085401081f3039e1b42010c1f3043a1cb4010837b13ad008610a8021018a275c1df807081ab08744eb4089818a1cb2038c21503a20854038821d004101c603880878766275a040c75b0eca0a6439d4071842a052c03880810042084c084808681030854010814b01aa04fc1b54071829608542578215004204fc0a58071010224f2038c089027e0354146807d042a0084038818d029a29242048301049d053610a814b095e0854010807112b6035409f808904a103560a58215095e085401080d5029708540108219049202b410a802100e20224130824b029a052c4798a0504d2)))) (q (q (q (ReplayFast.packedGroup 6 0xadc056804305ce0b8442d879910aa20cc1bb800d10ae077451687dd0aba241445180fd03d100363cc885510b620cc1bb80f504be037c149400390b2003442d83e5000620fa060c3090fb9000e0018186801b000c42e810b00062174003883f001a030441940a38aae13dc14e80110191003642c883f001a214c0218007056e1e64069812d0fba0374051412d8132033c092c3050632215c192892681a720fc075879910b6244c42c400390660494075885910b6001c15b837502c21e6406984f702f2032441f80030259058642d8375024a03ac42c83df078e00344298007056e0b8c42a838102c218e4068883e824b216442d83df078e00344298007024a20fc419837502f2034c3cc82e301a20e0431c40d3856e034a0bcc4f7046e0642069c09501a5049600380ad02f6045410940a3815a0c7c09285ca801b216c42c8007056e065c42e81fd107e20cc04c832907be0dd40ec800d02f220e40518237119e1404075857501660cf20bcc17901660cf40868571070e214427d8241019905e607580fd02f21f720ecc0990b1a163c2b98517067a076408c41fd8322065c42e885b10b220cc1ba832907be08dc0d7850110aa163c1e983a7075222b442b4197832e077e085883e832f20cc00381df0f32030602e885b10b202b401080bf018203ac0528697032e20e20efc85910b60f9404c8115015a013c2ed80dd09ae145408c80eb02f5076607580b2835f08a4009416181320f8c04088d081670c1418680cf0fb9001e05980070243216c071c85301770b4c42f40b3853612bc05940b787c225bc00440b390b602b40594007815a001c42d81df016726bc0b0400786e202cc42a885b01761e640718305016e228c07a8859000e20fc0838200800f0c9c16482a70ae2238c26a829d000e002207ac31d06261f740f7885681c702cc42a82c9015a258c12f885703de28b43ee855d035e253428a883f01d61a5c1a588588177010c02f80ad10b626bc1ce8394816f135c16489a9037e216418e87dc8167010c05685b3016602dc053889b07f210c432b849303be216a05bc02114b902ce05680430b66097405b80b3082222a432b40b38166287c0be40b7815a010c2d9825d068e0aba056c0ad06c2038c42c885b03fa076442a8833023a080c3cc8095024209741028617017602dc06e86b10cd20454486839f0b02160c27b84d7146e06fc51c853301e9081607188590392216a090c2030f32038c42c885b03fa076442a811d06c2214c0e485db09b615d426b8583073e02241b881208407038c42c885b03fa0474453883f07ca217c25981370e8d07660ec835910b6038c42c82c1052e07f41c284950535076642d80e310b20b040fe81d8840307a441941fd83fa038c50181fd01c616440fe80b710be038c42c8285129a0b8c3ee82b70f3206fc26b858310b60d840ff885d07be12841d241ff821603720fec0e307820db442d885910a60ed417488af10ae0c1c31181c987ca0f7c0c3883e8243248442b40e387820d2c1b6885301c6215c12c83c106c20adc42d8121016e033c3ee802f061609e42a685550aae136c0df879905ca2154115883282430db4071885703920ed409041d78c4218da0e4c2b710a609641b08371020a1f74017830b04f215342aa855709b628b40df885505ca1e62071c0e310b504861ed830310b9038e1e0834b06da0d841da82fb115e095442a83c303ae04143ee8855056e0bbc090883f026221740878111107221440ff883301de0724071412181a204820fbca4b074107be16481dc83d70b1c42f41e9946e20e20eeca27037d07660b181d786ee20ca090c1010241074e01e817c83a30b3c42f41cf81e206420ddc107107d06460838838830f042c42e4159861a05620bdc021017d05e618685bf0f0105be01080c282bb0c9442b413f86e6216a092c0ef1071047616c885e81ef03cc49b844681970b7c42f407d821e20e203ac3e110b9012e1588610808b0d5405789cc8017008400587370ed1002e0228707008a04e400583b3077e0eec1de83ef0096101403e89d500ea19b43a9875106aa02bc1b4857f0a7204742f081ea80eb27541dd83bd0016012c202807d008a04e41df80f700ea032c106846d08e21032065c0cb0b3e14e40f581e90002072c36e40cb92ea1d9a03ac57b0afe166c29c8566809727541dd80450272002c1d983bf077a012c03a80cb11de02bc33682710cd5032e0228139077e0eec1de83ef022a032c1de800b008a04e41df83ef022a049439a866b0e6e05ec0f585370a16295c0a4868a824b0ef403a83ef04e204743134075876601d438b84bd0ef101d61dd8045077e0ef41f7807501ef278c477407582720efc08a80750afe1eac065c671016a07ac29b850b01ee052409f40b5800208ca03ac139022a143429c81eb03d200040e5814902b9012e03e86770eee1d8c1aa80af06d215fc29c81eb03d200040e586e2808b002c1d983bf07760ef4227804512c2106c47e84150f1a0ff4108889b0095011600583bb077a0a342338045135e12cc0bc83230bf101161df83bd08ce071c03d800b07760a341d9807d008a22bc39b80bf03c2206c40c8817084e0b6439a404b80720fc423e837f030e06743a087350cd61d143a680e10de1011605a841b0d661d2c39a866b0d1601f4124400b8e6e0efc1de800b0136) (ReplayFast.packedGroup 6 0xd8c05e889306e220cc08388391256231451b401d84ca000c402805d05c600e4008800d124225941e080f10b6620e41a383f9003a02ac19040c190b602f402e8853106621540018805030e28c445281b6817b000c40281cf001902260458003100a00b442d808d01e60f84497800d02320c1402e851310a6238c0db885505ca0222045c7990116014205bc317016e0b943cc809303a6213a05bc31701130224457405190b6000c4028799004e014426880b389ee00aa04ec2df10b501be087885c801b000c402800d013e20ca008c25f138622ba006c011013a216c42c808f000620140168857061201bc26f84f3016204740088003100a00b442c885b10ae0c24006879900720d84047806f09c215d4192833d071618ac42a825d05c60abc1478477078a26f2006c2db0019004642c885303a221644298003100a216c3c084df09e6023c1b185bd00220562056c0d900bd0296160885a813b097c4bf408987660d2a040c003100a023422380f709f20f7426e84e7060a0c2c494885280eb000c0ad880480bb097c01c82e7138901560018805014220cc02a8799012206b4094850710a603941d3889480ab045400180d910662014050889710a616f427784f7147628dc42a83710681013e04b8116808306dc36685bc807f044442e8003100a042441f810d012e20e407683a9023223d40d9403b80720ef41474035860a0c24147803f0fb900ae5188832804b000c402810b021e20fc41c80ed0231007e2ed89090111001e076807c800720cc0208855004a214c42d800700060f7401a801f014a20e401d804f0f3200ac02a885900ae134426b84f70a2a28dc11b890d10ba0d0c1f580cf107e06843ee4055809e1e6401a80a51072010442a802510a602b42ed832b09a2218427b842906e228da027c03500060eec003817b00ba010442a8003000e007c04e8074807700940904035804a214c42d80bb000e000c02a8839010200ec01a8798807720fc0128853000e000c1ee804f0086037426b851503421f7401d80cf078202f2040c18700aa20e442d800700060f741ba82370a02228c2c284d7073e0d84040879901a205ea040c007000606fc03ac7dd077a033a02ac107021e217442d8375004a214c0038003107e00d43cc802b008602dc26884f7019a07d40734035806a0eec0b7404380560022020c02510a6216c00183dd057601041b0883306ee28d42c084f7010228dc03e885c808320cc02080070006216c012885305760a5c1bb804302c60d0c42c82eb035e05ec41c80d1021e0fba021c2970186000a020c007019e1f740208859052e216c00183dd10660ddc021807907d620fc03e81e30341010e003885b004a214c15d800307ba0ddc499855d1146160c51b83a31072026c05280748083216c01288530576001c00183dd064e02cc047833d0ae2238c5178832804b000c1de83b3004a215402180550081010e00183bd06da001c15b802103e1009600183bd06da010c003825d004a0a4c52e80c103a90156003823f0fba000c1b6885b07ba0cb412d80550f3205ec41980d106ee20fc14e808d002e15743cb80ef1146145441c8a63023608ec086885080ab0cb4003823f0fba216c00181bf03de136c1b9857510ba01541f4885881870f641c040c18286030a02ac00307ba025406a80c10679009612e8043000e000c1ee80250fba22fc067890510b2034c1e0829100aa0aba06ac007120a2164067885b00060f7404a82db00c9034e15b82e30f32025409240259066029441c825d10b6027415b82e305c21e6442f8859037e009426880ef09ee20fc11b8186813b20cc0528839013a216c00183dd121a032427d88a30a26135c0d0883f114e1e6406581be815b001c00183dd0166176c48485aa81470b5442d4065860a0c640ae833c80c3263425786428083267c42b4025804a0b7400681bf060a0c2426888570a0620c4017c3a7133d005e08c83770146143a003c3bf0007000c0178315000d00360df808b1271001e00b8007020220fa003c85b001a214c0038003005e005c030806510aa03ac17784b310660ddc0208381021e20e451b84f90a0a20c41d382fe808302b4020800680cb1f7407582b705ca216c3cc81bf025e135c42e8515076220e41f381a080c304140014017805e000c00b8317019d005e00b8799015a05ec02e8006808301740324017800e0adc3ee81bf09a213dc0278003005e0034069801d002e007c0528833107228dc1b88041004205fc030834f01aa1fe2030c007056e013c006830500c2064c0a98287132d034e056804100eb00843eb4041809e05f2017c857001a214c00382b710be216c017803b006a01043ee87991096101c13d402f9066000c00380ad005e0dc41ba837710ba2154172807503fe10240328477056901d63cc8857001a214c05680eb06ce1f7407f80dd030900be4198857001a214c0018007056e034c1728855145a15642ae84dd114628dc41c807501d603e407e883f0fba00bc04689b880eb001c15b800305ca2154516855d114628dc41c80ad063e034441f8a6303ea001c15b8a2d0aba160c07383a3021e01d2069c83310ae00344298007056e02b43cc802b01a6015c26884f7146e20e41ad831e80af015c3cc40d3801a214c0158007056e03ac1b387dd01fe03f441f883904d60022006c003000e)) (q (ReplayFast.packedGroup 6 0xadc003800d0fba001442c83e30132004442b825b002e214c42d837304fa157447185150ae2012434b40178022215c12d8005000e21641f18099065e0c1c19e85710052238c13e401581d62532007c34b077e01da003c0150022215c0038853000a0cbc033885b00821e64007801110ae019c0038853000a0cbc00a80410f32000c402836304b20adc172813110a900560038853000a005400b8799004a003a014c13f000900961728028802f001400b8024805304fc42a402580062014015885a802b20cc042801110ae001c4298259000620140188067013e111c00a80170f3202043ee8029004a213a014c12302ea212c093884d0336062a012c0050022215c0d58851007e0f8442d40179146135c03a4007800a000c4028833004a111c45184d7000e056c3cc40079066000c4028005004a111c27d8513000e00a403f811907ba005c15b801110ae02043ee831d069500a60028833004a000c402809f0022215c197811500ce156c04680910fba07343cc402586e20de44c68854802f005c42d401d920a0c740e14017822a000c4028005000e0f8402e8009804e00244748946800f000c40280eb01e624143ee4005822a004442b8003100a0014196832510aa216400380170f32009c00484d109ee007442982e104ba20cc4868446803b045442e801110ae00141928859000e216c0018805002e1e64013800909a6153c1b1825904f20bd4473807c802f04540088857000a0cb442a832510b2000c172805110a6003e001880510b60d8c08a801110ae20cc06c809f134600cc3ee400790b6000c065879900a2038a002c85b000a032c3cc82b7022a000c003804d10a5001e42d80bb000b0014430802f10a2216c42e801110ae019c0018805000e1e6401380910012011c26984d7035606c426e8515109e0074012810f0fba0f9441c819b10b203b409486ed10a5001e0028861005e214442d885d022a004442b8003100a003c01e80070356213c0ba810f109620e406c80a101da005c44b885f10a6101c12c85bd048a155427a40178006201442e800510c2003c087883901da0284419885b022a216400683e502561f7400b885300862152007c85d10b6045400188050132023404b88590fba213c230885f02ea03640e683e91096106c429834f080e0f041b1862e800f21740028861005e214442d8003100a001c008885700ce139426e85630a1e00743ee84cb0aa21704027869707ba213c42c805905ce217c0078852803b000c40280f3001a01b402781930052213a002c02f10a20454008885700ce000c40281b9000a214c00e87dd005a02340068055008e01763cc805181b2225a023c04700a101560018805003a1f74079808d005e21440dc885b0022215c03380550f32011c26581ad1065015615b8003000a214c08a804d807202b200ec00510a6216c08a804d00aa00743cc405585b60b2442c885500c22412026c02f10a206e4008885700ce000c402804d0f32011c013809100a32304004404d800a214c01788510372216c42e81150006010c42a804d00a2216418e82e707d20d2a028c01110ae019c04c83e509da17042ba804981d601944a6404385c61082002c005007b0124419403386161e2a002c85b0176004442b806710b600bc42881b900821e6442e80050132023404b88590fba213c42f800f0a9a155c0ca885505ca0702007c01110ae0964001880506c600c41228279080e0c1401e884a800b004442b8067037201043cc8259000620141b18031099613944a784f30aa2148c2878279060a0c2c3ee8033128a29140758193009e16f4427800f12fa00144264041808e0b5404888c1008500be088885c803b000c15b8420801b000c40280f30019004e271818d05f1004600e87dd00a200cc009802f10a60c641718010805f00bc0758055107201bc42e8003100a028442d85bd016613ba017c01d0fba0144019806f10ba216c001880500ee0c5c18c885910a60b341ef8363005e0e7c1ba8832805f000c40280b30b01004e00e87dd00a200cc037885d10b6000c402885506e600bc03b8305062e0c6442c88530026252c1d7402f80de217442d885506e601e40288003100a015441c80a1003a1f74075804110a60c6402e885907be00bc2c5405180de217400e87dd10b61e6402880890126024442c884f107e0c5c05b803d10aa0b24081837300062014482809b10a60d8c0fb81b680df01bc00e831b0fb901be001880513b6214c02a8839003a1f7442d806f003600cc17d8799074e0b5447381de80df276c4298003100a015441c80a1003a1f7442d807701d616f4277850305fe0e9c072405580de015442c801d0fba216c001880507be022c05e80fb107e026408c80ab0a2502f600e87dd00aa2164044831b1289022e00e87dd00aa2164044885b07be0ca4001880501d62514182831910a60b34045833d0ae202ae27d802a8117015442c8099037502263cc809500a1015600e87dd062e043c42e805501d625143cc8051012206ea02ac055003a1f74087885d062e216c1dc8107128a241441f8799025e214a02ac01d0fba043c42e831710b6000c4028a23134222bc17d80fb10a6215412a883f06c60aec098401d803a20fc044885d00fa007441f8003100a03cc006805510b5007600e808b030d007642d8003100a0304132801d10a6) (ReplayFast.packedGroup 6 0x12a424280190e4d006e1cd82bd093e275c3968349076d0066063860c802f04ec4c889ee802b127c38c40118e3226bc324400f842a1d7a005c6ab026e262a004c0090bb212f42e94009877610142fc813d051a247c49182b3057e268c05c805e800f00040a5400387660eec0038023082a248c001821d1005000e0058007003e000c00d891f077a267c0088923001e00240b182cb03ae18ec211879a8023003c00483bd003e267c13780070036000c491801105960b0c14c86510c8a189403182f706f21e4a008c00b000e007c49183bd001e0024137801b004a186430a86110c36183c1fb841f075611241b98800801f007c1de800b000e248c00b83bb00120a5c4cf891f003600541df8021001e209c15081d6801f012c0a38299079900261de801f133e001c48f801b0006002c00a800912460acc43f802503ae003c4424009800e248c0038023082a007c48f801b0006002c1de80110566005c1dd8027116a006401084ab077e08fc23c804b00120624074819d08ae06642324017803600841df8016804f001c48f800b05660ef400f899f0036005440e88210fe6075c1ba881e804b185430d82f70c1d008e45d8006803f001c45d8412802717f425e8634800f001c008801507dd001e1df83bd0026001c00d801e800f0ef406f80130042006c0018007077602fc0f08790800f0ef4005801b0042004c19c80070c3a195431386470b9e179c16b82df0ec215a42bc816d077618ca003c3bd01be008c32180130036084403d80070fdd008e1de801b0026007e06286548027190c010801b0026005e1dd80be8027002c32181370036004c1dd8017105d0076461875705ee1c6200dc01d0016006c00883bb00060ef400f841b12c6035a00fc14f003b007420983bd00220eec00583bf000600840f3401d802a00441df83bd0776002c47e800307e211d41fd83f9082212ac15782bf06fe037401081490436039c36b873b0e8a19ac359805b00e20112001c00b077a007400f817700220364005803702ea00840bb84b300220eec3218149077a29140a0818b08ca113c0b587d703f6029c0ce81f1108a265420982af07e207e40ed80e7028a01cc02d80250006069c0da817100461aac07086a0804705a4138838d04a6211a001c0230005009633d86730cba19d433685990cc1008e01184230722098c4204023907a0604421401f80160ef44bd801d882a106c1fd803907760a3a005c0150692002a00bc02100450056008801513ca236c22b878d1246059c0ba81730446039c06e8a20802b00540068642802b005422b8356802b0f641de8211004200443c68995124605940738015077607c406c806a802b008411381770776079a009c4b70299004608583ed0017002c231400f847a20d41648375110d003649188bb096627040994009844a1712003c627126a173a002c5dd097a17a2001c0090f32003442980a3000a000c006836f100a214c42d83630c22002406d4005800a20fc0078007030d003e0068120800f000c40280090f32009c02b801110ae001c006885304b2001441f84d10a96044c0c840078026216400382ad00360034429801110ae0c14185800f0fb9004e0088857001a214c004879905a2176c00f84d109a60f742a5801305f208d442e400d800e097448680090f32217c0068859106600743ee809d0006201404f80090f3206fc26884f70191003641980090f32217c16e8003100a009c04a805309a213dc2234009800e004442b800d10b2216c00a825d05c6217c16c8009061200d404187dc8013001c00a82e304ba00241dd803a8013002400b885c8013001c00a82e310b60974002883f10662434010801110ae003442c8325000620141ef8a310d6206a4399850107820ea42ba85850e7220e419e83a3015e023c00489f4802f00140ef401590b6003442c801110ae000c402885300620964166830706c609e42a9858310be04dc0e483a4801b001c1728005107e00344c6889d007200542d981f902820c840858a32802b0f041dd834a801b20cc0068003100a216c42983630022215c12c8031000e0b94002883f10be12cc16980150fba0c2c13c854d09ee28c40c34015928a0f0409b873a801b000c402885b10a60d8c008885704b200c400382e5000a20fc075800d023e20cc1a5809f060a02c427a855510be0b4c13c400d80060f0c402885b10a60d8c00382e501761842004c0fb0fb9001e419885510b60ddc00188050022215c22385010ac207ac5164005800a001c42c800d01320f8c3ee801510a6005c182894d01d604642898025000e216400687dd002a214c00b8305129a0024008885704ba0f0c01a4017802e20ca012c00710b22154052801110ae096c471800710b200a413e4017800e001442c83e30132009400b84fb0a26245a00bc003100a027c00a88530012005c002402580062014003800510b20f8c04c801110ae0cbc19f857109f628c442d4017888e271c1b8890310a900560048007001a1f74002885907c6004442b832f0006201412c8307003e1e640e880210062026419e85710ae6154428a8279023202bc07582670d610026002800710b20f8c04c801110ae0cbc0018805056e0024429803104b20c1c19e85710aa2289442d4009802e215415b8007001a1f74002885907c6000c40282e30f3200240698014802f))) (q (q (ReplayFast.packedGroup 4 0x6400e89750b3a0fd4145857d13ae1eac01680f1140d00664eb8019003e09d40f6401d8e5a230c09c89d70032007c017802b076600440e3819f034a060c034801d1222002a00cc9d700420ecc008803113aa00cc1de83bb11de0d5400c4033877623bc0578a0680631cb41a2802b005f04ec0de402d86aa063a00ec3f505ee261c13982948003000400e402b8002284200cc0010269002e0008756800f10e400f400193b225dc0018383000e039c0a880190b6e165c000802b013604e4205846f0a6200840f2800a80570f0c0738977093e23bc0a880190b6e165c015813903e6130c0008402805700642db85770056007c017802d002100be00083b90135000624f80010e5900b605489e8800300040e3891113b100ae17680018002093c09d88ea8003008407380190b6e14c42cb8151000205540054029871a007a00ac3bd13ad00460088029002a26bc38b402980221802013c275003d004625e8010804b12f400d4007896e001a011c64f097a181200fc30f135e17e200dc70d0eba007c00d8398803f000c00f82170e1d007e010870900361c2c21b849f0d0a1a9405a815712ce16dc00c401b924626ea00cc4b70986130438f81510002006426184b7034612a41dd82208033130c25b801907761c4400d87688033130c0a88001096e) (ReplayFast.packedGroup 3 0xfcc0e58019005a18340e2800306a214bc00a85d2805b008c1f9848f097a0d4c0e580190b7211cc2ec82770b6a18a2011c01d00321d62000c0010032008a014c0190052057c2f6400580320012000c001001d00960058024801f006425c4009800212f425d86050012180a006c00d001d00563af800d840e0052000c00d0001002600480008057248c0004029843a000200fc705003b247c0004019935e000200ac4b30001000e1a9848b09990006396800113ae000c19840118052009c151400b84c20eec00584bb097a26bc301400b8776002c4d7864c8017131c4d7860c8003275c461808700220054005800103da)) (q (ReplayFast.packedGroup 2 0x1a3a004c0090016007a004c0130002000c00380050052009c006800f00320022009c019003a1902001c023005a00041f980050052072c007801900260d4c1c5802f000612f42978603002a0d442e9402f801e0064002860d0c9a0d442dc85d88027002c00c8012805b002c000802900320014009800f0046) (ReplayFast.packedGroup 1 0x4200ac00184bd003200043294003800200ac00c86068003001401481cb0002000c00380090022002c1f9800f083a006c01280170732)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15881 : (runProg 6 (evenMask 217) (s15881,get4 s15881 0) p15881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h75 h79 h84 h96 h108 h110 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s15881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7079,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1390 u75 75),(R u121 Z2548 121),(R (R Z4830 u12 12) u96 96)⟩,⟨⟨(R u7 Z306 7),(R Z7823 u108 108),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1744,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5220⟩,⟨(R u110 Z691 110),(R (R Z1922 u69 69) u117 117),Z3430,(R Z5606 u96 96)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z2237 u75 75) u108 108),Z3725,(R (R Z5871 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7155,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1434 84),Z2620,(R Z4850 u12 12)⟩,⟨(R u1 Z392 1),Z1789,(R u64 Z3088 64),Z5338⟩,⟨(R (R Z810 u72 72) u96 96),(R u110 Z1968 110),Z3506,(R Z5641 u96 96)⟩,⟨(R Z1125 u118 118),(R Z2266 u12 12),Z3793,Z6858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7446,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1571,(R Z2689 u20 20),(R (R Z4875 u12 12) u127 127)⟩,⟨Z490,Z1823,(R u64 (R u62 Z3276 62) 64),(R Z5411 u127 127)⟩,⟨(R u84 Z894 84),Z2055,Z3594,Z5678⟩,⟨(R Z1205 u20 20),(R u126 (R u110 Z2391 110) 126),Z3881,Z6890⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7596,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1694 65),Z2914,Z4964⟩,⟨Z609,Z1845,Z3380,Z5486⟩,⟨(R u84 Z947 84),Z2136,Z3651,(R Z5773 u127 127)⟩,⟨Z1282,Z2461,(R Z4788 u12 12),Z6992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7128,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1395,(R (R Z2581 u54 54) u58 58),(R (R Z4835 u12 12) u96 96)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z7844 u108 108) u116 116),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1752,(R u57 Z3022 57),(R (R Z5246 u96 96) u127 127)⟩,⟨(R u79 (R u71 Z739 71) 79),Z1928,Z3454,(R Z5611 u96 96)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z2241 u75 75),Z3738,Z6716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7163 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1447,Z2656,(R (R Z4858 u12 12) u127 127)⟩,⟨(R u65 Z422 65),Z1799,(R Z3095 u58 58),(R Z5344 u96 96)⟩,⟨(R u1 Z823 1),(R u7 Z1986 7),Z3547,(R (R Z5648 u96 96) u117 117)⟩,⟨(R u7 Z1135 7),Z2310,Z3806,(R Z6865 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7465,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z4882 u12 12) u127 127)⟩,⟨(R (R Z515 u12 12) u15 15),Z1827,Z3318,(R Z5431 u96 96)⟩,⟨(R u84 Z903 84),Z2073,Z3613,(R Z5692 u127 127)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z2402,(R Z4742 u12 12),Z6894⟩⟩,⟨⟨⟨Z247,Z7736,Z247,Z247⟩,(R u65 Z1701 65),(R u57 Z2940 57),Z4995⟩,⟨(R Z650 u69 69),(R (R Z1865 u108 108) u116 116),Z3386,(R (R Z5505 u117 117) u127 127)⟩,⟨(R u84 Z998 84),(R (R Z2161 u46 46) u58 58),Z3674,(R Z5787 u127 127)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u110 Z2482 110),(R (R Z4798 u12 12) u127 127),Z7009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7134,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1415 u12 12) u20 20),Z2596,(R Z4839 u12 12)⟩,⟨(R u7 Z339 7),Z1762,(R u57 Z3034 57),Z5283⟩,⟨(R u79 (R u71 Z751 71) 79),(R (R Z1949 u46 46) u54 54),Z3470,(R (R Z5616 u96 96) u127 127)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z2247,Z3757,Z6742⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7170 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1495 u94 94) u125 125),(R Z2662 u116 116),(R Z4863 u12 12)⟩,⟨(R Z462 u12 12),(R Z1815 u67 67),(R (R (R Z3121 u108 108) u116 116) u122 122),Z5356⟩,⟨(R u65 Z851 65),(R u7 Z1993 7),Z3564,(R (R Z5652 u96 96) u127 127)⟩,⟨(R u7 Z1143 7),Z2336,Z3837,(R (R Z6879 u108 108) u116 116)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z7588,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1623,Z2836,(R (R Z4894 u12 12) u117 117)⟩,⟨Z583,Z1831,Z3351,(R Z5435 u96 96)⟩,⟨Z910,(R (R Z2081 u72 72) u103 103),Z3635,Z5715⟩,⟨(R u121 Z1268 121),Z2413,(R (R Z4750 u12 12) u127 127),Z6898⟩⟩,⟨⟨⟨Z270,(R Z7799 u108 108),Z270,Z270⟩,Z1723,(R u57 Z2947 57),Z5019⟩,⟨Z657,(R (R Z1869 u108 108) u116 116),Z3413,Z5530⟩,⟨(R u84 Z1004 84),Z2189,Z3691,(R Z5806 u127 127)⟩,⟨(R Z1338 u122 122),Z2507,(R Z4811 u12 12),(R Z7043 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7148 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1424,(R (R Z2611 u118 118) u122 122),(R Z4844 u12 12)⟩,⟨(R u7 Z343 7),Z1773,(R u121 Z3058 121),Z5317⟩,⟨(R (R Z780 u12 12) u15 15),Z1957,Z3498,(R (R Z5631 u96 96) u127 127)⟩,⟨Z1103,Z2254,Z3778,Z6808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7322,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1557,Z2669,(R Z4869 u12 12)⟩,⟨Z480,Z1819,(R u64 (R u62 Z3266 62) 64),Z5388⟩,⟨Z864,Z2030,Z3570,Z5665⟩,⟨(R u7 Z1149 7),(R u126 (R u110 Z2384 110) 126),Z3861,Z6886⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z7592,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u1 Z1666 1),Z2878,(R (R Z4903 u12 12) u127 127)⟩,⟨(R (R Z595 u75 75) u108 108),Z1835,Z3357,Z5462⟩,⟨(R Z941 u20 20),(R u121 Z2112 121),Z3644,Z5754⟩,⟨(R u121 Z1276 121),(R u79 Z2434 79),(R (R Z4783 u12 12) u127 127),Z6939⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z7810 u116 116),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1734,(R u121 Z2957 121),(R Z5046 u127 127)⟩,⟨Z679,Z1893,Z3424,(R Z5589 u96 96)⟩,⟨(R u84 Z1013 84),Z2207,Z3710,(R Z5837 u127 127)⟩,⟨Z1347,(R u121 Z2535 121),(R (R Z4826 u12 12) u96 96),Z7061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7085,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1391 u75 75),(R Z2556 u117 117),(R (R Z4831 u12 12) u96 96)⟩,⟨⟨(R u7 Z309 7),(R Z7825 u116 116),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1746,(R u57 Z3019 57),(R Z5221 u127 127)⟩,⟨(R u110 Z693 110),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3441,(R (R Z5607 u96 96) u127 127)⟩,⟨Z1023,(R (R Z2238 u75 75) u108 108),Z3729,(R Z5872 u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7156 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u84 Z1435 84),Z2623,(R Z4852 u12 12)⟩,⟨(R u1 Z398 1),Z1790,(R u64 Z3089 64),(R Z5341 u96 96)⟩,⟨Z811,(R Z1973 u118 118),Z3519,(R (R Z5642 u96 96) u127 127)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z2267 u12 12),Z3800,(R Z6859 u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7451 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1574 u15 15),(R Z2690 u20 20),(R Z4876 u12 12)⟩,⟨Z491,Z1824,(R u64 (R u62 Z3277 62) 64),(R (R Z5414 u117 117) u127 127)⟩,⟨Z899,Z2067,Z3606,(R Z5679 u127 127)⟩,⟨(R Z1207 u20 20),(R u126 (R u110 Z2393 110) 126),(R Z4735 u12 12),Z6891⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7648 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1695 65),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4965 u127 127)⟩,⟨(R Z620 u15 15),Z1848,Z3382,Z5497⟩,⟨(R u84 Z952 84),Z2151,Z3661,Z5777⟩,⟨Z1288,Z2463,(R Z4790 u12 12),Z6994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7130,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1398,(R (R Z2582 u54 54) u58 58),(R (R Z4836 u12 12) u96 96)⟩,⟨(R u7 Z335 7),Z1754,(R u57 Z3030 57),Z5256⟩,⟨(R u79 (R u71 Z740 71) 79),Z1931,Z3456,(R Z5612 u96 96)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z2243,Z3752,Z6732⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1469 u30 30) u61 61),Z2658,(R Z4859 u12 12)⟩,⟨(R u65 Z430 65),Z1805,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z5348 u96 96) u117 117)⟩,⟨(R u65 Z840 65),(R u7 Z1987 7),Z3548,(R (R (R Z5649 u96 96) u117 117) u127 127)⟩,⟨(R u7 Z1137 7),(R (R Z2316 u46 46) u61 61),Z3823,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1611,(R (R Z2741 u54 54) u61 61),(R Z4887 u12 12)⟩,⟨(R Z517 u12 12),Z1828,Z3322,(R Z5432 u96 96)⟩,⟨(R u84 Z904 84),(R (R Z2078 u72 72) u103 103),Z3620,Z5696⟩,⟨(R u57 Z1239 57),Z2404,(R Z4744 u12 12),Z6895⟩⟩,⟨⟨⟨Z267,(R Z7737 u108 108),Z267,Z267⟩,(R u65 Z1703 65),(R u57 Z2941 57),Z5000⟩,⟨Z652,(R Z1866 u108 108),Z3388,(R Z5508 u127 127)⟩,⟨(R u84 Z999 84),(R (R Z2162 u46 46) u58 58),Z3675,(R Z5788 u127 127)⟩,⟨(R (R Z1314 u30 30) u58 58),Z2489,(R Z4799 u12 12),Z7010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7135 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1419 u12 12) u20 20),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4840 u12 12)⟩,⟨(R u7 Z340 7),Z1763,(R u121 Z3046 121),Z5305⟩,⟨(R u79 (R Z754 u75 75) 79),Z1951,Z3471,(R Z5623 u96 96)⟩,⟨Z1076,Z2248,Z3763,(R Z6758 u75 75)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7217 u75 75),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1496 u94 94) u125 125),(R Z2663 u116 116),(R Z4866 u12 12)⟩,⟨Z467,(R (R Z1816 u67 67) u103 103),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z5361⟩,⟨(R u65 Z853 65),(R u7 Z1995 7),Z3566,Z5656⟩,⟨(R u7 Z1145 7),(R u126 (R u110 Z2377 110) 126),Z3840,(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7589,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u64 Z1625 64),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z4897 u12 12) u127 127)⟩,⟨Z589,Z1832,Z3352,(R Z5441 u96 96)⟩,⟨Z915,(R u57 Z2086 57),Z3637,Z5730⟩,⟨(R u121 Z1270 121),(R Z2423 u15 15),(R (R Z4771 u12 12) u96 96),(R Z6899 u116 116)⟩⟩,⟨⟨⟨Z293,(R Z7801 u116 116),Z293,Z293⟩,Z1724,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5027⟩,⟨Z663,(R (R Z1870 u108 108) u116 116),Z3415,Z5549⟩,⟨(R u84 Z1007 84),Z2194,Z3692,Z5809⟩,⟨(R (R Z1340 u94 94) u122 122),(R u57 Z2509 57),(R (R Z4812 u12 12) u127 127),(R Z7046 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7150 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1428 84),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4845 u12 12) u117 117)⟩,⟨(R u7 Z344 7),Z1779,(R u121 Z3059 121),Z5318⟩,⟨(R (R Z783 u12 12) u15 15),(R u110 Z1959 110),Z3501,(R Z5632 u96 96)⟩,⟨Z1105,Z2256,Z3780,Z6812⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7355,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1558,Z2671,(R Z4871 u12 12)⟩,⟨Z482,Z1820,(R u64 (R u62 Z3267 62) 64),Z5395⟩,⟨Z882,Z2035,Z3585,Z5670⟩,⟨Z1182,(R u126 (R u110 Z2386 110) 126),Z3866,Z6887⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z7593 u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u1 Z1672 1),Z2884,(R Z4936 u127 127)⟩,⟨(R (R Z596 u75 75) u108 108),Z1836,Z3359,(R Z5463 u127 127)⟩,⟨(R Z942 u20 20),(R u121 Z2121 121),Z3645,Z5759⟩,⟨(R u121 Z1277 121),(R (R Z2448 u103 103) u127 127),(R Z4784 u12 12),Z6951⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z7812 u108 108),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1735,(R u121 Z2961 121),(R Z5052 u117 117)⟩,⟨Z680,(R (R Z1919 u69 69) u103 103),Z3425,(R Z5591 u96 96)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2226,Z3712,(R Z5852 u127 127)⟩,⟨Z1349,(R u121 Z2541 121),(R (R Z4827 u12 12) u96 96),Z7075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7097,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1392 u75 75),Z2560,(R (R Z4832 u12 12) u96 96)⟩,⟨⟨(R u7 Z312 7),(R (R Z7828 u108 108) u116 116),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1749,(R u57 Z3020 57),(R Z5237 u96 96)⟩,⟨(R u110 Z696 110),Z1924,Z3443,(R Z5608 u96 96)⟩,⟨Z1032,(R (R Z2239 u75 75) u108 108),Z3732,Z6713⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7158,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1440 84),Z2651,(R Z4854 u12 12)⟩,⟨(R u65 Z418 65),Z1793,(R u64 Z3090 64),(R Z5342 u96 96)⟩,⟨(R u1 Z814 1),(R u7 Z1981 7),Z3531,(R Z5645 u96 96)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z2268 u12 12),Z3801,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7463,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1578 u15 15),(R Z2691 u20 20),(R Z4878 u12 12)⟩,⟨Z492,Z1825,(R u64 (R u62 Z3279 62) 64),(R Z5417 u127 127)⟩,⟨(R u84 Z901 84),Z2068,Z3610,Z5685⟩,⟨(R Z1208 u20 20),(R u126 (R u110 Z2394 110) 126),(R (R Z4738 u12 12) u96 96),Z6892⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7652,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1698 65),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4989 u96 96)⟩,⟨(R Z621 u15 15),Z1851,Z3384,(R Z5498 u127 127)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z2157 u46 46) u58 58),Z3663,Z5781⟩,⟨(R (R Z1310 u30 30) u58 58),Z2472,(R Z4794 u12 12),(R Z6999 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7131,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1401,(R (R Z2585 u54 54) u58 58),(R (R (R Z4837 u12 12) u96 96) u127 127)⟩,⟨(R u7 Z336 7),Z1759,(R u57 Z3032 57),Z5275⟩,⟨(R u79 (R u71 Z745 71) 79),Z1937,Z3458,(R Z5614 u96 96)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z2244,Z3754,Z6733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7167 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1484,Z2659,(R Z4861 u12 12)⟩,⟨Z440,(R (R Z1813 u67 67) u103 103),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5350 u96 96)⟩,⟨(R u65 Z843 65),(R u7 Z1990 7),Z3550,(R Z5650 u96 96)⟩,⟨(R u7 Z1139 7),(R (R Z2320 u46 46) u61 61),Z3830,(R Z6874 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1612,(R (R Z2744 u54 54) u61 61),(R (R Z4888 u12 12) u127 127)⟩,⟨(R (R Z518 u12 12) u15 15),Z1829,Z3323,(R Z5433 u96 96)⟩,⟨(R u84 Z905 84),(R (R Z2079 u72 72) u103 103),Z3632,(R Z5703 u117 117)⟩,⟨(R u57 Z1242 57),Z2407,(R Z4746 u12 12),Z6896⟩⟩,⟨⟨⟨Z268,Z7738,Z268,Z268⟩,(R u65 Z1704 65),(R u57 Z2945 57),Z5010⟩,⟨Z653,(R Z1867 u116 116),Z3390,(R Z5519 u96 96)⟩,⟨(R u84 Z1001 84),(R u110 Z2180 110),Z3677,Z5794⟩,⟨(R (R Z1336 u94 94) u122 122),(R u110 Z2495 110),(R (R Z4800 u12 12) u96 96),(R Z7020 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7146,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z1422 84),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4841 u12 12)⟩,⟨(R u7 Z341 7),Z1764,(R u121 Z3047 121),(R Z5312 u127 127)⟩,⟨Z758,(R u110 Z1952 110),Z3472,(R (R Z5624 u96 96) u127 127)⟩,⟨Z1077,Z2250,Z3775,(R (R Z6762 u75 75) u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7276 u75 75) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1498 u94 94) u125 125),(R Z2664 u116 116),(R (R Z4867 u12 12) u127 127)⟩,⟨Z469,(R (R Z1817 u67 67) u103 103),Z3231,Z5371⟩,⟨(R u65 Z854 65),(R u7 Z1996 7),Z3568,Z5661⟩,⟨(R u7 Z1146 7),(R u126 (R u110 Z2380 110) 126),Z3854,(R Z6884 u75 75)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7590,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1659,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4899 u12 12) u117 117)⟩,⟨(R Z593 u75 75),Z1833,Z3353,(R (R Z5442 u96 96) u127 127)⟩,⟨(R Z938 u20 20),(R u57 Z2089 57),Z3641,Z5741⟩,⟨(R u121 Z1271 121),(R Z2426 u15 15),(R Z4774 u12 12),Z6900⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7808 u108 108),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1726,(R u121 Z2955 121),Z5034⟩,⟨(R Z673 u30 30),Z1873,Z3420,(R Z5586 u127 127)⟩,⟨(R u84 Z1008 84),Z2196,Z3696,(R Z5816 u127 127)⟩,⟨Z1341,(R u57 Z2512 57),(R (R Z4813 u12 12) u96 96),(R (R Z7051 u75 75) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1429 84),Z2613,(R Z4847 u12 12)⟩,⟨Z387,Z1787,(R u121 Z3060 121),Z5319⟩,⟨(R u79 Z791 79),Z1963,Z3503,(R Z5636 u96 96)⟩,⟨Z1114,Z2259,Z3782,Z6839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7360 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1560,Z2674,(R (R Z4872 u12 12) u117 117)⟩,⟨Z488,Z1821,(R u64 (R u62 Z3268 62) 64),(R Z5407 u127 127)⟩,⟨(R u84 Z891 84),Z2052,Z3586,(R Z5671 u127 127)⟩,⟨(R Z1203 u20 20),(R u126 (R u110 Z2388 110) 126),Z3868,Z6888⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7594,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u65 Z1689 65),Z2885,Z4950⟩,⟨(R (R Z597 u75 75) u108 108),Z1837,Z3373,Z5471⟩,⟨Z943,(R u121 Z2123 121),Z3647,(R Z5760 u127 127)⟩,⟨(R u121 Z1279 121),Z2454,(R (R Z4786 u12 12) u96 96),Z6961⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7813 u108 108) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1736,(R u121 Z2962 121),(R (R Z5053 u117 117) u127 127)⟩,⟨Z683,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3427,(R Z5596 u96 96)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2232,Z3713,(R Z5862 u127 127)⟩,⟨Z1358,(R u121 Z2542 121),(R (R Z4828 u12 12) u96 96),Z7077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7118,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1394,Z2576,(R (R Z4833 u12 12) u96 96)⟩,⟨⟨(R u7 Z316 7),(R Z7830 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1750,(R u57 Z3021 57),(R Z5245 u96 96)⟩,⟨(R u79 (R u71 Z733 71) 79),Z1925,Z3445,(R Z5610 u96 96)⟩,⟨Z1046,(R (R Z2240 u75 75) u108 108),Z3733,Z6715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7161 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1443 u96 96),Z2655,(R Z4857 u12 12)⟩,⟨(R u65 Z421 65),Z1794,Z3091,(R Z5343 u96 96)⟩,⟨(R u1 Z817 1),(R u7 Z1984 7),Z3545,(R (R Z5646 u96 96) u127 127)⟩,⟨(R u7 Z1132 7),Z2295,Z3805,Z6864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7464 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u79 Z1591 79),Z2735,(R Z4881 u12 12)⟩,⟨(R (R Z514 u12 12) u15 15),Z1826,(R u64 (R u62 Z3280 62) 64),Z5429⟩,⟨(R u84 Z902 84),Z2070,Z3611,Z5691⟩,⟨(R u84 Z1221 84),Z2401,(R Z4739 u12 12),Z6893⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7661,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1700 65),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4990 u96 96) u127 127)⟩,⟨(R Z625 u15 15),Z1857,Z3385,Z5501⟩,⟨(R u84 Z997 84),(R (R Z2159 u46 46) u58 58),Z3671,(R Z5784 u117 117)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u64 Z2473 64),(R Z4797 u12 12),Z7001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7133 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1407,(R (R Z2586 u54 54) u58 58),(R Z4838 u12 12)⟩,⟨(R u7 Z338 7),Z1760,(R u57 Z3033 57),(R Z5276 u127 127)⟩,⟨(R u79 (R u71 Z746 71) 79),(R (R Z1945 u46 46) u54 54),Z3469,(R Z5615 u96 96)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2245,Z3756,Z6738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7168 u108 108) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1487,(R Z2661 u116 116),(R Z4862 u12 12)⟩,⟨Z459,(R (R Z1814 u67 67) u103 103),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5351 u96 96) u127 127)⟩,⟨(R u65 Z849 65),(R u7 Z1992 7),Z3563,(R (R Z5651 u96 96) u127 127)⟩,⟨(R u7 Z1141 7),Z2332,Z3833,(R Z6876 u116 116)⟩⟩,⟨⟨⟨Z141,Z7578,Z141,Z141⟩,Z1614,Z2825,(R (R Z4893 u12 12) u127 127)⟩,⟨(R Z519 u15 15),Z1830,Z3326,(R Z5434 u96 96)⟩,⟨(R u84 Z906 84),(R (R Z2080 u72 72) u103 103),Z3633,(R Z5707 u127 127)⟩,⟨(R u121 Z1265 121),Z2412,(R Z4749 u12 12),(R Z6897 u108 108)⟩⟩,⟨⟨⟨Z269,Z7798,Z269,Z269⟩,Z1712,(R u57 Z2946 57),(R Z5011 u127 127)⟩,⟨Z654,(R (R Z1868 u108 108) u116 116),Z3412,(R (R Z5520 u96 96) u127 127)⟩,⟨(R u84 Z1002 84),(R (R Z2186 u108 108) u122 122),Z3689,Z5800⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z2505 u108 108) u128 128),(R Z4801 u12 12),(R Z7025 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7147,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1423,(R (R Z2610 u116 116) u122 122),(R Z4842 u12 12)⟩,⟨(R u7 Z342 7),Z1765,(R u121 Z3048 121),Z5316⟩,⟨(R (R Z779 u12 12) u15 15),Z1954,Z3475,(R Z5630 u96 96)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2253,Z3776,Z6764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7300,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1554,Z2668,(R Z4868 u12 12)⟩,⟨Z479,Z1818,(R u64 (R u62 Z3265 62) 64),Z5380⟩,⟨(R u65 Z856 65),(R u7 Z1997 7),Z3569,Z5663⟩,⟨(R u7 Z1148 7),(R u126 (R u110 Z2382 110) 126),Z3859,Z6885⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z7591,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u1 Z1663 1),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z4902 u12 12) u127 127)⟩,⟨(R (R Z594 u75 75) u108 108),Z1834,Z3355,Z5452⟩,⟨(R Z940 u20 20),(R u57 Z2095 57),Z3642,(R Z5752 u127 127)⟩,⟨(R u121 Z1274 121),Z2428,(R Z4782 u12 12),Z6925⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z7809,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1729,(R u121 Z2956 121),Z5045⟩,⟨(R (R Z678 u30 30) u46 46),Z1879,Z3422,(R Z5588 u96 96)⟩,⟨(R u84 Z1010 84),Z2198,Z3708,Z5826⟩,⟨Z1346,(R u57 Z2518 57),(R (R Z4825 u12 12) u127 127),Z7058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7154 u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1430,Z2619,(R (R Z4848 u12 12) u127 127)⟩,⟨(R u1 Z389 1),Z1788,Z3071,(R Z5326 u127 127)⟩,⟨Z797,(R u110 Z1965 110),Z3505,(R (R Z5637 u96 96) u127 127)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z2264 u12 12),Z3783,Z6856⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7413,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1566,Z2680,(R Z4874 u12 12)⟩,⟨Z489,Z1822,(R u64 (R u62 Z3275 62) 64),Z5410⟩,⟨(R u84 Z892 84),Z2054,Z3593,Z5673⟩,⟨(R Z1204 u20 20),(R u126 (R u110 Z2390 110) 126),Z3875,Z6889⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z7595 u116 116),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R u65 Z1692 65),Z2897,(R Z4953 u96 96)⟩,⟨Z599,Z1838,Z3375,Z5479⟩,⟨(R u84 Z945 84),(R u121 Z2125 121),Z3649,Z5772⟩,⟨(R u121 Z1280 121),Z2459,(R Z4787 u12 12),Z6975⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7821 u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1741,(R u121 Z2963 121),(R Z5056 u127 127)⟩,⟨Z689,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3428,(R (R Z5597 u96 96) u127 127)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2236 u108 108),Z3715,(R Z5868 u127 127)⟩,⟨(R Z1388 u75 75),(R u121 Z2547 121),(R (R Z4829 u12 12) u96 96),(R Z7078 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15881 ok15881)
