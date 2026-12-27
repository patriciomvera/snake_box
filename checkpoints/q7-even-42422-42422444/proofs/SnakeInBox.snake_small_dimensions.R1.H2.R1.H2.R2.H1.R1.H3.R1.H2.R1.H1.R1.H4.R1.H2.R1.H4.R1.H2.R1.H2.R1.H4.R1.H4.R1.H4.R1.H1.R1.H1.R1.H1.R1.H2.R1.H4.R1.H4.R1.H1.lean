import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s41472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 87046201075363972919787536) (lf 136347495268392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219358924836) (lf 7674566193072293806102) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 14630469676) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 666607519493423112) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 7231871364596804927524) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 12214919222) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 7305658325498614562824) (lf 6107603027) (lf 6107603027)) (node (lf 16712016057) (lf 936849889374634032) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893321) (lf 136348502523980) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 100062672289846) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 7305649320498383061004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277083))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 900819985864507432) (lf 1335331) (lf 1335331)) (node (lf 954873085387358340) (lf 1008926169741606988) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805324288199) (lf 8560145016600784257046) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 109956263641132) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921925) (lf 7674476113383164837896) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040730801) (lf 882806693040783396) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 819276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509764628) (lf 891813890416492552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203773386943) (lf 1044942878038360132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550660251) (lf 1144037459715145824) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 7379562422871689527354) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701915) (lf 7674737324360576057356) (lf 69825498701915) (lf 69825498701915)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404677) (lf 954873077803057192) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486430125394151096454) (lf 8265123246295321624660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6493992592248802672672) (lf 1908841) (lf 1908841))) (node (node (lf 647199) (lf 837753102634795032) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1035951066443415596) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 828744803935240200) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674638259462424887334) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 1008906381149601846) (lf 14295441557) (lf 14295441557)) (node (lf 135801968320663) (lf 136354072559706) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161600663) (lf 7453376393276635529224) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 7453376426261984362564) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 1144016568390025274) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070879) (lf 8560027921910960783380) (lf 14967070879) (lf 14967070879)) (lf 3326257))) (node (node (node (lf 7231862348606289805445) (lf 3441003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 123152013983784) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147973) (lf 1117012562409193562) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 882806692772347936) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 102263909990440) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 8191075019440519381000) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 8560226090190170095654) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1144016568994218042) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261784) (lf 139654620758136) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711950549) (lf 6272559594774731063308) (lf 16711950549) (lf 16711950549)) (lf 3244303)) (node (node (lf 12819095707) (lf 8265042148516679974936) (lf 12819095707) (lf 12819095707)) (node (lf 106115221553312) (lf 1035933474257403968) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321377) (lf 1071957876316946452) (lf 15101321377) (lf 15101321377)) (lf 3522881)))) (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 13422362664) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734143692867) (lf 1008916274405441608) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 7231862349700968775702) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940892388331929636) (lf 868396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 58829174317131) (lf 909801899371872264) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114718439) (lf 828755800930730020) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 13422395464) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 8781397851398063046664) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 8191237171017337569328) (lf 1007707) (lf 1007707))) (node (node (lf 101715094446217) (lf 1008922874092453972) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956063) (lf 954863183674900534) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060489244874) (lf 7453232280287582666764) (lf 122060489244874) (lf 122060489244874)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 1144014369366392872) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 1144034160575987788) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 8560172038198548529174) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 116553870311468) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 6051198663690790535176) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638077617) (lf 999900283352629284) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013723795) (lf 868359) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 17046683724) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 1044936277747367944) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203706269886) (lf 999907981276201030) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14698373275) (lf 1117019160485757030) (lf 14698373275) (lf 14698373275)) (node (lf 140200686117039) (lf 7822320309438543102010) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357382577569822) (lf 7305586274501646270484) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (node (lf 11074289796) (lf 1117002666804314152) (lf 11074289796) (lf 11074289796)) (node (lf 40136939708425) (lf 1008922871475208276) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 8560027928508030550048) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187975) (lf 981868290710913048) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8559964864919107715080) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 102263910137914) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 15033253984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 8781541966586139164680) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 8191291225207982391364) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 9372062984415078187066) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 7231871355800711905300) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 126450683117608) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 8560145022098342395936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 126452897726504) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 6493992579054663139336) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 8560081977201117233194) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 954873081494143048) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 7379562420672666271798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950537) (lf 7231790286609372577804) (lf 16711950537) (lf 16711950537)) (lf 3195157)) (node (node (lf 14966841503) (lf 83569595219992) (lf 14966841503) (lf 14966841503)) (node (lf 6644342851) (lf 954873077803089992) (lf 6644342851) (lf 6644342851)) (node (lf 1859683) (lf 7674728321559367811092) (lf 1859683) (lf 1859683)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 15100813465) (lf 15033172008) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 1035937872572366920) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 7305703369191469744150) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900803497552822404) (lf 3375485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 1144014369366392876) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 666609718919331852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718383) (lf 8560054952304818077732) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 622603) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 13422592072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 7674611221371986198536) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 882809992917844030) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780617) (lf 1008926172627337306) (lf 10805780617) (lf 10805780617)) (node (lf 69823216672815) (lf 1035927976699265078) (lf 69823216672815) (lf 69823216672815)) (node (lf 999919527894007962) (lf 828759097855049740) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1035930175722176552) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 1117015860944044108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 6272631660065350516762) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 79174300680324) (lf 9060319243) (lf 79174300680324) (lf 79174300680324)) (node (lf 1351106279510458380) (lf 139646433067052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12249052438445024641036) (lf 7010429355525432049672) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974947) (lf 7674728330355460833316) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 16643981323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 7674701293364533772296) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139))) (node (node (lf 10805797005) (lf 837753097467265048) (lf 10805797005) (lf 10805797005)) (node (lf 140200551866543) (lf 900822187169611834) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195679) (lf 7231844334202947633172) (lf 123710025195679) (lf 123710025195679)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 6711509032) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1144030862041186388) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 7305658338692754096160) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7674539163777948139528) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1044936279760633894) (lf 958565) (lf 958565))) (node (node (lf 10256632912558071889926) (lf 981886982677020730) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136902151184567) (lf 868452) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745049) (lf 8781587002582412951560) (lf 1745049) (lf 1745049)) (node (lf 3178765) (lf 8191291226307494019142) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 10201415704) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 900825485301841984) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 7231916391796985692180) (lf 53332689952801) (lf 53332689952801)) (lf 3162431))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 139646433312808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399365) (lf 1144037459110953056) (lf 14027399365) (lf 14027399365)) (node (lf 13355992207350703931434) (lf 8560172043696106668064) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 3288473609) (lf 139646432772107) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 136351925076026) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 7305649318299359805448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 7674701312056231444522) (lf 2023655) (lf 2023655))) (node (node (lf 1261025489527668744) (lf 109960223293512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911276699) (lf 7822320307239519846454) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 53328528793625) (lf 83569998069784) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277955) (lf 1035937872303718472) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 8191246162823429537812) (lf 6913024035) (lf 6913024035)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 16643981352) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681079912863791333380) (lf 116554944118860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 936849887629803542) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 3473789) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1144016568389681196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 5460866824533992112136) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958097) (lf 7305703376888051138596) (lf 1958097) (lf 1958097))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 139651399532616) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 7674638242969750470664) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544365527102) (lf 891820490707484740) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 123154362826848) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 9371981917422762115126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321749) (lf 909828289194442764) (lf 6510321749) (lf 6510321749)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 105559827677224) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 139646433263692) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 936849887898239002) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253963) (lf 83571943735320) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1008926169741606956) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 8560226089090658467876) (lf 1007699) (lf 1007699))) (node (node (lf 1243006692703223812) (lf 900819985864507399) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 123159932829786) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 7674728314962298044424) (lf 1630359) (lf 1630359)) (node (lf 3293443) (lf 7674737351848366751806) (lf 3293443) (lf 3293443))) (node (node (lf 10738679956) (lf 1035911484024356888) (lf 10738679956) (lf 10738679956)) (node (lf 7084410014100092207262) (lf 981886980462428218) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862863) (lf 6125057704176870785044) (lf 140202833862863) (lf 140202833862863)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1144030862041055272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023300) (lf 9150593986731289870426) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13282128667113555558440) (lf 7231916398394055458848) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433735) (lf 327691) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 12214681654) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 828750301493461000) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8191237165519779430438) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 1035930177937129530) (lf 100615985504407) (lf 100615985504407)) (node (lf 136352328261814) (lf 136354877866086) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040009) (lf 5682263784414951669772) (lf 2040009) (lf 2040009)) (node (lf 3293453) (lf 8781650087062056714310) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 8486340027006813945880) (lf 10805829783) (lf 10805829783)) (node (lf 106115624272048) (lf 105559827775552) (lf 106115624272048) (lf 106115624272048)) (node (lf 12986944728738600452128) (lf 882806691967041556) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 12885426220) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 136347495776356) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 6272640672762163413028) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 119855827861548) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 6494001586253917896712) (lf 14027399313) (lf 14027399313)) (node (lf 1693419988264583272) (lf 7674737340853250474026) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88520954929289) (lf 116557561364556) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454618) (lf 9371846809433940754486) (lf 104466155454618) (lf 104466155454618)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (lf 3424537)) (node (node (lf 53330676293657) (lf 109955994976296) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 8043735289215570313288) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8560226080294565445652) (lf 57731139018789) (lf 57731139018789)) (lf 3490121))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 10805829785) (lf 12214255656) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 981894676641169480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8560009908611962896406) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 15033172012) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 666607519896076296) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538449985582) (lf 7674593222366639472676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715081) (lf 12214951990) (lf 10805715081) (lf 10805715081)) (node (lf 3959840803) (lf 12885770304) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 7674593206973476683784) (lf 6107586627) (lf 6107586627)) (node (lf 136905708339384) (lf 1044936280431722544) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12416393367) (lf 136348770959436) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244535) (lf 8265096208204882935862) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 7674584201973245181964) (lf 122610245066955) (lf 122610245066955)) (lf 3293467))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 100060658843688) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 119853479051340) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288167) (lf 8781505945485701529622) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 102266259726474) (lf 954873077803057196) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535388921869) (lf 8559919828922833928200) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908945) (lf 891813892295540772) (lf 1908945) (lf 1908945))) (node (node (lf 12013707411) (lf 819211) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 15435874380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916741) (lf 909828288926007304) (lf 14295916741) (lf 14295916741)) (node (lf 140204243271902) (lf 1071964475802632260) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14698143899) (lf 126450683117579) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 864793389747929146) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 8560226075896518934540) (lf 69825498701855) (lf 69825498701855)) (lf 3522857))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 109957874253864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 981901273710936148) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 828752502127362080) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 900803497418096664) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 126450683117612) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7231799291609604079624) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 1035927978913873974) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 139652607492186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 7674737322161552801800) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 1035930175990972474) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699612367) (lf 6494001592850987663380) (lf 140202699612367) (lf 140202699612367)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1035951066443415592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1144034160576069722) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 891813892027105312) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842271574581133446) (lf 109960223064104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 12482871354) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8560009900915381501960) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 8560289140584953397286) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 1144019866924613643) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 15101239449) (lf 6493920523659648335884) (lf 15101239449) (lf 15101239449)) (lf 3260687)) (node (node (lf 14966579355) (lf 900803495069286424) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 105560230625344) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 7674701299961603538964) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 622632) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 1035937872303915080) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 828753600967917590) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 684626317392527492) (lf 3539321) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940888539839889416) (lf 16643981356) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829979623499) (lf 936823497136144392) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 7010528450110397169700) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 13422878792) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 828755799051681800) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 7674737344151785357360) (lf 1007675) (lf 1007675))) (node (node (lf 10268876937) (lf 116557293060180) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148527) (lf 981884781036519478) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489244826) (lf 7674593209172499939340) (lf 122060489244826) (lf 122060489244826)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 864793387331960872) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 123152013983820) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7674737329858134196246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 83571943604235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 119852807847980) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 6124985639985762959368) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857454665904) (lf 1044936279626416164) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14161207443) (lf 868363) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1071957875511640072) (lf 1827027) (lf 1827027)) (node (lf 1148553160883421374) (lf 1044943977549987910) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073868947) (lf 1144040758250029158) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 8043681238323460374586) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321435) (lf 7674521155976508391444) (lf 15101321435) (lf 15101321435)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 11074289796) (lf 1144024264971190312) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874311) (lf 1008922871877861460) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 6494001599448057430048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302673) (lf 1008889888475185176) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 828747002958528520) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 954865384644313146) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 136354475212896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 7674755336560062316552) (lf 1843413) (lf 1843413)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 900825483691229248) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 7305658332095684329492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391803))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 7114358824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012103) (lf 1035951066443448416) (lf 15638012103) (lf 15638012103)) (node (lf 58830516477995) (lf 7305793446681575456800) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 126450682626059) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 12483067962) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 828752500516749320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 882806693443436586) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 981894679258415176) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 864791190724673590) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950489) (lf 7305577262904345001996) (lf 16711950489) (lf 16711950489)) (lf 3227925)) (node (node (lf 8191210140627843104918) (lf 954846690597830680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 981894675969966152) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 8191237155624174780436) (lf 6913040483) (lf 6913040483)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 819240) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 1144024264971468872) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 855785094336987158) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827831877675) (lf 102259682132012) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 114361558278224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 828759099465662500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 126457259802696) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 828759097586614280) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 891817192172601406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 1035947770123173978) (lf 12416458905) (lf 12416458905)) (node (lf 96111964126363120197550110) (lf 100062672486454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 8560081960708442816524) (lf 6510321755) (lf 6510321755)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1116994970222805032) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 1144037459110920268) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 6493992588950267789338) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 123154362793995) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 1008922871206674476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 7231790284410349322248) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 8560172045895129923620) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 14227947604) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 8560145008904202862600) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 1044949475108126800) (lf 3227907) (lf 3227907))) (node (node (lf 10403094669) (lf 864774695634141208) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866527) (lf 9371846811632964010042) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321423) (lf 7305631310497920057364) (lf 15101321423) (lf 15101321423)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 126450682921000) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 1117009263874359380) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 7674593220167616217120) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 6051252706886319079432) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1071957877524906022) (lf 958549) (lf 958549))) (node (node (lf 10256632915856673923078) (lf 1008908580172857402) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136901614297241) (lf 16643981412) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843401) (lf 8560289124092278980616) (lf 1843401) (lf 1843401)) (node (lf 3195149) (lf 8560226107782356140102) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 900825485704495168) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332555735073) (lf 7305703368091958116372) (lf 53332555735073) (lf 53332555735073)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1144050653250650152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 1035951066711900256) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176132714901618730) (lf 7674737335355692335136) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5435957257) (lf 1138732) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 7674584199774221926408) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 8560145027595900534826) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 1117002667811340360) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 8265042165009354391606) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 8559955859918876213260) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 53330676293663) (lf 9150620972045170425880) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 109958276939848) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 8560181044298291658772) (lf 15504007363) (lf 15504007363)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 17046683688) (lf 123708011454617) (lf 123708011454617)) (node (lf 116561655931074) (lf 116555346772044) (lf 116561655931074) (lf 116561655931074)) (node (lf 135805726957799) (lf 999900282413105174) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 614411) (lf 3506557) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 900825483422728236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119860593516682) (lf 828739306377019400) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958065) (lf 7674638258362913259556) (lf 1958065) (lf 1958065))) (node (node (lf 3422740499) (lf 14630871130) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 14227767372) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262509879364) (lf 8560081958509419560968) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310388959) (lf 909834889216999492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404224882845061103626) (lf 1035951068658057312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405495) (lf 1116992771199942710) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 936849886958714892) (lf 6510321741) (lf 6510321741)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1035933474257109032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 1144040757645852748) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 7305793443383040573466) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385035) (lf 83565568262155) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 119853479051308) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8559955857719852957704) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8560289139485441769508) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 900819990092513334) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 14630551642) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 8191237149027105013768) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 8560199081786545356862) (lf 3318163) (lf 3318163))) (node (node (lf 10738679948) (lf 10200907800) (lf 10738679948) (lf 10738679948)) (node (lf 9371810785588751548590) (lf 1008908577824047162) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862815) (lf 6493992585651732906004) (lf 140202833862815) (lf 140202833862815)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 119853479051304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532530700077006856) (lf 9371954915616207143002) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196222757367775272) (lf 7305703374689027883040) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695879) (lf 1138728) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7231844327605877866504) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 7674737338654227218470) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 1035930178205564986) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780440) (lf 139653412798566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1646745) (lf 5903624713299868942348) (lf 1646745) (lf 1646745)) (node (lf 3326221) (lf 8781695136252470034526) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 900803493458673688) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272032) (lf 1116998268757835840) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457250336) (lf 891813891221798932) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 13422362668) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 139646433312868) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324303) (lf 6494001601647080685604) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 123154362794028) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 119859653066816) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 828753600028393480) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583272) (lf 8560181056392919564330) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349911) (lf 119856096297036) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155389082) (lf 954863182198439990) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584825608357357961290) (lf 828750301761896460) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162395)) (node (node (lf 10625612834976808763408) (lf 6711246888) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 8265096218100487585864) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170628) (lf 8781587009179482718228) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 12953329823) (lf 12482723880) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 981894677043822664) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 6272631657866327261206) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 819244) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 891787500862357512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584176538181550126) (lf 8191102056431446442020) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 8191102041038283653128) (lf 6107586579) (lf 6107586579)) (node (lf 1040507) (lf 7305793455477668479024) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 981901276059746388) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 954863183272247350) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 8560027917512914272268) (lf 122610245066907) (lf 122610245066907)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 100062269456424) (lf 2885984291) (lf 2885984291)) (node (lf 116561655931012) (lf 119853881704524) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108608413863) (lf 7305793441184017317910) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 102266058326154) (lf 981894675969933356) (lf 102266058326154) (lf 102266058326154)) (node (lf 51132458688581) (lf 5534689829625983565832) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908913) (lf 909828290805055524) (lf 1908913) (lf 1908913))) (node (node (lf 14161191059) (lf 1138788) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 868428) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916693) (lf 936849886690279432) (lf 14295916693) (lf 14295916693)) (node (lf 140204243271870) (lf 909835988728627270) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12550627475) (lf 136348770959460) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 9150449853951027707962) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 828744804740546580) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 11074289796) (lf 1035937872303685672) (lf 11074289796) (lf 11074289796)) (node (lf 44535120453701) (lf 981901274113589332) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 7231862355198526914592) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 83571944030232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 136347495776300) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 1116992772206690358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 15033204832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 8191246156226359771144) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 10201169944) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 9371981919621785370682) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 828753600833699860) (lf 140202699612319) (lf 140202699612319)) (lf 3424567))) (node (node (node (lf 73735) (lf 3506539) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1117015860944044072) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1117012562409242714) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 936849888300892192) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 123154362794024) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 116560715481146) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 6125057697579801018376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 8781650069469870669862) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 109960223096904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 837769592960401462) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711852233) (lf 828743704692031500) (lf 16711852233) (lf 16711852233)) (lf 3293455)) (node (node (lf 12819095703) (lf 9371846792941266337816) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1144019866924908608) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 8560145015501272629268) (lf 15101206689) (lf 15101206689)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 10805780625) (lf 14227767336) (lf 10805780625) (lf 10805780625)) (node (lf 55531042021443) (lf 109958277136456) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 7010510428015306260502) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940892388331929608) (lf 17046683692) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 58829979639883) (lf 936823497538797576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 7305676355290286866468) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 13422362635) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 7231889363602151653384) (lf 1794259) (lf 1794259)) (node (lf 208915397509212) (lf 8560181059691454447664) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12416393365) (lf 1117009265149542484) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 1008906378800791606) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489179290) (lf 828755799320117260) (lf 122060489179290) (lf 122060489179290)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 900822184887795752) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1035951066443415628) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941383) (lf 8560181045397803286550) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887797121270329483274) (lf 9060024331) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055082509) (lf 123151745384492) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 6493920521460625080328) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 1071957877390688292) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 1138794) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 7231979435594699227144) (lf 1728711) (lf 1728711)) (node (lf 3162371) (lf 1071965575314260038) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 136348770959466) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 8265042167208377647162) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 8559964871516177481748) (lf 123710025195727) (lf 123710025195727)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 11074289796) (lf 116553870311464) (lf 11074289796) (lf 11074289796)) (node (lf 44535120453641) (lf 9371954912317672259668) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 828753601639006240) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433745) (lf 83571944226840) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 12214435894) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7231817306008113594376) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84022336846697872777953286) (lf 954865384912748602) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 8191291192222633558024) (lf 1745097) (lf 1745097)) (node (lf 3293449) (lf 8560289157077627813956) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 10201366552) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 8043681241621995257920) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7674593213570546450452) (lf 1843297) (lf 1843297)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 126450951569448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 123152416669792) (lf 13490512009) (lf 13490512009)) (node (lf 13355992209000575549514) (lf 7674728328156437577760) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 126456320278586) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 7010501413119470108680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 909828291207708714) (lf 2089207) (lf 2089207))) (node (node (lf 18143619768329) (lf 1008916276754251848) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104751532957843482) (lf 9150449851752004452406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711753881) (lf 7453151215494289850380) (lf 16711753881) (lf 16711753881)) (lf 3162391)) (node (node (lf 1318945) (lf 981868288362102808) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 1008916274136842312) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 8560172037099036901396) (lf 7181475939) (lf 7181475939)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3293521) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 15435874344) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 981901273039798348) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 882806692101259286) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 102261695397932) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 936856482484977732) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144045712428351662) (lf 7010555471708161441828) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 13422641224) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 7231916385199915925512) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 936853188446388286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393353) (lf 1117012563684425818) (lf 12416393353) (lf 12416393353)) (node (lf 96114251527134608856825886) (lf 1116992771199893558) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241869909) (lf 882806691430170636) (lf 6241869909) (lf 6241869909)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1144016568389681192) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 126450683117644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 828753601236353050) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385041) (lf 126452897726475) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 1117009263874179116) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 7305577260705321746440) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7674737337554715590692) (lf 974899) (lf 974899))) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 136353669906516) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 7305793433487435923464) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 1071971072872398928) (lf 3252619) (lf 3252619))) (node (node (lf 10805747853) (lf 900803493189976088) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833775) (lf 102261292892218) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 7674566191972782178324) (lf 17114603743) (lf 17114603743)) (lf 3522861))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 136347495530536) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 1008926170010091610) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8560036935707285307424) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695883) (lf 327687) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 12214632502) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 6125039683181291503624) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 1008908580441292858) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184537) (lf 17046683748) (lf 136902151184537) (lf 136902151184537)) (node (lf 2040033) (lf 8781695088973470040072) (lf 2040033) (lf 2040033)) (node (lf 3244301) (lf 8781587036667273412678) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 9371846814931498893376) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 7674638249566820237332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277119))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 12214255660) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 126450951569508) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 102263909990444) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206735) (lf 8191093033839028895752) (lf 15101206735) (lf 15101206735)) (node (lf 2023607) (lf 8781505956480817807402) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 1144024265575612488) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 900819987743703094) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 8781316788803793485836) (lf 51133398212635) (lf 51133398212635)) (lf 3293463)) (node (node (lf 35736342700049) (lf 360488) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161584323) (lf 1117002666804346952) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7674755343157132083220) (lf 15504007331) (lf 15504007331)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 837769590141796392) (lf 123708011454609) (lf 123708011454609)) (node (lf 954873085387358340) (lf 1117009263874179148) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777095) (lf 1044936278686892054) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 105558217064492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860392116362) (lf 7231754255613330292744) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040927441) (lf 8560081973902582349860) (lf 16040927441) (lf 16040927441))) (node (node (lf 5570224147) (lf 15033491552) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 14630469708) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 855785093397463048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310388927) (lf 936856486981271620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033136959498) (lf 123154362876000) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691405487) (lf 1144014369366818870) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 7305793435686459179020) (lf 6241820749) (lf 6241820749)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 1144019866924613672) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503777987) (lf 136347495776332) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 8560226083593100328986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647179) (lf 10201653272) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 1117012562409111596) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8781316786604770230280) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 828755801064947750) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 954863185621057590) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 126458467762266) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005383) (lf 8560172030501967134728) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 8560226103384309628990) (lf 3350935) (lf 3350935))) (node (node (lf 10335977612) (lf 100065759117336) (lf 10335977612) (lf 10335977612)) (node (lf 9371810785588751548574) (lf 1035930175722520634) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14967070927) (lf 828752501322055700) (lf 14967070927) (lf 14967070927)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1035947767908483112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 1035947767908565082) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 8560081971703559094304) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 100064618266664) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 7305631303900850290696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 8191246172719034187814) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 102263910383674) (lf 12282175639) (lf 12282175639)) (node (lf 136351858475160) (lf 16643981418) (lf 136351858475160) (lf 136351858475160)) (node (lf 2039961) (lf 6051198665889813790732) (lf 2039961) (lf 2039961)) (lf 3162383)) (node (node (lf 14966595743) (lf 7822320290746845429784) (lf 14966595743) (lf 14966595743)) (node (lf 106115624206496) (lf 9371900858127027437632) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401323032608) (lf 936849887495585812) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 622636) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638077641) (lf 1144050653250650212) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291535) (lf 828753601907441700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 126450682658827) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 123158187999296) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 7010510420318724866056) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 8560226092389193351210) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805780631) (lf 123154631229516) (lf 10805780631) (lf 10805780631)) (node (lf 102816283967642) (lf 1008906378532192310) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584825608357357961242) (lf 7305631306099873546252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195163)) (node (node (lf 10625756950164884619280) (lf 126450682658856) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 954873078876897352) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170596) (lf 828750302432985110) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 12885426216) (lf 15100813471) (lf 15100813471)) (node (lf 42336097181763) (lf 9150566955237920948296) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616103) (lf 828752501456273430) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 15435874348) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 891787501265010696) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 8560036937906308562980) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940553) (lf 12483387450) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 139650862661696) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 8560036922513145774088) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 7674728336952530599984) (lf 1007723) (lf 1007723))) (node (node (lf 10805780629) (lf 981901276328181844) (lf 10805780629) (lf 10805780629)) (node (lf 69823350956087) (lf 8486457137089800208438) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1116992771199516712) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1117012562409111628) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7674728322658879438870) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 1035937872303685676) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712305) (lf 936849888569327652) (lf 1712305) (lf 1712305))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 16643981388) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 999900281473581064) (lf 14295802005) (lf 14295802005)) (node (lf 140204243140798) (lf 936857586492899398) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14698111123) (lf 126450951569419) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117047) (lf 900822185156345914) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357932668928030) (lf 7231799298206673846292) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 1351842) (lf 109958276907048) (lf 1351842) (lf 1351842)) (node (lf 57729259987013) (lf 9150566961834990714964) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 7305649331493499338784) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187979) (lf 954846692946640920) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1144050653250650156) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 7674521149379438624776) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1144014369970962486) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 8560181037701221892104) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 8781541999571487998020) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1144016568390074426) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587343) (lf 7010510426915794632724) (lf 17114587343) (lf 17114587343)) (lf 3522871))) (node (node (node (lf 188423) (lf 3539307) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1144037459110920232) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 1144034160576118874) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076801099) (lf 1044936279357980704) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 126450682626055) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 119859250413626) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 6272631650169745866760) (lf 53331750395921) (lf 53331750395921)) (node (lf 2040055) (lf 828759099868315690) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 109960491532360) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 9150422830154240180278) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711852185) (lf 7010429357724455305228) (lf 16711852185) (lf 16711852185)) (lf 3326223)) (node (node (lf 14966579351) (lf 954846689524023320) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 9372062987713613070400) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 7305793440084505690132) (lf 123709957996704) (lf 123709957996704)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 12953329817) (lf 14630469672) (lf 12953329817) (lf 12953329817)) (node (lf 46734412161093) (lf 1117002666804543560) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 7305658333195195957270) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940892388331913224) (lf 1116992771199516716) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99739700883462732043010058) (lf 666609718516678668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 7453250307880231714852) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252833928) (lf 622599) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 7305676339897124077576) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 8560226095687728234544) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349897) (lf 1144030862645379156) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 1008906379203444790) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410617757850) (lf 8560054939110678544396) (lf 120410617757850) (lf 120410617757850)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 102261292744744) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 123152416637004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 8560226081394077073430) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940485) (lf 100064618266635) (lf 9731940485) (lf 9731940485)) (node (lf 1351106279510458404) (lf 136347495530540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12249052440094493458500) (lf 828743704423596040) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1007735) (lf 7305793448880598712356) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 14227898452) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 7305766411889671651336) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 936859785516154954) (lf 3187075) (lf 3187075))) (node (node (lf 10805797013) (lf 10200875032) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866551) (lf 900822186766958650) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862875) (lf 828750302298767380) (lf 140202833862875) (lf 140202833862875)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 1351812) (lf 119852807847976) (lf 1351812) (lf 1351812)) (node (lf 57729259986953) (lf 1117009263874310228) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 7231871362397781671968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 7305604282303086018568) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 999900283486847014) (lf 991349) (lf 991349))) (node (node (lf 10256524826167014998022) (lf 981886982408585274) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288719513) (lf 15435874404) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040021) (lf 8560226073697495678984) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 7674755370644922777670) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 126454038577176) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8265042170506912530496) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 8781397857995132813332) (lf 53332690051105) (lf 53332690051105)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 1144040757645852712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1117015860944076896) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992209000575549482) (lf 8191237162221244547104) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 2214731785) (lf 136348770959400) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 12483117114) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502292496) (lf 7231862342004387381256) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 1044936280029069354) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619751945) (lf 1008916277022687304) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 900819986133090358) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867118911640) (lf 7674512144379207122956) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3211543)) (node (node (lf 35736342749209) (lf 1035911484024848408) (lf 35736342749209) (lf 35736342749209)) (node (lf 6644359235) (lf 109957874286664) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 7674737328758622568468) (lf 7181492323) (lf 7181492323)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 868392) (lf 15101075617) (lf 15101075617)) (node (lf 97926090784102505085681668) (lf 1008922871206674508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 891813891356016662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1116994970222805036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 936856482887630916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958121) (lf 7231916400593078714404) (lf 1958121) (lf 1958121))) (node (node (lf 3422724115) (lf 14227767307) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 136352864600136) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 1044939579503476798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6789122479188201341064) (lf 1144034161180262490) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96114251527134608588390430) (lf 1144014369366769718) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869901) (lf 891813890684928012) (lf 6241869901) (lf 6241869901)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 900825483422728232) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 136347495727180) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 891813891624452122) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647185) (lf 139647037456395) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1144030862041055276) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 7674512142180183867400) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 8191264186018032074788) (lf 1007715) (lf 1007715))) (node (node (lf 46730922074117) (lf 837769595577647158) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642841239) (lf 139652204838996) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 7453367386077380771848) (lf 2023623) (lf 2023623)) (node (lf 3260675) (lf 7305793463174249873470) (lf 3260675) (lf 3260675))) (node (node (lf 87971266199692) (lf 83569594925080) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833759) (lf 1116994970222952506) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 8560009907512451268628) (lf 15101321375) (lf 15101321375)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 116554944118824) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 1008926170412744794) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 7305676353091263610912) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1302663) (lf 1105960) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 6493974564656153624584) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 7674728331454972461094) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 102263910334522) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897432) (lf 15435907174) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843353) (lf 5534689831825006821388) (lf 1843353) (lf 1843353)) (node (lf 3260685) (lf 8560289158177139441734) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 7379535382582227583000) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 954868679756578880) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348640) (lf 855785094202769428) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3309887))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 12482723884) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 1117019159478976612) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324327) (lf 8560226086891635212320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 109960491499564) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 12885524544) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206729) (lf 8560027915313891016712) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 7305793452179133595690) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 116557292929100) (lf 10268893333) (lf 10268893333)) (node (lf 104466155454634) (lf 8486403093894271664182) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909840411) (lf 828744804203675660) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 53328528744465) (lf 102258474057768) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235326147) (lf 1144024264971223112) (lf 15235326147) (lf 15235326147)) (node (lf 126459072495778) (lf 8191291198819703324692) (lf 126459072495778) (lf 126459072495778)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 864791188308672552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 109964384813188) (lf 1144030862041055308) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 7305766419586253045782) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 837765199679471754) (lf 1008911876090232876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 7305541231908302716936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927409) (lf 855785095276511268) (lf 16040927409) (lf 16040927409))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 15033172044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726246480931749908) (lf 882806691161735176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310257855) (lf 999906881764573252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 9372062982216054931510) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 7674728317161321299980) (lf 1826911) (lf 1826911)) (lf 3408169))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 109956263641128) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 139646433312844) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 6125057710773940551712) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 819738704125280280) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 123152013983788) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 5903633718300100444168) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 828759099599880230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876933) (lf 981884783385329718) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322647) (lf 14630600794) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 8781532959386884407304) (lf 14967005335) (lf 14967005335)) (node (lf 3514795) (lf 8781695118660283990078) (lf 3514795) (lf 3514795))) (node (node (lf 10738630796) (lf 102264782405656) (lf 10738630796) (lf 10738630796)) (node (lf 9371810785588751483038) (lf 102261695742010) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587355) (lf 7674584206371291693076) (lf 17114587355) (lf 17114587355)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 119853881704488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 119853881786458) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 855785095008075808) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695903) (lf 100059182333963) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 7674566185375712411656) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 8560181054193896308774) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 1116994971498381370) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780440) (lf 17046683754) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101239497) (lf 6124985642184786214924) (lf 15101239497) (lf 15101239497)) (lf 3211535)) (node (node (lf 10671579287) (lf 8043681219631762702360) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 981890278594658368) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321425) (lf 999900282278887444) (lf 15101321425) (lf 15101321425)) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 14227767340) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399305) (lf 1144050653250650218) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 7010510435711887654948) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 136348770959404) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 12885721152) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7231871349203642138632) (lf 1728595) (lf 1728595)) (node (lf 206716307144808) (lf 882806693846089776) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 101715094462601) (lf 9060515916) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 100062269636662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 828752500785184780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244315)) (node (node (lf 10625756967207516225552) (lf 7113900072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 954873079279550536) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 7305631311597431685142) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p41472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43863ae80c4a01b403412e50df8e020d6a43bc89510ee1afa50ec38514394376293841ca1b7019413b803d00fd43661b28392a1af41c43dd50d582da03bc13d82bb202d434e032803f08aa0202868c3c705ed433e2e884f0a19b1c44342501780ca414c41a879b04b600440039016a0a701943a6877520a5410e8218260a19701940b68152a1931c441cb47d590da1f52863d0470efd409600b80c5204a1cc23d6c8350f591fa643e87e88feb1f643fa47938f260312862c22b04891d7e3af80c4a1870d94813c0c5204e066a860c3d706c13e3e06284f11f1e1d7285fd0a1079d41ce83981faa17b0cac1ee5035845240d2857c16d215d42ee03280e7014e020485cd0710ea942de08c814c852f0d9414b500180e2400285ac099052d425e3679096a1670bac1e750b1870a0f223e5c8950f9542be03280ef038a07ec0a690ada08e1e2a855c86d0f5542a63808360a14f205c3ec875aa14b00e414c80a721471eb441a8758a143220c3ee509f80ae06f239cc8350e714276167826a8df71bec84dc70d11022254449501b83f6406c3c547a190e61e82826c0cb01ae413284cc20f07b51bf636785010b2a1bf2800c2cf20013f1e7e385d6a12f1b5c37d50959146209644a8824a127411c3d44883910a220a848c7650189206e44a881aa11f190c5df508d842e0f72845c1e1078542263218f76a10f0c041c6836a913f228444f8ff4a10b040c0bc808aa107133c071508189b6172a83fc229048941f603781e5065a059283dc0690ec61e64062867d04c51e9644687a49f7701447dd5079878a0bda83bc2270c1a098a83ac87d0f2d41ce3c5907190fa1d22835c06904f641aa837c067029d41b60b681faa07f019c81f47c991421f22827c10b0bca087a3a9d04f0ea51e9e3d3904fa09e0bca835c03b00fd41a644787529efb402417947438d7e1c347be88748e2f1d0c38b50678d9e1d0c7fa5065911e1e9a821d0430f2d418e10b83e0a0af01a482b503d8386031405487938eba22343a8473d809a013c0de473b8fea031439e87668e5f1e4c3cd872f0e761d143f9903ca0c31d840624735818a1d743b0872f0e6a1d143f7903da07a020a82fc3e520bb0314217876120b721f43f750598f3620d43f95057844e097282ac3eb0869414e03f800502993e560288f94a0a3029c1788753209f223c3dc504d809e022a825c0a3209313240715045a08a0312820d0410189411e43e8770a08b1dc4821c87d0ec141063b18fb1029940fe06287610e6a1dc40aa47bf8e761efa81ec009085d40ee446876c886f10dc32f8634a03f019c80f503982ce022a81bc067007a03bc0b6900780fe03148038744a06b0b6c038832b04d540ce4368780a027404c3c9503183960532817c88d0f2540b6036808a8efb223c3be502b911a1faa814c0c50ec21cd43f7842ca04f1df4812c88f0ebd408e39790218f0e07f280fc119203b03143b0901b8e6a1dc40a75019823e05923b9c77310da1e6280bc14d00fe40563b69013911a1d123b4c88f0ed1093e050824e9f4b028c7d250118e761e6a807c8a310bf225442f500d8f36031439d8764849f0b5c1514247848e007c12741ad813e06b2805c22704b506b609381aca01303143db9007911a1d72802c0cb019a0f0a801c07105b64006114826a812301b40484fff8dae1c547fecf690df13fee010803304893e2e0298f8a8e87227c3a1889191221c327b5c09f03590ef636b8f6a87770ef406e83ba9ff3037c1df47c78d121c923a0c7410f8d1cfe11982350d991bf628e88210dfa1cfc4444ff78db2192437c4ff58dae3f927f9c22f00693fc61158fef80ae09227f6c6df0e2d3fae0fc83ca8f8722843e14fe98baa3f9e40d889510753f9638287169fc71b3c37e487990f21afa40ec88510393f8637187249fbf16e47e84fdd80b609227edc3d10d553f6640c88239142208a7ebc10905f93f5635f8827110a21e27e9c37906f60c341504fd185f60be40714fcf805e00c42fb4fcd84720b641504fcb85ae0a7a7e4c2d505413f1e441888510793f1600e803108393f0e1bc837d1f83028411582d705413efe2a2853d02613ef6036810501153eee036848301213ee605184d107f2127a60cca4d183a194460c4fb78f2622343db47d1911a1f427dac0730de211027d9c7f11f6321b43b94faf88823eb630b86210d993eae06a80db00693ea636886011f4f1c344258885112d08be116822f0d993e96269849e9f471c040c9856e9f4301b4085819108fe02327cfc4db01c53e7625a84ee8bb316842ec4f9b820601b40c7808a9f33040c036819108f202327cbc1870add20b6446882c9f2b01b4240808e9f2701b4082808e9f2301b423d808e9f1f2234406449781460fcc24b4f8d899601cc22e83f108813e2e036810708ea023a7c4c1dd0bc613342e54f8780da132c23484409f0b01b408384750119125e26484969f071c341e48893112a1f6a7c0c5970e12122c2bd8f7f8e1a208c7bec8a111213dee16c82a29ef308c414f4f778d9e1bec2fe8f759102212644a88489ee71c242cb848b0b013dc63188f5e9edf164c2be4f6d8d9e1b5c382863b0c7e190433a8f6b8df61c547b4c87f1ecf228444f4f658d9e195437f4f638d9e1b6c37e4f618e160c041c183689ebf08c416a82729ebb166c257428984ae0a2237cc6cf0df1) (ReplayFast.packedGroup 6 0x449644b88410ba9414615d827501d6010c1569050a243042c27e5111895e443640588968ea703ac3a980a6a20b1e647d88154a20705b481850ff8dea0d1202bc05701610d2e823815486870d0c362834aa1e7416421750ef8072029a873c11902a91d860388760a19b131c86650e1839e407a828c09520a14036034900ca08701a482147178e0a1c5a83dc2c920f540f6074903c9f5f01cc7d750d58136439a868c2bb21fd433e25e91248e5f01ac3975037838a40da85dc06922890a5e04c8296a10f03cc88850778972433a833c2bd21a1415604d90ee9fff026c8904fed898e43ca7b7c2c7221922860359076913b12fc82a489b8e0a419a44cc09521750ef638283bc912b01cc89b489380e644d20a7c1c5029d223e0e290d4911b12dc8814885812a441243ec70b210d21e63828ffe90e71c147f6408380ca020a03fc06500fd0216032808481030194040408780ca021a339c7070ce519c638386708cdf1c1c337466d8e0e19b22bfc7090afd15ee384857a8bff1b442ff419b812e066a12dc06904b502ae04a80aa8533026414c419d812e06720cfc097033d10c60358430885f01ac21740a7812a029a248c09b092110b6035842c886b01ac21a443380d610ca12fc06904bd098e034826284bb01a412e426180d209820aac06702a90546033815082a7019c0a9414d80ce0532247c09b091d02a604a80a8815b025405645218da6148228fc6d30a3d1476369851c853b026414e44938136124a389c7050e250da638583688b031c242c0457d8e1215f2438c7091edd0db6385836c86d71c2c1b546ff8d9e1bfa28dc6d30a351c5638287148e331c1438c429b81320a6a300c6d10c0117ee36885fa8bfb1b442fe408b80de022a437c17b227921b6442887890ab221442a47c5910a1f123bcc8850ef1212e442884a90d322544494805912a20123d8c8950f611cce43e87328ed721f43b54843911a4382396c88d0e591fee44688688fc722343fd47e18fc61f823dac7e30f691e8e3f187a29083210c420482b908620aa410c8431041202e421880a8ff3210c3fc486390e6218a42bc87310ad202643988088fef21cc3fb484d90e6213239bc8a10e6d2176450885c90a7228442947d98fb221c242dc7d910b520de3ec8836902f1f6440b4835906a21ba42cc83510b120ce43688328f1b21b43c64731911e1cc23f3c88f0fcd1e4644787908e1b2274386489791361c32449c8930e1921ee44c870c90eb225c38646bf90f61afa39bc8750d7d005e39b80168e671ccc00b47318e62005a396c72d002d40660778065203145761b281cd05860e4a88fc069223d40c608c80672061456e07d804d20594276038909ca10b01b48424fcd81423f327e4c0a11f913f2e0508fca9ee301c47b8426b80e209aa24cc0a309311276051849c84e701c4139426f80e209ba136c07104d909c60388270853f028414f42a181420a82151c0a105453de60508f78854b0284152444180e611020b2c06f02c90236036808c812701b4049408f80da023a7c9c0511f253e560838f949f33014c7cc4f5f80e23d7a8acc2df2105455e037804d210941ce03781d902f6059280cd07300fd05ce0ec806f02e640623a4c74910fa1eec17b47b390e61eca8aac0550161454e13d90d0a0d703c4835515181fa02c28a7c06f03b205e40b2514d857a03d41e382f0a1db01bc0ec817921d9452e02680fb0161452613a82f2a25b03d48965039809a03ec0369038a16f07340348319216d02c604e80b08f03025c3c05147a08e1f4a3c0c19f0f020a7286cc5cb215714342c74781a1561e02805d0530faf20d43eb4797858e01a40e690d90f2e402a8a2c2c7039a0d9480583990f2f1e5c43e87d290071f64401514380a23ef2045c04f01151dee446877a8f37025407582ad0086029a39cc0170e721e6a80dc067203545060188422a27f027c0f19130a27b01c40ec833102c941760ec80e28ec7112c82e40c5818a1d8c43688330b493dee0508f7a9f0b014c7c2513b85b21a522bcc06d00a2023a2bac5790aea1d0a89cc76301893e6e0288f9aa26f11bc0475135821a44ce26580e2a2630434897c4cd01c543b60b2801d2109022e0ba808a8ee317442d2476180ca0314032876110fa1dc4876814ca25b0f1c0fd512b8e2229ba894c3eb2051449e04c903ea1fb40ac3a2475d818a43f43ae512580ca026c39d9100a2471df43f6512187d643ba821d0430189447e160900aa23b043488c511b8fda1ff644787fca233028416680e28937028c24d502380ca03143ae888d0e8a020c003900c8edb408c3b647ef818a1d743b0888d10fa1d143f78081001210b288bc33b0785445607f9112893f028c24f47eb8fd6223440684f0a22701c416780e2a223114c275510d839a025c8864f9d8b9a3e72887c319202d443608c910b863240fa884c6670e8543e687c849ea20f18343b25105807202aa3b2c0c50eca20d44378684a1cf03c425e90e6a20312d403283eb2201440e0329101889a10ba87fc0f10986182487350f5a1ea031287ec88d101a13b287dc065089a10ca87cc02701c543de34e863aa1eb1d8483880828ecf1d9c06250f38e2216a2878c7110731053e032816d029d43be3348492a1db0c4c13550eb8ba23e3a874d0711021439e143844f0e6b019439a50e58e7610ca871c0a50375)) (q (ReplayFast.packedGroup 6 0x4cae16a823104d94ca68699327a02a0532992c2cf2631290652b8a4d08222902991c29311221f241b45321846e08e4366531f8d9a08e41be531d904a20ec2eb531b81320ae48485319845209b2249c4bd07d610d488d8492a62f01a4111872ca3f30fc48fc531582120f5c17e531389820fac988c60d08694c3e3068432a61b026c25f8842a6170a1c7685309858e075483053078dba1c52982c1092607076c071530182124bfe0ee80e2a5fb0b3497dc22b053d46460819190a5f30144046489f913e21fa4bfcf750df125c62f685fe92cb25c44b2841312fd25c620a840f12e14bde25184a11ad14bc6978835ea5eb1b3c979d09b1ec54bc60ed92eea447488c21652ef8aaa087a976c4d90e454bae08580fd1add4ba625b844d246348c42194dcf85760afc6e752e787a60c4c972c19306ad4b8e33487a6a5c300e425180a8a5bf15dc24750a38552428a96ec05b02894b6e3a880a6a147029c85190b4a5b318c413952d7a1d213b296ac841112d4b4e07984b520394b463348682a59f028416b80e2a59b125c6b652cb85b609aa964c113023235627f7c22f1fdd4b1e0968f6aa58b016405852c38e621d1a960c3f909314076033901ca57f017c12551638396458c3bf819aa57b017c01a52bb8206064404652b98be61bcc36652b7857208941538298a56b1314302842ea5670384067826d003e023a94dc4d1253541160e2904502a54ac60f0837305ae0ee27e5c3731f954abe33792ad87020a441bb52ab8d621c4a954c54b0aa61072953c0ff01614a961cd830706ed4a8e1c68f631ed23f92950cf670e254a7e12b8ec4a53b07b42eb49a78bd617f24d1c853108d23f632886f890cf0b5c1e04425934e23f44d188670f6a109294dc3f9088123ae4258860884b025404c88ea8837106c0108424a533208444b52978b424a562c985d6a52722049395291903621242fd86bb0a354a3e402883aa51b0b7434a528b82ba4a2637a8548a50f1bd41a3528590f64a0e4318670a503167c2c5527f842e0f6a93ec38106f149ee41d85d4a4f306a42c552778b4215fa93ac82111123f8a939c6d71fc549c64408fe2a4df20ec41e881b110614743598fe2a4db14242c4526b835249a6286858a8b0316542c052638d221a3c071926309f6179a933c69101c5499685083caa4c7085410380e2a4c31bb4393525f90c621ea92ec3810795496e0c681b8a4b3202441452578da21c1c448525585b2494e11582a0a4a3026c04c924491d70acc11f88eaa49f220c430524da1363f8a925c8272493220c7f15247899a13ec07149a7813602644d189a7248b17b433845818a021602845c2d706e6422a921c6ed0e55490603487f320b64044830800d04b948fe04d84c1108548f604e80fd01c548ee1b28398a47341a43f65237850e48d61f5844f246710bc918d0fd010548be0ee810b225d48b6033889d1f660552915d03b0ea148a615e83c70725489e01f80f1050e11540415225807e11242179223a1fa02028a7c127229d48862de921f8a1a162290ec6050d01486e37687248f13029c3c481fca43304147c8c0531f21485e0e883190299485623b841ea42714342d58588a42303b402284ab01551e9e15387a6a41f07641ea821ea41b11fc049520b8c4e18b4366520987fa0fec36652078fea10b2861c0990586430a809d01304b9481618c90b70ee6096a901c4cb0881424e849829ca4031a3c39151ff8a0215ea8fec22321b6404c12d51fb88da02328fcc461088147de25c8842a3eb01bc0f280e2a3e7178c10f51f18dda16d439351ef8072114c255808123db42e405451eb8e9e205c27851e987a20ee28f3c17f20fa007481651e583ca0b441e8832d077147461df91d10781466e1608227013201a4830909120ea1eb48cd51e382fe450a82ec06f20b947861ea8109238d477e07084fca3bb15c40cf51db87a20bf28ecc3d505f9475e0f483b8a3a70d94161877b0f4a474c008829ca3ab03fc02b51d386ca07340cd51d1860e0df28e7c05104890e7e1cf80e2a39b0b440f49130a39707a47cf51c987ca10b28e3c2d105f945660f2806f22b11e268348788a38b167438651c384ba005421751c1867e0cdc36651bf8576181c3404f9f85be3e7a8dec02f003a09228ddd16900fd46e625580a8a36f11e40484017a0de3ec400b51b5899613f28d9c05522cd46c63908694a2d345a43a251af805e09328d6c24d235700cc20f51a590861d9c3a287f5234946a617581faa34f1d2c3c681fca34b020c8d1c009085942b6856906ea3431e743fa8430a043210c810519fa0de431c0ce518fa31e0ee28cec0250489466e12d829d062646661b183b8a14b03c415c8099055242923a1c7bf05ed0d9e1b38742a32f0d8c0cd5195a0e2020a8c9c3f108814646028902ca31f0b7c391518d8c12462e1f2842ea3130f4c1ab51878dda1c8a8c2c1e52307047c0b2518183960464837517f8fc21c328bec2df22f7136407151798082029a8bbc04d016145d61f88461084145ce39082df078145c67d385fea2df072c837516da07640c28b5c363078a0ee28b4d03b029d459e08080b0a2cb0fc42105163a08e41ba3d3c2b9044a1e9c14c51618e1a1f841e543f7883e0fd61fb83f50d99457e0e78842a28b01fc80a9030a27b1bb42da8722a26f40ec83741858206061489ac04f2059) (q (ReplayFast.packedGroup 6 0x237645e807300de01b4011801902ce2374380854f028a15644858d1b278a4f1c9e484451a414f260368d1ea78f114c0b58e14a78b01cc9e2844d08a6379a9e2c07300da32d42228cb29b5f01bc0368daea78707b49a853c18b261c5a9dfc4131a3d4ef60a5814920494eee22684531e314ee63a2902b08594eb691c80a89a37009c00c842091bb156446e4cf18dd20d4438148dd917a242c9db88d700de2374226806d089633242228d3d00e2341c0138019004a092c2108cf70a4e09d465d8d1b02d20f5c67148dd80e601c403688dd1a02351c46b8279233a33c246ec16700e601c4037845700fa3b7c46e8e2ca44b436c3a2825910853b061f292249d0701c40368d031d060a047604ee5a1ae0bca45ec8bd0ab23b926d7cda51b5e32bc037806d1bfb05a46604daf80de36940368cd89b4b36bc0b6816f1b4936be6d7816b1bf9441688282629eb7331c0b48cb69eb3008c00c81449dcb153c0b3802300324ea47728f59028a37727acc06f00da34947abc16b1c313b9638093ad11ad386e6938e1b02d6377a76ecf571dc63b743028ee49eaf3d6c7ab86071eb13d6e304860d1eb522f62ae88bca5434a8441c53b78dce1c0a9dac6e90e0522a63f088a8a76709d468d53b1835206e29d7c16d02de36aa6f2c07300e21a2431e48dd86a2237445c8701004600640b6816b0632153c0a28db707a637929d6c019004a092c9d053ab87023f829d4c0c901b613f266bccd504fa335a9d3c27f050e392a9d1c07100de0ebc183834ca74301c403693a127464e96741827f19e54e8e038806d04f20a1468153a180e201b46a78ee104ee3ae29cfc27b04ee3a4a9ced00d2737005421a539984ee353a9cbc07300da348413b8ea2a33b00648ce539580e201bc1d38342a727120c04953918e961fc4226842d00120202914c1c724514e3e80a8152a71b0aec806472f8e5e09729c5c12d024606e29c4c223270f0b2412e519589d646544085385809a03ec04651b780a646da9c1cfab08814e0626c8440a6ff189498c537d9cba09ec72a511785b6445a8d8c0cf019a46c29bdc3f3093d4de608a819ca6ef1bbc3925375857e03ac83045858b0a3daa9b9c3a10b7e3daa851c73f04d520062488681106a20020cdc36505524dcc0cd80050022428a9b9c78320661eb43ab8297000e029a9b8c577033d4dbe04c80971a220dcc66850f183aa0b2c87850a38572428a873c1cb21cd4db603381d321214dae28784010d994da62c38fb8a6cf0b04131536580ba149c21143958e1e1c8469883c707294d8e0e88154a33f072c08c8169233d3a2e07d808e85db01ac3068299813619a4113829904ba3a2c3ce429985da0a643d78e8b8fb21a02176c2ed1d161a029b0c1f926bf499437f535d82423daa9acc4d5080212629abc87b10c619b29a9c19906d54506038826d0056038a809c881109217ea776c6891b1b1bac3914c938db21be24d6c507132b1bd43664991809e02424c6c413131317b42fd49838dde0e9c393497d8a1a162494d854892bf104432785fa92bb076c967495b8cda403c3894957837645540dc49558c8a17ac2fd84af1016213a4a6c5930b4215ea49bc01d2281246e7918d2b08923cb2481ccfb1d8e112476448f59d7a3b2c3348ed291df404c041417391de05cc4af86cf126e241c4aa8f6311ea2204434870712b923d62cc8593129a4d244a8417391de23d449b8173003600ac9a986e70e0619744ad89570492238411f82571cf923be483890302e6028c050891b11fe23bc9a4899513063bb44d647c78dd61f1a4b7c5990da60c041c6932292d7212c3e64969855a3632477c1731206246c4778983131a23fc016801b005626942118249082a08fc750491b82e60354063809d005a006c9ab854f266a156427e841d123626244b7899112fa1654280840f0a36365440c88230af6128c78e491b82e615649ab854f005a006c20e80d5018e13f499a870b12d225ac48d8c9312f525ae4b58c938a024d624b4c969130e25e427285930baa20ec6498868a6b708fc30053598b321b4c04e809f26a2225c0f68821036e04cc28e535782e61b9c381859f02e6034c06886970d4a1c8c1e183d8a6ab028c04f858ca6a7034c015826aa6a34b542eb491b89ca103c78e49039206246a776c29309163bb29a2c4150d7f1afc490c8210a35246e48389209207240c9a293490d9e1c2c48d934f8b264bca9a2c903268a16642c99335130d4d16367870b25e5241e04e809f120d3a5626087649d1720d4848417382e64d121dec6cf071a0ef26bccd7911b539fe11f8e058bda17f2676c0a3013e16bc2c64907842e06ea0b9c17301a6031c00d802b06aa40b4135933307ae0f4c481890711b609144798ced1af308fc4924ced814235e470283651cfe33b413d8e949c0b3a2c70283191cf14d2e04e80290036027c9a5534d8a0214729a5c14503794d26051809f268d3a3e2cd88749c67122c7474e31891619c26bcc09d0142027c6bc8e31055238ca9a3c5090b1d4d1604e809f03764d0e107835ca68300e403f46158c2a1b3299fc87b109a17ea99ec8630cdd48d625e9234a4bf497c337533b8146027c28685bf0b214c8e3859322a6731b6c1908fe30e831d0444553378b4215f299ac0a3013e42aa0b9d32f02e64cce04e9331813e06ea997c09d013e06f2996d2990a35) (ReplayFast.packedGroup 6 0x353c08e80bd0d4a346205ec06f00da331c0e280711a06088c6458c8d04ea03d405e811a823b01b404a8097194206cc668411b8576018c3af9091271a1cc4808860f0c16046c08e825b0e6e4ef443f86f911a102f6038806d1a060aec0378cc7038a036c06b8063004602f4262842b097a354412e8d4b0f2a1e6439887d5023233442c385cb1ed60d8c1ca44e386b6110c45e807100de138c4568dbf203e06346fb8f51089241443518ed71bf6389a81ec0972079414645e901f2752367e0388e6d1dae34b41eb81b5078a3c1c8288d9e9ea3063488780db01ae01cc9d48f511ce614cc69683d3035e4f9434b872521b1443e351807300e201bc76d8e2b1bf709dc0b688b89bef22b4221835b004a37dc2248fdd00e64ea475a4df7915a110c45e84e3203e0d6c6fb93a91d6137de45680251fb9378e2f585fa9bab0b1c8874dbf915a138c1ad84431b7e375422a88bd00e6407c9d48f429bab110c03993a91ea536fe1ad844301b60324224844f1b7e13f47a54dbf915a138c22188bd203d22b61ad844301b603244568dbf089e13f46fc4dbf86b6110c06d80c900e636fa31ec64f119918e631e86c10c7122b61ad844301b6032403988ad1b7f13f46f748ad89c60d6c22193a9115a36ae8ce8dbe915b01c46e6806f1b56190445e82771bc6375445688ed0dfe1a7c4448dfb1082131416490370bb5378e0388dcd04ee00f46fb806f1b5622f46f183c511da1bfc44488410bb64ebc0e290189bc701c46e682bb01e2088c13b806f1b56035c6968db5275e071444790db221e0c4c3a28de3205e45cc12e860d1bf534b606b80c91a593cae68d8de89d5f07146ab44e386b6110c06d80c909c613f46ee44e386b6110c45e807309c615bc2938e3b990e1a8c6cbcd9708aa11247954d979e32113c7904c879e4e26062248f1c89c70d6c221802700321544271844909d2108478e44e988864ea2271c0db019201cc27e8f2686b7110c039806d004e00641ad84e31a424eec27490dd1bb513a6271807306b601b4690806f1c2e1394274813302d6044c4c087450e8e40ec8348c871b2e38ec0cb81b122de38da71dc35b00da01cc2718d2100de385c0b593c6990f01b40398d21007602a24c0c06d00e634840378e1702d601c476490db233a3a8a291d03b0299138e4c0845306b6138c2748443117a01cc0378c8702ce148c71d901f1c4a05b47354e3b81ae0324039807100de009c00c821f035e0f4c20f8e251daa3cdc7b78e3a8a47321c0b3898108a60d6c22188bd00e601bc9f1816b1c4a15bc2918eaea7c70d6c6438167088622f40398df10a563abc2b7537380e601bc6ff816b1b653abe0138019083e14a2643c98108a60d6c274844300e601c403780270032009464393c70aa210849e28e251daa064c0898e6b029e3ec43a590db04923aba8cfc6d70e25321e272818d1189321618c82c720892606272835b00da01cc6a288b109c613a44c08167031a064c65a8cdd00da01cc0378cc5038a044c0388d0101b6036406b901d05920b0416382bb1a92343c6978d170e420f442e583bf0ae20dcc8cf8cce930301cc1ad806d00e234040378cc509c613a406b80c91302337410f83d31a5e074418c82c71ede333c0d881af193e32d404a8113207d260622188bd00e60d6c036806f198a13944c08d4708a234d480f8cb502d223124c0c35b0ba61394320807300da321464388bd1302426e84d86fe8e771cec21a510787a6087a1adc445089a112c221806d06b64f3469e501f831a149c2b74de58dd63792696c193043d33361c28ff486b7111422684e309ca13a445e80db01ae01b401193db1a3e34ec80f93e30b9615442998d2d199a3dac9d1869706b64dcc3924d2d8e1e01b40378cc300e233fc031809703963dbc69687211a7e0b2488353e380da34ec28493e30b1e4f9606d802709314f8e2b8806d00e233fc2c38d3707d6123c3ff905b26261a5c69f501f80da1114037844d1986110c2b78fa302ce06342998cdb278a0714089906f0ede1dd482387fd106a1e2c80f8571233e33342c38d3727c30fac247501f80da01bc66181c500e233fc06d80d70046172c387901f199a3dac9d181fb115e0f1469691731a7e0b243068684a03f025c7b7901f1a5a0b243908d3ea7b7110c9e653d78396407a457c06306320b1c4579044a79b009c00c841ea797035c0648167043e36ba46ec2c9057634ac34f8d12917b22f49e5870111ba153c221807300da009c00c93d7279a34829ebc44300da009c00c844d088a108468f53bfa776348246ed3bf27961c0446e80d70192008c00c8167043e36bc0a2856512154f2e46e88bd279615642a793d6a7b301cc03693e0a7af035c0648167043e01cc03680230032051448593d927ae4f6c0b493e19976112c65a53df8b32175a9eec015000e48ca9edc07300de01b4664844b19894f66039806f08ae1134716816d1ce94f5e039806d19c6112c66e53cb8aba22f49e593bea7ab1b8c38153bf8aba4f5a46ec8dd277e0d549ea93d78ab2230a9ead3bf06aa23749e588bca77f153c9df802300324f4e2ae8144a7a315b40a253cf88a638929dfd3bf0aba237445e855900e6009c00c88c3279b113422984211e314efe2ac88dd00de01b49df88c3041e065a9dfc8dd00da009c00c855d118e10849df88cca797232c9e3c4e51189)))) (q (q (ReplayFast.packedGroup 6 0x72414c8d211a3e130c465844507ca349448e88dd0c1e326a46ec06d00c6025407488dd0ecd247603680731a42130c3fa84350c1a1a746954299915e11649ed80bd00e601b448e8d350532351c0f68ca58b3e329214cc06d00e611446a181c901b201cc0368063004a1a9c34c93e51a2e0a846a48d410576343c2638607053124762a580bd0b3e07b49ed845900da24746598447194a32ea663c06f00da330c2228cc682e3112c0b8498b8886262a65bc06d278a32da652c6a30bcd325e037806d198611142238cc70d463322457c45900e201b467d8ca5195511660398071115e11642298455192e3b6c3518ede9b3f0c644474d4582da351265cc6f10a91325e22c845508a622bc03980251972367c64b82270446369c3518fdd1d69369e06c8073004a0a8477d4d9f80e637bc3518df29973116422993db00e638ea64bc45908aa114c457844300e601bc0c68c971c5a3d4c6688e7502da01cc45c827b1971325e22c8453115e01cc35286a3192e3c2a6cec2ad015533462f293a8992f0364064807300320094351869727ca0a840588f4f1eaa3be464b8da088b322bc9ed807308b23d0c22b8f4500e601c476a80d90192006401286a50d2e4f9478282a101623d1c7a08ef71b3a089c64bc6692149116622193a900e64f6c4578f191bce06340388ed500de38942f28e6b02da116413f88b888b34f6c457807300de38942f28e6b02da137c78c8de7031a3d1422c87010fee234464ac8870dfd321e83785a5106e1dda457cded089a11249ed80bd0886036c0648073192a22bc0c6855709fa321a64ac4c300e201bc0318de91b4e37249d481d30bca1aa43078db11ba235a40b680951b9922be05e859f1bda113c226844909864f6c221807300e201bc0128f091e3a389c64b8c951dae1c040e98cd10ade14942a486f50dda22bc6cf8fdd1d6122be03180ef02da22ac46888af1b7e234a784c0db01923c226f6c44f089a11249ed844301b603240398d971bda3d2c0c68f0999a213f26fdd2a909f937de2a486f506b932fe037806d0392074c65f4df18ece205c2774deb8446096a6e9c2931ec1373e039806f0d8e1b042a44dcd81e209ec15d8dcb908640743a2800500fd36fe30588789a97089c8064d45a34e01fa69bc2c120ad32e63538f0c994f09dc8fe4c81913e425a307c01922cd10ae83a825c85db09d49c640bd817a10ac039806d19020bb42ef8d271a8a06343518d53088e183a176cc81085601b46a582ed1a9a349c222818d0c1f32e469d42ed885602f46408d4b194e110c03685e11b7e1114176818d0ac6346c68f42ed85da01c40368cb919fd0bb625b806f00da183c69e8cc319b607141764d0d896e01b4176cdcb1a1a0b0434b93e50d4a34fc69b82ed1a29372e06c8025054136fe640806d085602f46528d249b6706a41838378931725944bb84111315329e036844b088e34e46538d249b571bbc9d14d4b990202f46a5842a9b5316549a64d4b80da01cc6908ca5831a3342640c0bd085632042a5844908a610140398ca50bbe24747944ca580e6008c00c8ca5190d320605e842b088601cc01380191902177c6a5818d0ac610849dd8f1c9a9710ac05e8cd18a963d6265ece6b089a39b265cc5271eb132c67a485e51cdd329e293891c994b06340a24c818886152c6404c838d523c22640cd1b1e3e24760c68f58817b02f448e48cb9a52111c68f48ad86323ce2307c02700324372215c8ad085601cc0368cb5017a232c21580730c1e37bc2a893c50886346a456c42b00e601b465a860f1bde115c22993c5088622b42b18d1a915b01b40398cb500de36a46f885e11b6605b46f98ddb0e0223442a588c70b6a16ac46988c9212e1654440881b0a41183e039842b1be2177c05e842b0c1e01b40398cb500e2372c3548c831ba5183e0398df11be6177c45e860f133d10ae21580bd088622b49d48c80990709ec4724c81889a3202465c8cb00fa2392640cdab00e2373413b88e4915b110c2158449089a009c00c88ad255237aa456c54b0bbe3caa3bcd16921b510ae21584e38aaa22f2215c06d197202f42718557133e10ac65d860f8c9e2662215c0bd00da32e42718caf0886009c00c842b196e4f14274c551084110ae0b3806d0856064c65344e380da009c00c852b0a66138c2ef8cb725524f12271c06d195e110c4cf84e9196e4f6425b844b0c1e1de427186030cc9138e45984e313351de606b80c900da03dc07c8ca7195a0f5c10f460f80de01b465280d7019207440e28cb1220e329a271c06d09c6320c0388cab00de329464080630c160c7465e82ff0c29138e036807119560b2415d8cbd0d3e32b218ed06120b610d400983ef07da40fc18e84e28c171834164906120b610d400983ef07da40fc18e831709c71be439b887e817b01b42e6835b09c602f42748cb6885701bc0368ca5038a01c46558073196a018c354869d195a32f46e780f5098a18341ca8435001e004c80e43958fe2416c7d89061001641ba05ec5cd09c60d6c221807300da02f49d48d4282e3111c69c411d8d2e354205ec35b09c602f4221806d003200949d4824b19e502f6271835b117a02f403685db107a220c3bc8171023a06340c38cd8823b22e47b288d0817b138c22193a90179046e9d98d06817b01b41ad8d4d1a4a110c45e901f031a34e41f2804b088e) (q (ReplayFast.packedGroup 6 0x110c2ab93a88c17025404d8d888853045c227844d017a00ec08e819302ce01c466280ef0852182c7708cb700fe1a948ce8e828c1703bc2268c9f0c161de465b90db199d1de6077844d0076044c9d091ba88534674227844d0076044c03887791a1a3b842148eb88ef303bc22680711b161de46c14d0d81de113401d81131a1a46ec3528e829a1b113401d8113085232dc8358ccf8d4a3a6a662c443089201cc9e68cbc8853088c13b809501ce436c3a2903b205e4c5c8378429017e0972661c81b0a35231620788c4923703d480e47df90821f7a458c6cb0699047605e8133023a36bc0368117088601bc4588cc1089a33447ab48b1817a04740b593db00da02f4099811d1b5e045c22193c9088a3344692411d80da047422188b11a4a045c22293cd1a3d232e3c581fc916304744588cc30eee1fd408b806d1a3e0f94465807119f601cc34e891b098a4c42661c44301b60324466806d023a02f40378cc1022633640e2906e823b045c22180db01921134227811d01de330c79988cd1ccd330e08e80f1022e113435286a31e01047608b844d00e204746618ecd21b646747534cc3817a047408b844900e601c44588d971d8e41ac3548efe9163110c458411d80e604749ed8d96823b4f6c08e4cbf838a326e089906e92cb07240fe440983a641ba08ec117089201c4763844d1e3a1d1481780d900e601b4012869d0d52246c77f860d057e09ec82b82a11dd5045e22180db019201cc08e811708124f6c9dd8f27119b179427e4409a7b61022458c0db0192009c00c8dfa915b0ab40534409822e04740398443081233442034409822e02f40998443081211647d14409822e047405e84090e02064c456816b11a21904458854b118d22c637f88810886259446288cd0b3a4a42456c07300de4f3c715440988863342203c40708a611547a944079e86115c7a24117823a02f403981170812396c203876b81920064058440780e601bc6ff811300e2394409993730076110c0318027003235f404a80e70ed61d54054919d1c8e436c11187470e621da4203813b1cd6145c20e476b80e635f4073806f1bfe044c0388e5102664dcc01d844320e21dac03f813b04fe145c73a8d1b0d5239ac2298e72881302f408b811d00e601bc6ff811302664dcc0388e5120d61d143a3876920d203c401d844300c604ec28b8d1b1cd6103c20480a9191a35f472b8ff11c8e22c498b4117817a047401d844300e601c4037816f193622b465f80bf038a071c70b8e0f1c563844229845706b641ac13d8e251c5a1d143a38701205e1da468d85170276004408b825b2672267c2b188d0997f047405e816f00e601c40378cbf1db638ac7858c9f8226327a65fc11d017a05bc077803b088601cc038806f08a60d6c0fe878b20e21dac661906b1c1e32fc76a4cc380e601bc7828e11197f346c0898517027522b608e80ef017a00ec0398133019201c403788ad06b632fc7648e17038a35140df8057272d32fe06c80c923b632fa1adc5cd06b532fe22180bd023a22b42298457199e33140898cc3078a32fa667c07300e21a9476f4cc580e601bc3528e2c998705bc077803b00e6071485781fb06321e2c79b876b0276145c68d48ad9936047405e807300e201bc7938edb1c56044c65f83c507a222b48574cbf81b2032417e4cb7822645a264fd16920d5326e30780bd026606fa08ec07300da02f40378d21198a044c08e8cdd02d2071483790470f16326c65b8d43197e03a43078c9e997f1734036807300de33140e2816903f932de2e6806d00e601bc66281c5022605a483790470f1603dc0fe4c9b80da01cc0378cc5017a348408e8cdd038a044c0b4906f208e1e2c22193a91a8603dc0fe835b8ba20d6a646c099044e1cc2645c041116b03a4054411d80e601b40378cc50226110c06d80c9023a22d427e8d42916b34b4036807300de33141e98d2f03a201c468083d71a2e0aec18c80f9116a40fc7b78095199e06c464f48b580da01cc25a93e51a8122ce38783c0823b064c2f2811d042e0d82305c0c900ad047622187010ac2346c65940bd888604749d480bc88b3141c29440bd88b24f6c039806d017a348468f84451a4902f69ed8459196632dc08e80bd0b3e110c039807100de01b4031818d0e02326c2b78cbf0a4a32d42a486f10dda330c3058d491a6a34046a184c7059203dc2e888b3133210446f8460ba7b6116465b8cb3031a1c0422180bd0b3e01cc037811d0ade14942a486f10dda330c64d8cb5197e1904038806d0986331c30584450ba233fc69f860d1335182e038806d00c6340c6458c8d1aa218344cd88cf135222d40fb860a9987036c06c8694996b01cc0368cdb19be111466e4cb380e601b46508d351a8611446a34ca182e234f42228d4e993702f42cf806f08b24f6c65b818d023a110c03987011f4614946fb491d888a340a457cca1088a327214ccd15088a346208ec45927b602f4039806f00da018c2e688af0532047469a8cdd198a32d42f281d31a8606d425c8451193e351c04a80ed09561a9468b82bb1be10476037806d023a330c66d81d30bca05c469c8d0d1a790476036811d0bca111c6528ce2823b111c1f28445098601b40318cb7198e337c6a781d3036a32843528d1911ba1fd421a860d0239237604a82bb01d61d9a14cc8af08b24f6c05e807300da) (ReplayFast.packedGroup 6 0x3d5638385ed25093d463828f4f8dae49327a6c6d70db62b727a4c70b0e0e2bba7a3d0971e833d8c56e4f398e0a1c1c5af4f378e0e4932795c0f323292006260880083370af40cd4f0d8dbe4a8a785c4bd246d3c2602f92148f1303a43c44f07839a430a782c4d509310476321811c915b03d44564eff81e64e4277dd3a726f93be604a937492ab10444aa4ef781f20bda76fc06926113b6e07992e89db3074c9164ed7858648ea76ac4c524393ad616392049d3703cc8674cc789be331a65ec09d19793a2e084920e9b3b010c6ce48dd80d223720b8c44f02e13a0e0e793709cdf13149874e6781da46e272dc2d12609396608c91629caf164c93b4e5181da47ba14bc2c3052d393e07b90769c8f03d48334e3b89824152716c4bd1ffd38ae0ea8fec91430b14450489d80d6227244cc039113117662c985d89aa308cc6a84e2580be431264ec4b5193926a60c889a8923b078c48e4e1183ca445a707c2dd25b137fe1c388729bf707a48b94df7820a479a6f9c1051129221607388848b0b078c2c247f78c321fda6f7c04d1d1537b616a8f789b6337a46f680cf016236c4010849c9bdb37a46d8849a9bd3369c6e880b09bcf126c24c850907e614a26e8c01f00420a8407084989b9318343974dbf835216326d8c1a91b5f162c365837c9b4f033406782a1006612626cbc4db05b2038a6c5c70510f524c636283769247085c2f3491f8352329248bc22904d524461838344921b24ac491925110ca202c04d8095122224346c584b0921b365c49189110b3a166c48b891f0abe243432785611261365e495892324a2218442585ed122217ec6c5c411082a243448b8d8b0b36157c48f4d8b924624ac928885d24ad36261d393769b07191c11f89a69afb0b3c138479f90921e7a3f7c7ef0006003c9114d51864e09ba6a6c22904dd35164218d41801e10b212fd3dd04bd34fe37983491a631b2431d4d2f82da375268dc0f10e5d346636583489a2f40540404d1587a64bc2688c05120fd343e153914c8e5f4f743974d0d89b607a439085ca99ff089c9b34ce18b7e49a2668c41512e1331e2268406998710542098a3e8b0b04bc2c24cbd80da03ec7cf4cb78ee6054a65ac18108fe4e12659c223058e096a658cabf082a2aca652c5090b15328e36683f5194317d401a4c9f8dae3ff43894c9d87ce12842474c9786fa0f0a644c61d2701321e1188fc89353040c9c9498b809611442fc8418923b134c2c385ca9237049c83e48c5814601bc1a083390e7e1b342008034915f1bc431a48ab83ca0f023fbc6c10d8e1cfc3bcc2cf04d91db6863819e8c7b0af407c8f8e86b70f9425b92110eaa0c7682d842c862f014c23d808c853304149c9411d8db217ac80986f8822f18349c340bd817a045c221811d05321124227806f279a1a8c7144299817a045c22193cd192d04762218117017a4f340378cc70892113471340bd822e01cc9ed82990892113418b811d017a32f42f08cb103a60c7205ec11705321124226844f27b60c5c7a580711dae02f40b58c9f0d4a3c1a08ec11d022e0a64224844d089e4f6c18b8f4b0e0202f41ad813308861fda18bc44319a2110c06d80c909fa0d6c05e829902d622ac08b844f08924f6c03885cd0bbe0c5c0e280ef063a3b6464f876c863b173405e829902d6045c227844906b6044c26184090a961ddc2aa88c7106e23442d2891b0dfd0c5e03880631cde393c73881d309861aa46e68e5885334f6c1ad80bd022e110c036863d02d2231414c84df0bca177c6708cdb088e32944c5429980da045c9ed80bd06b618f40b488c5196a178418b93e505310c5e69d84451a990a6605e811d06b64f6c31e8169118a32d465982990dea085c86f4299822e130c0e980bd27b61de4659835b118a173403680630d4a0a6415d876b115e025407588dd0fea20dc2d287090d2e045c9ed877903a602f408984c3023a0d6c31e8169118a40fc18b8cb50bc2373c0368171190e01cc0388063123a18fc30693131352322418e4c87888601b43808ca109be33444c5844719b523160998443117a1fde22c856e8c7b4f6c1ad811d022e02f4221863d118a1fdc2b748c5826611623fbc44300da1c049d48ca08c7b0d6c31e855511a118f61ad93db0c7a02f408981170a96231c37f888110361fdc22284b7191a173403688c90b5634ec0e98c868fef0d6c31e86ff110e1fdc2a588c7118a116a646c5950a02146a4c5c06d1a9e3344671491b910216542808cc28c1f1c4c7b48fe285db088c1764429a5aa17721adc35b0886009c00c84e886b710a408e80bd022e110c06d80c9196e0d6c27e81670326183c48d81130bbe158c4c581c500e201b467f8d151a760aec07a84c32039246e0368cdb088e1a8c67148b5838a246a307c60f012a01b464e84470d46328a1adc117085201b465b8299023a064c65a80f5038a059c05e811306b6406c06c806d004a0f1c69888b501324dbc14f8d10916b01b469c804907ca07143bc811300c634348348769191a1cc4688822319e604ec20788b51fe222ba686c76f20dd0d6e08b842900da32dc14c811d032632d407a81c502ce02f41ad8ccf83fa071408990ac998b0c4c95848b38d0a0f444594cb788521a9c3528cb299073ecc21a491d9aa2111469f477980e201b448e8cfe8edb0714089876d0812320c7a644298852))) (q (ReplayFast.packedGroup 6 0x4ff2614cc5b0b26166c6145407971a164c5c553fb8d9e49329fcc5e70a5206bc15093f898b730cc2cb8c5aa7e713942ea53ed9d9a09ec6925387a70e4ea62c9859b18454e1e615859718a928de3278a36a6e71b3c37d537187020dea7e3cfc71fc54dbe18389aca613247c1084a238ca2288a951c23f141549f63678f4e99471bc4651520f847e28428cfc3871ec6483c43f85cf1ece21ca61ccc710b3630e2863c5a1104e229472b89319fea066493e4211842224c45994db185d63e0a498d26b093624c406f849d1f72431a498cdb1126208449358fb9090e126c24e80e109921354019840105424a945958b3712462cb42d08cd11f3e2cc2887c66d201e467a7eac30706fd25fe4bf89889f4f4c247cfc6f127e936c61088b351b622cbc1089317159e3bb4598926b16562c6c3838597274136c61088db1165d3dfe9c386431f3d36c61088b3724d636c47ff8b2b1f72121c24d849d1636037c01883ff0b2e4dbc59893090de24fb26d8c211166a121c6d88eed16622cbc2f79373192536c61088b2d24d62cac59b85a1166a1b5c2c98fff0e0e121c59787171eaa4a8c44b838105220c1c41592d506fd33469c3900f255930fe59f8b5116ba2d5c56c8709274124c69358930931b104c4c689219242213a498c3a10e5224c426a869127e6127a108c21124d642b424d4211987e155410845819f4e2622108d26b0936132461f85e7093a00840188db1090e16045af87050da6084459f81450b2a06f40cc8f7e8b0349ac2c086738b2a167458e4581890e49ac24d849d01c200cc15084c9187e36c42f38cd107fe037c49186730bda1c1c01080310da64fec9b882110a024c24a03814507821b5c0de837703320bfc7ea85808ce707b45a98b3b0ce62d3c9848ad5241e248c57f4cd1890e2ca45aa8a8d1686167420a85010a36207c426880910c633449d484b0987f49ac8878c3ea723103c99653718da64e443398a87169e4f6c591510f893a126c7dc80df218d30fe9358c21090e4dc461f8705281614048878c2f27ee31b29e7c41516494dc6243926b26e24f3a9ffd30907820ddc36293f584d618fa9b8c70718424ffc9b88b2710162a2a9b8c5ed0e0e3084a0993711052202c58f5371a7ea4dc2a09ca8310522a029ffd3ff16a54f3e24393cea18f15748635411882a104c5f9536796a22d245928b5726ce2c52a05c70528161b4c7a78c64987f502c6338c7b187e503e384940d8a024fda887c6d322d2443aa05c5950b32315a9fbc41526592186209851a8ce7140438386d30bde19dc36e93870ce62184451886d27ee1c52a04c4c90935501e5458b53280b4f6c59353ef90961f72339c5ef0a021c1c369882510be21dc2c093ef0ce5500e0cc829106f94e46383939116794ab633b86dd0e2549c6280932ca15f21dc93848a7882a4a42414c5010bda1b5c38386d3215e16844138829105621b443188a705fe49149568ff4a80308fc7bb5371963a10549b853ff967645a45a253fda5e62e5a9fdcb3b163a4f6c54053f9a3a23f4a9e7d3cf15194fde1c082ff06ed30862ca859d0b3230829fac651141d4fce01982a0a7df0a449f753f183320dea9f7c19905fe0df29f6c5490aae05929f5c29124894fa642c87f2a7cf0c1c952839b0dd20d446438344a7c7007c84e53db8b3a1c1c40553d98bea42729e7c70716522d542ce880aa11317ac36c9088a79b1b6456b53c98cea4e5a9e3c1f908514f163f090b2a65b1b4c99653bd96c219dc5ac53b38c9e26329d4c2ab24894e9e3298a14a7471b8c39153578cea4d5a9d0c6e10da2190c37d539785c61aaa405c4150da6225c43a8f551016212c25882ab19a14e4643d8863270f17bc33b866ca6fb0c1c1cd8378a6eb08440a253739102217c3368675230d324e3218c92a6e317ec7ba90969f934a447e4536f8cee49929b3c4e512a94d362648498a62f0ebc988c6ef0e4d4c3e32e90cea6130c1c95c530596a24bc63288a16a5d30fe496cc4d1093124c64988726a5ab06642bf52a396562be45678b2d166a2cdc2d0838711354a1633a9264a5071c1c2f692779f4e17f2932c7070bda4d5a92bc6f10d99258e1e3871112c5192632a864914d1493e4258970a4771c14214523781be0f02916c6ed0d99487636786d116a548561c18de092e702f44b9520f870e3782902c2d723fb07841df47df8fbe0f3a8f7c82524f546ee083808ea37300c48d3c021028942fe85f8fe294e3194453851958dbe0e1c38a42038406038a80fcb5316c2407c5a55173875e45ca8bfc6f10c7d45ce377872aa2df20844274f7f9efe16028b4c6d7249642ba887cc7f18ca1c14887501fa03e42ba8b1c8830dfd453644086fea22f4dac24f510f9efe42ba86ec70119b1433e3728634a18f0ffc01886e70a924dac1838164a18717bc7f650af8a022532856c6ed2401429601a830f20ef14443664fd98a0216047ec851aa0d714440b09288a0cf4a4444050578a2204c2828c0f90eb941164118838a03f17b49418828879b45fc1e6501b81ba087a44fc89f1fc519ce2f786770ce5404e92487dc9bc349947b14ddf9bae37843888dde9fff1b3c3698b349ffb075c0714ff180ce41127f6c70725093f7638288691f93220484b4fa3817a242a7cfd24f19253e3e44086f89ef311e40cb4f6588fa119431c4f598dc61c9a7abc0f91ef9) (q (ReplayFast.packedGroup 6 0x7cca278b0c83e71c1c368883f03e60c8c272841109164442191c7070da20c8c4e2856716350c8e43487db03f24d442cf925d1eb107ce41f87070da24c5c1b188910f8621749288b0909164fac2bf8f5524ca0bfc0cc82910cea0b141bd93a30702167c7c086b30a0a2f2c0b38e59064621a441d85d526a203dc27081f3204d0c8e034832312712f2e36892650cea4e8c2cf870726a207e42a789dc907f20fc57a4955891612ba41fcaf709ca10442458955095e2c044048eed107e51922e2c5590aba17124f8d44f15f51fe62cc87f928223dfa3fcc5990ff216645e589ed88263dfa2e2c5170b8a4f6c4f88afb1806317c4f68c2309ca1c1ca2449f18b321c245f18b2116225164272948313e12f8e2cc8bd917a251645f153dba7b62bec59f8707163a2c3427289c928931664a4153db8b321c2428093f70a021c242cc932d1537104c58447f9a8b2122c9ed8a9a88b7213c3fc845aa807040c04953eb8da2122c38488911eaa500c2bf51a7891610546468fd9103e066443193eb06f917160d49449292a49e42c794130b8617141878499234e50b2a07d40f16a14a0e36892828aff208c42e857ea2df32348b78600a92b007c0179478a92706e4a48c1bb291f01540a2548d85ba428aa45c707112d52267f18f690e29521e06f84fca90b19d42cf93a2a9071b4c9e353ab8cea4eaa916c50f24594f163678f508e1b07e49e2870ca903134c24d547f8a1e1b324a6cc17129a2c3c5968b3928fb103c7bf494d982e319ca3e86ad982e51ec5998b0b166e122ca3184e50d5a2532a3dd27b28f62c52a3ecb2b161a2bec36984e5278e15744e4547b89161b4c280927128ae2c62a3cc14522a151de20784e51fd23232a3ac827103a3232a24c1a9289151ce2b68356a8e345448e8c05903793dce27293c68aff122c7b9857f0d76167c33686752745147628e91d126a1219e1be886706f151be15584b0a8931b2c28a9413003e512292dc19324b54c5e18383af284a3e7c98b8fe11f9a14fc916546d8b36166458d52a7a54e0f82a13c3a1284d36be434883b035210a42ea81ed0b3e06ec6d78de90b1951ae1e08fd298ff1c143838c7ea8d3134c24c5467a5e62b5aa32c59f0ba9518e58d9307166d1cb639687e50831518621d88aea8bf167c39352d58b3e4b52610c1f9079d305e6108c16a8bb1bb4a0f527b8a02103c2729457191a122c40d944324f5516e9798acca3df0b341ee494d8b4247bc4a654598a02122ca2bc40f09ca146c2578809103d49d693a8c8ca08b2c6c5858b2b1666411459648718a0221c28a8c1b922a206f2620d42518823e7aa28c81b10d21c2435c870728a2146aa2ac7090e0e315a620c6ef075e0c1c98b93771f9a14fc3664c17982e30562cd85931829305e60b85971881514e5f4859b17f5319e3838c66a66f140499b5451984a103c602544f8b7e49aaa26c7090e0e3112a25c6db0db22e1aa24c1452875511e17583c8a613034498448c3817a230a290c5990a413f662ca8fd8a88b027c0159412a8872d7c2d08b3ea08b122c2729044a883134c26a93a2a87f1c243838b3ea08b164c2ea90450afd50f636d9372a15b122c856543ba85a0de40ed81b8a1371b3c84d54398b36164c58e543786f20dec050942ea86b027c050837aa867031c068821f266550c60d29412a85f0c341878034a5a7026c969542786f60de405086c5284d50b60dc81bd01fa087aa15c7090e0e3192a14c2cd0541509e1d08fd306f60b643925425860e0ebc3779421069945ce1839173075e1bbca11c3771f9a1b32a0fc3a10e4d502644888231ee54fc61f98498a60f122c93852af8bde19dc9579306a51f12bc94785d4a6e30a449f8536f84260f72984c0dd03d23f4a938c5930e0e2244411887b10c6168472b894d03321aec35986710e2e4926148937098cf1c143848c66a3a304cc0f681b89f4f0c1c1d783789f3f0c1c1d783769eff1c249384c3f87e612725cec6d70db62e72108c0a304224c247d38f7f16924c2459f8593093a100424d84d51f7208442438c3f16ba4c3c2b29366987f3dfc984849d0066126c0708b49080213547dc82110dee2cfc2c9936f1f3e30fa856d249218d3dfe108854f0422028c9848f7f1f4f50242f3849b093a038406f803307fe0fcc4918529035e0a84a098fd323a21b149004f7fa612126c8569309093a10041ff8033093613540708f7f1f72121c5a08b4b16c216846688fa716b1316662c85970b2630c262ccc590b36309aa0bc35d07b54ffe36f9416a7f31bcc2fa86cc9eff4c2424d90ad1efd49f658f859716713dfe984849d080200cc24d84d5099203847dc8211090e49f449182a1254a4fe42f693fd1efe3e7c367941f1fba194450a53fd96523d04440884912be153458c53f9968a2cec5aa8ad50b423d8c668888327fa2d3a93ed309093a0fcc1ff80330936132406f80e10422028c9fc9309093a10041ff80330936135406f80e11f721c1c10884870542508c9ff927d26de50729ffc03318523dfc9ff941ea8474e1c59d8b55168a50642d08307257233445a75421990e0ddaa0fcb470b262cf2a0ec6cf0e0e506e9798adca8331b3c59d8b5515fe2d1456a85a10dae505e1c38716a82b2c1c5a693c713a94fd6a0986c50c7e4fd464382db06f5504e1be837928170b5c15053fda7ea1b148634c5b8d9e) (ReplayFast.packedGroup 6 0x486a433c5c110cd31dea1285070a6a45ca637c491094204743404c2f8ca2286a60fc6512801147641f851d166e2d7c5a191a716512e6e0b3835e8a3b20fc5af851f107e2cdc2cc81a906fa0a44367870710ea3d5440e84870b1e36fc27f859f0a3921c62cd8c1e8a3f20fc0f98c7f0a3e31f46378c4f18f2166436988710d960bfc364830d060e2e5436f886911462e6c630850124e2442498f4b9b972a1b7c63c81a924f2163c2cf92ad0e2631dc33a92e927e921c60f9851f18de20fc63e8c4f0da631e44368c61260e30da28fc1f3169607cc28f8a8a90db06a4a0981a9006649ac28688278b7a12642c7451f985e20fc28f830705fe1b2c0f98b610b3207cc3688c7f16ba2b6c2f686df10e22d0428085a110da209c562857a90e307cc5ae81a90b1e121ca02451f8a3e30bc2cc81f30da220fc63f8abd16c221c463285a110d222444518823266e06649be837917360e04439487183e621c495282911f4e2d02438c1f316c207cc56d8b41212a06644388381203e0dda84ac37d203f0a447d3d01f158b122c5934abd83520df4a099495041e06ec6f490aa8a3f07cc368883f0a3e3e9c5638ac5157a4c1c5574fa783e62d740f98c2f0b32147c87c8b408a3f147c22dc1a9107e1b2c183830f24f2163c99a85bd0b8251ac066845b093200848a880b1030e06ea28fc1a92826007c1bc838103e61b4441f8c7f185e166443a881d16c249ac8a8859f02662c9c20a87170d66147a62ec7b10fb5312628785f324ad21c62cc85a1266e4254439483f90e22d1493d8871165e513c5a88daf0b321b3c43488911102217495583af0dde3e9ca128f9f107e06641988291249a1bfc35886b30db219043378c490cea317492185450c714aae367859925e62b5293dc871127307cc5a9487190e22a0c4388b49289e21c449c524ba14e13aa624d48b112220ac42e857d189219ba888c1f3169532c607c84ec90e332c4888924b0b32513c37686d1287e225c415927b25563e9c0cc945f10e14aae2cc86d110d2220464987c728cd49ee368943f10d2220464987c71679492e65891110b32513c1d791ef0da21c242cc8f7f082a516a907c6c9115d47be368943f25e62b42888c1f3151607cca278cb116822d742cc90f990162c9a807c7e30ea132564268c949fa7229c4404f75a49621c2658d44f185e32c460a944d0da23dd47cf8291112221749bb867524ba2cca7bacacf27421f1c5984cb1a89a0ebc60b8c57959e312e36892f295732ae437f4c498b3e19d43954c2f83e62cd2614d4270742507c0d087250b8e13825eec6430ca2298a5ebca11241e194437c8ab99eea3812556c6e50cba1c0a270c6911fa24dbc07141f383e62ab455c8aad03e630ac2708c550b2e1564a3e8c089573153c6244aad83e62ab42708c2f1572153c6254ab9a8aa315c559c59728192ab627081f30a9e305c49c8ab9155a32c47bf8ab29273305c5968b1f1672202e383880a925b10ec31c483f860e508448847f9805e50c22e2c0a321f11386935850d03521b9c822830f0b7a513c2e090d90aba1fe222dc21f292507ce22d81f32222153c6218b55167616842e2445b907e07cc8888c670da213849f3943908b62cfca21892d15b21b7c38b838112722f4e2a78b32929b4d6c50b49399122208c99b819926a20dec7e981ed23dd116e41f81f32222319c36884e10a9e21ec42689390b42319c368855d27ce156422d493995022cac49c823f141d24e62f685ff08261564586483f83e644445a18c290a9e2cdc7bf84130ab22c622e2c5590a9e171222dc939107e116c53f483f907e2534280927b131a194c505494d8a0217b45848acb234e105436f82ff0d7d20fe41f8b0c88b728344e38b1b16161394208865300fa116c9ad47f9893200842a794788e334974807871889c307cc88884e116762d545908b51260e1b4c2bf46ada55619ba270c1f32222319c368894d0ff21ab45e993070ab2164c6338b1528f613825e9cb250ab2153c2c986d128c62c24280933c8d5b25340f99111165215642a786ac8ff307cc888894d0b261b446338bdd0b4221a441d87f9260e15649f98bd28ff315642a787f917ad2f762ac854f0ff22f729a3c3530e05253688881f3163a15642a7894ca67b104c996480b8916202a98fc5a10da621a498f88a325554c7e2d0859310d22244451882310ba1c6499b866f07024dc2950d2a10bad4c5e0dc942d01ba076c7e9525d8bda19ba888c1a90dce49ac28685bd0b1e411424c830f004245442a793d2a08b4c7ca0945818e0e1602813c7b510a1310e2cc8593188530562cc8c149cb308fc4d74daf8e121c1c62f4c23820606fa5f1c87b0bda4cf2308c2570c212f2e7f084db1eb127c600f802f0289170e039917a83e71b8c2ac81f3284e507c0cc81a90b3e153c60b85c312732c5459f8b2528ee2cca2e1cc170b8617165978b21162251dc59d45c3a08a170c20985c5107f1b4458e84e50baa514441d45c5a8ea21c22e1cb09161a10542458fd883e707cc2e2857f8a9e2cba0f9c1f30b26166ca278b1c83e717142ac81f3162a15fc59f8b330352142448f858f0b86121c974849926ce1004344930e8aff1b443848b0309c32c9459984e5278e0c8e2a889d083e717142ac81f309c227c419184e50e0e1b449e38daf1656159c4e4450583524d1a270c5590b8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c18681f110520c34389830706f6154422d86c50d9e1c1c0f983a1283e167c9e1941686f71c4c18382ff061a07c441f850306f62cec59785a10a02199a1bdc1f1061a20fc38983070a0649ac2cf86d71fc61b2c0d4858f10fe22247b3884106f63f92333c6d70d9e1c1c7f19169110221fc42f88771ece19ac33386ac8e2707c443693a90e26116c436830d03e220e41cd92a518ee26b411c82a1059a21945aa86d70b423f8c44488410bae07b41ee48658d9e3d44631483983e20c3422d87130a0e36fc414c5030dae1b3c79b471383e2219441f88288a071c1c62d445b861a07c42818713060e116ca0c8593280e2f7c8cf8c628e2707c441c88d50e264ea246ac1f110cb21b462148398a0620a618681f10e0e147e3678f4f16a9140e41f8c77289e0c34367870703e22b549c392f2861b24e40f8c30d169207c4281830d150624ac5a641f183e20c34a278503060e2b4c36d87070da249f4926450383e62d2c186c30d0da207cc5ae851f16be3ce42818b3f0b263d3a281c1f1061a147c5af81f316ba140c36581a90b1e121c46c88810a9a201458a8b25082213947ae451f861a07c40f98b5d060e2b64368944f287e4d3c59f437b8bae0e040f6837b1bd206ea281c1f1061a2ccc2cc851f107e0c1c9828b251fa63d1a186c1f1060e247c432830d105227d4a1c81f310722a045468a750b42140a41cc9f5105215441868865123e07c418381f315a220e436b88d48a0715442814ad18bda20e42d08ad11ec6220458e884912be153458649f590521544186886503e20c1c36281f30742507c2cf9439282e1c1c36893c2905320fc186891f03e20c1c17f89f515022a3453f8829091629f24fac5ed0e0e1b4441c86d7183e283c506850110ee4a4a41ccadd0db6307c50d430d90ca247c0f888390d9649ac2de81a90b1e379c243859f266a513c2f6830727fa443c66889f50cea3d8c1838901061a2b5a562cfd107c1299e2cc859b16f520e60f8830f060e247c0d4944f24d6167c365858f090e2194a368839041e06e409f81bb24b64a9a4fac88110fe217c7b389f5248920e6a49929d107620f441c885f11063d9c9228f4113eb49247fa4865923e07c422d8a67060e2194562859313e92b1657d8ac51685219618388650b26154438383070da2312c56489bd03f249349a886d90b3e3bb456b4a6783e2116c60a883f123e0c1c4fac7070da23d3ca0e445b93ea116a4adc501215d247e0f881f3123e2d042c9830715b624bc4998a670a3e17b43658bd716c2168436f8b27091633445ac895b0cea0c34294854d080a2ce458b430d860e0c3c18686c90d8a050c01a843d27ea18d41b881af0d4a0f725ebc1f103e624bc49986c51851247e28f81f10d9607cc48f81a90b1e167c243854d164e2c5c2cd8411167313949474a6783e2147c4fa85510e0e1b1436881f3160a274c5a081f90b2642548b08b6107022c9c392848b250927d62a89433060e247c0d4944f0b824c5ca358143019a087c05881ba92631c1c2cb940890cf1bc436687198be63282389c91f0b7e14240d490450dea219a0f8c1f1169207c454187130e3224ae36b8bd692531b6c60f471992521c6438485710e2607c43688b4d18ee2b4c93e92f2925307c441f8b4c91fb1944533471983e22d34a278b388e2707c4888451d902e1e3a281ce571ec50f3e28e8fe28723154459941f198fa164c38c8391079e16840f889d10aa24c14599909703ef140428e41f18b421b5c494892b0b26236443f8889110614747b38841218e140c7fa87130bae175425a82cb03ee07c43b388030fb231ba46cd305212d1476440887f104a3d9c498857c879f0f3c1c8851d11b22d7a1c8c39118fa1c6464a86d714fa122c863888311fa27d264ac3cf0a3a2a3446cc5071b7d0e4663e871907221b5c60f90ad1415235672b8fe287230e442f6871911aa31dc50d823f0ca2325246ac391079e31f42c987090e321b442838dbf28350e461e78c7d0e32147436b85a1183e23541c88a0291ab4df475b8a0c8723168436b8593183e283446c88d51052469c24683911fc5307e2f68c1e8723220443f8889109220947b3884127664cdc7fa85d70baa070c1c880f70eb9395e43f88891ece21047fa85d7070207b4a0b43cf98fa164c38487190da23d3c72b85070aa231f42c987090e321b447aa86f518ee2c1ca0a89d510ea21a426f81f911061f6c8b083cf0dfe0e04171864128461aaa7aac5930e121b442a692f3159621d432791629d6f06647ba489f8dae227a72bcc7d0e321b4428e85931ea1312e2c987091895325664a85fc98fb21b438c8a81167e283c11f865115712b16568919f23dd219e0d4886724d52196a1c91ee8e3307cc28f8f550ae2141c63e8dbf0e324a949be86f5048e068499082a101c2172c88b88650b422d745458a19047e2b1475b486583e62d8238cc5071b7e2d842d08b5d15b61b7c38c819910ca0a441bb83811fca228c4128e5690cb2d747d388651056395e593848b1cad1c665ae837906fa41141c082910de24ef438c4c7d9eaa07cc3688c7d203e42565ae9307164d407e6208b6098fb3d542c981f30da231f42d08b0527fe2b6a63ec51f0a0e15447aa85930e1207cc3688b0516c2274c37681f922c20e0463e4fa796ba17b456286709eab07cc4368b409b7f0e843768c7da846) (q (ReplayFast.packedGroup 6 0xcbc36650458d964a1a80fc68d0d55406e36186c5026125ee2ca859d12f5395e065820d1cad066e075819a9eff16547bf4fdf8efa1d1a7e9c62f0d993eae10b81be9f4f07a41df458f8b12163c91081e301c52fb6a2985990b3a2fb27bac6f30c75142e284850b1ed53dce997814128653d766f686370d1a0a7a7aac0cd20353d460eb8f6a9e9f0c2c7b54be7a66a209c01a4b9f973e2f9a7a0c1db036d37f637a947e96570a4c157482b8b5649a2339c67310562caa6d2cda519b237f46574ca38a0e328a1e4c2a707912f1e3858707178d3cde0ed8c27043d3cd61c294469d6f13942cc9457095e1ae488649699dce25a47444e679e223c7c3888f2298672a94355487190e231342ce8c329caf3dac0dd4c638146318a6f3c38506d537361c18adc9003069c4004dbf859a0a8a4cac50d1329344e86c858c98fb038463e4cd185260da2650c91d036d327e0659486851f0bac1474c95984e471a63ec0cf05f931de0228e6698df077c093816498cb07847b54c6387e600d262dd06f18af002c4214c25984a2a2a629c3ff093d312e16d826c988f0b7c34a4c4389ae11025cfcbc907062e7a620c3850795209e28a81a7104e16242c58499034e3eaa532c1a30b1529265248a6509ca2952568c6f3170e1b3248fc91f15a12d8e1c28b62985300ec0404a2b945228d41c18a3c943f166c7b94a1d9456287450f4939927233ac9cf8e7c984f033406583be984b2bc41498b5c957b2af47984c158896115c6904bdf8dea41da5c3c309170d2f5e02c9166974b0ca43664b9d82ae065a552c0cd019e1a5249ccaa512712e1e185803496f7133427e4a2b870e0e345154b6d85ba09b25b3c6d72911183e36b860e967301a46e64adb8d66146a568cba5071a2db255ecf350e223c52438c59910e12a96140827519f527b66948f0304f63b424b8d28b0add256e1c2836892733afc9cf8d128fdf01ac3f7492b80ba051248fc387070a2d9a47cc1632511049609181250d9921dea39870290db033c06f821e84070834101482583b60efa1cfc39f1d7e09fc68944038a1e100a405c8e50c96266a400c5150b150e7e13e828719f50e761ce839e8ff3144c24c46bf8bda257a1bec37d0cdb152c0f845ad819a032c1e0440d86c20d221e7ce891d5a19a475243b38bda19b21bec6bf06fa0c1c3fc437d8d7e1ab42d68c6706fa07c41d98b9d16662cfc40589230b3e0f3c17f8b5f260a14042ca86d10df2327c440887f104a4a4443b8f670af6105420685eb1fea0b2c400480b89ee504493a43cf973a2cfc2ca8501079e2d7a2d6c1f1157a1b2c18785ac8d5b07c410b86ad0d8a24e21bec5ed0e0e07c435f821707661b441be86cb05fe1b141878307127216b4405886d151a1b5c4ad88f890db21b428085ed0e0e1b4448f85010b2a17b438386d115ba25c4594480b8d8a085c49c880b14fd247e36b90ae91f3154c7f18aa5110221249d9486d96861b5c4f647f98ff207c410b92a507360f741ed82f905f60d3c150801f028a02c40df480b966e1b5c60f8a0c8d5b07c448382170d5a0e841bb83dd05f21a9c1508923004a3f7a35fc6bf10da0c1c1d9892b167e1c2448f8b328d7f23e4436830705fe0ecc49587070bda1b44339945b082a202c5408a750a021b6c35f480b901647ba4b8c6db268924ae0f886cb125625c247cc86d060e1b2c1d981f111f22b444b88b2a95a324ac59548f990561c1c62b486d86fa2ccc43688f9156b16542ce8c2491f32cfca078b2486fb23e40f8837d0b2a469c7bf84130aa62c221bec3b306fa23e4436870716861b5c3688673249923e61be886d07662cac3688b371636165c7a8437d8766513c620837d11f22cfc384891f8b2a1b449798ad891f33104356944f288a1b4438388f90b2a469ca2d48f983e22ad447c891e956b2ad449f891e956b1b6c4f6cc1f141d0df65998c41289e2cac1be882b8b2e2c6a1bec3b3289e2caca2686d125e6522c43a887b16f620ac44188630916324c9228b8705223bb496a837c923f16d437681f291ab1bcc31b43b383e2247c36582ff0d8a0c3c18388d50766085c49c8b350b5a20a44f6466b882a19aa4f6cc7f0da22c9c5ae8adb16822d8420a85ed0a021b7c35f45ad8352163c9f28907042e06a493c85b10b5a524c92d8ac492730e841ee869b0e490ece183830f0d8a1b2c1d98971105227b459a43b383e20ec42da913d23e21a641d985e70aae085449c49f58b6a3bb24f6cb2716ba2a2c4058b40927324e40b285530a9225cc8bd49ad86ae1c0a4b8c307061e1b2c0f881a924f2163c2d885ad014651ac24c80cd0042255c9ba91509273006c0a2932e925716bc93c491f8da207c446a88d91052247ca15892b187a319420a9299191924ae0f888d511b220a448f81f10aa607c446c8b41234e27b45fa491f91aa07c455a8c1d18a6236441488d9188e122c2f687070da2154c600841110f63fb4426880928de25c246cc5ab24d523562aa81f09153429c2774865847e3ea20d0c1a1261120fe454871490731ff44074829905216542cb8c1c9053311c2ce8c268e27167c2f346ad876606841bc466b88262fd2281c4130a05199e20885038ca64d6a186c4150619116e70a87011c510ec61d886910e490dee2dc8728861b104c5f541f3a4c61c8a0f8c1f1168a07c45a881f30b3607c459041f38e26) (ReplayFast.packedGroup 6 0x1c445fb546f859209fc811546b8f1a2592a33d0a709d951962639036a5a30b149684efba03a0e5473dc013085934a64f68eab1da209dc69449ed93da09fc13c8cea93db39f41428cfa873f0e7c4f64cd79df6335c6714d1399ca046a67cccd519a738fc13f8cd299ab0a1413c8cd499d3172c68980e299cb0654906411b823633e473d8ce5023633e473d8ce8a8c7041c8864b63870e2d8a67cc11b05060a1413c8cf899cb09f467253478dd24d1a3efc1f90fbe175aa2fc44d088a34f2a2dc10528a70654049528b820a495e029808e9ee7041404949878a0e495a4bdc6c70d864a2a492cf73124a194446d49518e121c2c4a8497992f6261c2cb8978a5df0d841a34d1381aa0344051809f1a254b961498be2a4cb1b449324ef585263bd26ebc16b1bad101e320844f080d3dce499945325ca1ba432087030052006c1a992ef028a15847b952ef81a2031c04e809f25de06da972d45328b64b940c68356a5cb027404f92e5036d371e0b58dc6a8b719049db54538c8233c40b980d101a6190467880a1013e50d41d08c970d8a514a73dc27f050e0a1473d54578eaa515682d924ca88b0c1ca224d498c123522a29c70307a64ccaa28c0d301a205cc1dc4d318d8a34c2a26cd5d0bf235a277ac6771de951260ca902ca887028404f83af1fa950e62d08d26a863180c21a476380d603b43b153d1a0b610ba891c7f527a1227644e91231d0550b601980310621409e2df9186907f0e1441f8c408bff10544c442b5856a409c2ff542b966a1054593415182260542a13ca11168a08fc54150fda1fa4932a12c01504b9508e3a2807ea84340ac3f2541d81da493425193aca837074464d541981e645caa0bc22b24f55056863913ca403171c90054118d1a4362804c0f9201118463708610a81f1c2c7c1540d85b6428aa04c3ff0b06127a948d2911f1d501e366863f0e7e501a8d5c01f2355501e16d833504d550167e490af8a6218e27e4c2db0656428a761c4db215d172637685c90e4d1d061c686db0c9625b43a090969d0f103c2ce864f1f91314e2868c5292db095c4b6411b9d0e046c67b4e879d0e09ec13b8e9c9d0f3a1c1408ec2a80303c414392f2a7ff17440ff53fd8a5e428a178d32f05020bc29fad3a3239a3f821b4c38d06020da22eccda91fce17629f5c6d3138d4f9605082d921b14f6e16382609b9313146e453d381ce020a9e8c1c701ee1d9a9e3c2d9053d4f0e9de8eab1e0609d476853bda77a0a0c13c8ebea77b3a4c13e8e7ca76742b439353a1882217ea9cfc021011d4e1e11f8b5294eb2b5411f8a74a65f00f49975375850e021a9b8c03d01014d9e13d9168a6a709c413683330e7d4d3e08c819ca68b4c8414f533d89a6161c9bd53378ae2134c9bd50d78462187c13642f1a1ae0bc299ac6190d994cbe140807ea63f00e4040531789924fc2984c01d26110dae180836a9b4312ec2628da0a0130afc8048ef6a61300c420f530782d23592979c2b905ed4836083920ca5ab040c0ec821ea58708c416a826aa4e349c4138812b01ba0592956d42d03b206e2955c04f02894a9e081821e90b7181c9c4879d10b6196294fd241085e4a76007801520194a661f99468a52716bc2c5528f85ba09c2772c0f11dca020a945c6890c694a1625a84eca4fb17cc21e863a905f16940ce877d105d082610483a507bd49ee02f8c62a4eb16fc90f4be38da22f8a68dc2bb1a3541260eb809f0216412287ac06521e949c639f826ea4cf18948fc4fdf80760454077819d1fbe02024c5c4a11315498e0e98c9aa25f041c03681e9225d496e05082d501c5493625e83eb0859492608a81c303393f1e0e981549c4711fc0838e1f8bbe2dea706c38128bd37960788082934321042cf85d6933f1d2c040499d804600642b293d093370b1c1c9493b9276156c45f499986024d4a4bbc59b10d125b6180831e924f11247a5491580e601c40378e231c1a183470f41f783ee24162a68fa2920316647e346d58b3625da0fbc6e7125e14cc37686f10dea1b9c36a86c5077a036406b80711202245449a89271fc63e8c2ad81f7078624141c688d706ba4a7a0fbc59924d624642d081f692a71bb4039806f0a1a16fc2a4494182d605a467148fb80e201bc36486c10691239667d860d1a41202e9618082877b23941de899f017a15644b643bd877a266c36c880b1f1e21241de899b1332360c47d43bd877a19444cc43bd80e601c405e896d0cbe18e46f286751342267484b887911020e0442f922512820ef44a986f100e201cc31c86750c761b244cc837705224972912c07300e201bc911c6f31eea1b241a651f185b247be99082a0a38f18c45b6473984461ce465948ad808222b277fc4b71dfd3bde15f8ef69daf073476b4cbf82d232fa65ec1e9197936760758d9ca2f303a48bc4bc78e0a2f1a8d3c069244915d63848574a19b0b2c8664c8580d2321274ac09b1d2941060339040a1c3025c870439580ce0e5282cc60d26264164130517b8c1a43cc08b517388a600fc04051698f321d2c03f800704b9458e0b68eff089a3ec40a78013000a488a88bc09727ad44463688868a21f165c43a510d809e0232884c6a10e5143e602e841ca1b3042c84150c78d1e499a2dcc5b9240142be1699300a15b0eac1d480e2843b08741ee50ab8b4221ca84ac053012141de0b08348865f))) (q (ReplayFast.packedGroup 6 0xd41fa8d68aa030744a7fcd650662355aa7ec42f256a180c3048d751abe2db400f902ca9eb03e422294f4a9f353b4a7c54fb838a502aa7cc0f700d612d404d94f31ac6435ca2a906129ef07240e2940b1ae153d64089284a9e7120ca78d45b1ac953be34f8d74a1af0adc15c82bb057e35846af90d71ae953b62228d6900a6110ca75d4b7012153a613a8223057612dc03580f9019e136c26a8d711ada026ca748d5b03924e34830860920b635cc92684451ad252dc18b54e9813612dc03594d7249a1fcc82d901120c2096c0e981cf0626355c8a78d58a9cb535c6b180f9050200f40418745205653946af94b529d15396a6b8d6301f20a0401e80830e9a1efc3a2902b29ca180ca7394e99aea13549268d6ca9cf358c14080f9057e4cac17982a71ac153968808d6d09aa53346ba54e382064bac64c94d7050200f4a6e54e1850a00f491a54df846a08cc5cf54ab898652ac6b854d38902024a860c2991ac5262e7eb885987ae359232bc3e529ae12dc21685f900960f943f687e71316195c6b64659850a0a0c64c90c11ac5195e3fa874f0fe62164a6b94dd1932195c86084d51ac6534c32c54dd81e6020aa69c6051aea18246af82dd00e21fd43a7905b124a12dc03580f9244e534c64c810301c607040ed9061057a359a9f4d3e9085d43066b2865705a64c5232bcf991ad20f940c894d71aea18f430292b51ac61fcc8a18859289a195c37b90c11ac9536e0c78d64a9b303e427854d7889a111464c94d59f3235a2a69c0991ac218246438d5ea2930a9c8a454d18c36357c11480f910d6416c41a84c500d65334301932b2632358416d931b1ace07446ab826f299f0cc46b254cd889a1ee626284328f5f19a415c8099256e0a9c3d790650fb21ee43af92d107120bd2a65c6051ad2513422392b527d34fa432c53e3a7c6023aa64c08504fe0a146af94c7922e3572a62c1811f09530e2699408a9834b0ca5fc32b1ac952f61f583e71ad635a423192569a9702646a554b9862652a66b09497a5623562a05c5351aad45ee083917b088615e28bdd17b01ea356c7cd8d64a2f73e546b982c9098a1834a5d94b910d61a143dd810700da0b8c94f82f703820e246b39497281635c48bd84cd07d64b3ca548d6ca97709f413a827b1ae6357464c861b1f2a35ba30dc63d1ae652d464c861b1ac950eea1d8810a9731834262905b20ea10bc00a8116a96f06546b254b581f20b2413d844d1b9152a66b18d61058252a464c80f11b921124a59d3171ad152a62648d631ac20b04113860d04ba41d43dd879d0fb2131433a8251014601b408380511f2a35cc34294a91ace0b84723871101c6356ca58c1dd1ae152a626294a91ae252bc7d08d5aa95f03d40e494a2a9531324a548fa11ab6070c6ac8587093552b634e8d72a95712f425b8d6d1ade028c89754a98572089c304827d04ba1e743fa80990c7a1314a508d6f01ea13346ad85e31cde110c8904ff59fea358469b879d0fb21a0433493691ad93fd626b81e900da4b3c0818d5b038a3fd2a53c669294b4ba46b65497857609f4303940b04ba1e7440b87f5098e528c34281d30392168c6ab8d5b09e210cc6b78d6b08d2525aa51c60704fa528404c80971ac235641b9824ea9430aec806940b8442089ca058d60a8df181c477946ea93f4ba46b5549d9aae526e2a28d7091df000c00688eea4a3026c25a90229feb15146ab4ef7896e3fd4435905b1dee10ba7fac4d3014601c40e082bf01f212dc342870f1dee10bc82d881109e21734a34891d006235640e681c30396359c6ad8d5705b60cec07188ab0432059277bc3e328d13b566d08d648cb70a046ae463d896e01ac225949b0cb63bdc143827d050632646b28d5f1aba3e6c81a8d5b1ace071c76a92b507c6003c1f5863d1ada1744a348d709dab526c32d8ef7050635741438c991aca3e6c6ad827d1abe40d46b381c701f20afc25b806b20b6418404c889b990e358232dc65b050e09f41418c991aca357c6ae8f9b206a356c1e38d668cb7181422582bf01f212dc0358c8f1922226c21787f320b6216441a88110cb2196c76a8685196213c42cd91111122228c42e925120c20e242d18ff491370afc07c8605089612dc035800f08661fcc82d8859106a2044830865b0d0a32c427883890b46166c44d549b8c0a112c25b87bb2877416c21951e383063592891c721188d43ce26293591ae936860e08da11ab641cc0bd8129024e35640e781cd1ae2359c1e98d15019a16b41dc85b5287536860e18d59030631ba450c8a11ae609e46ae91e31ac922868918443243235a423784811ad6368430683e521e62282891c1051bef526404948a1a43235a40828099059201a430688a1098a0f9418990ed1ab635946fb817f1ace024c2218481085e448c6b7549982fe3592a4bc10302f2024aa4ac60d07ca131421a4243844a0a9c121461b832a3eea30ac61b0c292ee62308c8897471c1c5dc4b6b972e2f941c18bc096cb2d945b5838d17452d961c3838516c92e7e29b852d0d99150e29e85430e7d247e48f8b9ea9171704532506d81de41b2a44c55b06c12ee6384870b177137d6a448df5094e35baa44c4ab094235b2a43c5c90d29520e07a87a6a8ff17047dc547d87ca4ad2a3dc021088151e62638842a8eb0f9ca39c4a1250a19a440787fd09214a16250928497ef) (q (ReplayFast.packedGroup 6 0x434c9948c570e8923c66b884c711e20c4c8008d5d206e559696180991ac123c66b38d710e22131c33a80ef0382414c41a90cd0c06490c99288f1206e3572805c0ef078e0a1c8058396aac70374318931897bf03bc0e0844f09861fbc8b182cb057a35bc6ba87618d42358a0f5c95d0382326404b81eb1ad61814262844f0e6a1d8414282291ab907ae0f68147033207ac2a1811912ba037464c8761097613046b78d6d2ac60fe40e080dd01ae249464c891706264ca46b4805f1f1a318c5c3862b17bd1d8608c8097038203743b0495d81be032c06e80d7193202d416282cb057e35846b38d63046225740f281e11ab6355c6ac816d075a558e6ae803d050a4514a11c31304d50eb680083ad25f946fe03282c90c0e40344218007284545f6039892501c64b3c15b82db05a235846af8d63044e45f412e879d0fb2529c8df5561859209fc25984d7099613443428d711ade35b422b80f324a2168c278555f81e643d2a32c1db03d2356ca328d70aabb08cc2fa955d173e35aaaaec01f011e195c6ad82311ac235d416280990bea109c26288af0c46120439f8d6f0a5603dc6b881c921c9556e1628d750572358ca4d952ca9c35384301928ea9c302d4aad8d63200253846ae555b8572555aaacc9252892359caac94c1a9823582a24c2bd05965122aacc2b9058a51266b18d75021a133c8894f79862601d403584b701e651243a29071205640bcaac81831aae097c6af832b2656359c7bc8d6084bf113c13f860904bd512622680f302ce4dd404393711ac609fc6ae8d5f0452400419894491aad556625b8c990c0643eaaabd2c31ac1512607982cf0896059c25b8313065609b46b3860303a23b046b492bf1aba4dc43a2902b20762234009814c9ef30744a8347719aae195c6ad9537020a0b3c189826d0c061dc4816808f02ce110ca248f7908fe11b46b48d6f1ad60f9425b842f29fb1fc47d88152a8930414a2447718cae356ca9b8105059e35cc010803700a2014ca268d6519ca55546b48d731ade114432b8d5b020a024c2368d6b096e0f94a7e87ed0fe21f9c41984191bea51a424e8d710ae21dc2aaac34f05f9554ea6e82851aba35941989000a9b7042482e54cb896a0f9c248539f8cae18f46b18105273e014c92b8f7920594e7e6b483e529953e6e26a80a305be038c0f08d59012e4f5c641c2bb29a9196616d81070cae356c0e28f8b011e35a400f83e504da180c64181528caf195c6b2939f1ad626a46b98f9b1aba19646728d6ea73f040c6b2818f08da024a4c5c469273e3e1a42dcd5f135235cc081898b1aea554c6b194db2286024c8168d5d0886014c13c944d10b5262e6af898b1ac6554e4d48d7304fa195e4d48d73020606449068093232235bc2368d5d0cae35aa4c5c2d31315535634f8d628caf195ca6a5551a4121102aa7c44308aa11041f88d68aa9b358caa5c69f1ae545f649286090c0e35ac8be8d74aa930d940cf55479aea12ec07c8603056e14e46ab806703a2550c6af82d51ac24c6c41a86850e2255162988d70aa8707440338319220a418481f90750022098a882c00b001a44127dbc0f9056e0b6c16b8d5f1ac2186ca5d8d5d1a6e3edc8a450e58c06110c21d8d6b00d64392aa0c099044e0bb49c68d5d04f615e464c553f856e0b3c1688d5f1ace089c18c82630ee6439aa9ecd75294b131426094a51ad527e6153828113f154eea948200aa730f1c4218787066241b46ab5537838a071ca7bcd570676359aa4dc0990c6235ac035861f1ae6039406780cb019a031ca4d8c99020e040ca878d6f1ab6358c25b82b9054e0a0ca7b8f7ca93718c46b5861f1ae6039401e844f050a020c3a2874d29361efc6b182f385720a9c179549b821a35bca4d84b7097635ac3188d74a93704346b7803d0c06526c76d8d6aa93704246ad80e500ca02643188d75058a40dc4218d570392526aa99c10d1ade12dc25c949b1ad554b60828c990212356c0868d6f01ca0334a968d5f2a6654bc1365535a02a432aa99c0e5020a32640868d6f0212356ca968d5f019a54d46b5953304d954d60848d5b020a32640868d6f01ca458aa99c0e5020a32640868d6f0212356ca9694df1abd54c611a8b9eaa5f12dc25c8d6b0a8635c2a96c09902da07141608277194e40dc6ea8313097212ec6b28d671ae235d4a95c3d11bf554a60b3816d2a4f05946ab516b85720a9c178916b2169453e0e981cf0392355c6ac8d5b229e539464c552585b600bc09695250d9a2f7c3788272aa4b00bc16d8629297e09caa91d02b297e3dc47af8d6b0c06187c219844f1ae5548617184df03da11b408750eb897243aaa8fc4651add1c7e1b9858503d20b5c1e1871f268937b61b98deca3d347a46b247919aca40d46ae424380da1e543cc87911f62054c8378319000a4b246b3809f0af207849678d5d01c6358416882431ac55476009801520de1dcc12e551b8fe21fcc7d8901120de5466008825caa2f1aa46b955158d5235ba62dc811101a411c62d551388de18949598440aa23006c05180c7124a35b46b9808f090235bc23794f91ad5543e036810501c55436189832b0676355c9839030aa1711342ef8d6eaa13071c15e8842aa0f02641619060aa0b05ec6b2511d85760b046b1911d1ac14af613b8d650662357a1fac3f52579540e038932f00fe357401b8229007e) (ReplayFast.packedGroup 6 0x43321d6cd5b03b6359c0eb8d5900f6037c06e80d701a208cc1188d6106fe0d9410189b083d7326403d80ef02da0eb46ba8159045208c46ae8d61007a01fc3a2874d20761efc81b8d6703d6343caa65037838253023a1d2c920dd0eb664c816d01de01ec0e094a5206e4af40018005007a41046ae82bf058a1d0c6b183ad1ac14af60b6807b206e03bc0e092bd00fe002c99352bd80f2019403d81c101de40dc8a290071ab20b2c0f08d66a39f078c0db423581ba09ac065801f205a156c047407b8196037411a8d57239e01ec95e826b003e4dc6a4c902ca57b08d4a7f51cf846a355c06580dd02ce473c64c902d003e533c13550c1a18235ca8e7c2351aae037403c8d751aca50941988916846b037411a8313239e326403d807902da01f46ba8d5b284a075c0ee822926324b246b891c70c0635ac7e384c326e108d606580dd04d6007c114823502ce40b464c8079284a35d211ac0dd04d608cc11a8b9f01ba09ac00f80cb00f6023c22186571ab64b0c6b08099045235741388603038235ac95e861f1ae60a0c6b186a11ade03dc25b84331df61fc41618fb11ace530683781e125914af66b580dd04d6007c065807b011e4b0c6b08099046a09c40e08d75098a0b1445784430cae356c2408d6f01ee3bea8e7d2bd0c06032c8e7861f0c4a35d46b586591f23059c9c94659898a032c7c88d690626195c6ad94c11ade120432c8d6717be03d4a7ec6a91ac5530626283e501ee11145ef842f1ace1fc40f081e91f624b247e38d70a39f099c0a38d730ee2358c14191cf1ab94af606580dd263209b41388d5d003e40b404784831ae60a0c6b295551ac5414e2628d7480f7070406e8c9929fa35cc03d931904da4cac1388d5d284a35841898281257a35d404c82c51ac6355c6b2832b0d52414c6b78d5b2a5e03cc0eb92c9208101eea7e8d73193201940e086030c3e18946ba8d6b098a01ec6ab81e503be079c0ec8d671ab235c46ad82cb0e22025c077876480f753f46b9861f1aea18946b584c5193201eca7e8d7301ba09ac1148d5d1aca530432e8358a98332646b282811ac60f5c1e890531ab501ee6b58d750c06070418981530eee1fd4219843500f6003c009904105960b14a608d66a9fb326406e8285050e35746b28d63122e0cc41958d5703d6519698a8d5a82b30374136861f1ae6471c6b5826b0626180c0e080cb02b2519464c844f2a2a35c426194cf1aae53f4219551583ce07a40ee8d5703d6356aa32cd73205a46dc028944d136d056606e826b02b2355c6b9831304da180c0e081530eee3ec43fa874b296e32642278085001210c2a12cd5d050a0a04aa653718eee1fd4219486b90661fc203cc86b00f2356a435c86b1ae603740b68d571aca4dc46af833104e209ac311852f0e7d4dc6a52816d1aae14e46b580ef038201940f28d670596077c6ac809720c241d482d93711cde10d403e9424a6e318345254079a94a21ac6b981d903ae076c6ab8d591ace01e46af8f6f01e203cc994d5151ac521ae6b294a50c8219d406e886b1abe01e46ab833104d609c411a8539115d4b36aa28d6a90d7181c13f82c9038221ac6ab81d91ab603bca37844f149714e46b5486b859205b46ad81dd03b635c46b3831904c21e743ec90cc80f305b46ad81db1ace07746b88711098e359433a806726e203c407980791ac635bc3548d7324864b34994886b20b610cc03b8a4b08ca35aa9b8c1db1ace0b2c0ee8d710e22131c0eb8d59012e070406e91390ece1f543ec86850c0609c499583131dae3582994c1db1ace0b2c0ee8d710e22131c34292cd81ba180c302826d1aa254c46b550378cea0c4c06580dd04d64b0c13882291ac2357404c82c5206e5194aae8c98a06f0c4c9618d61058a026406e826b0452357411a801f04e219d40e080cb206e023ca6f84431ad6131477d80f71ade12044575037993207ac81b8d73098a18946b5505383d635cc64c80ef1ace070406e806520a60c4c48b92c304e235746b086250c3e0a046b58d751ac61314a83907126e21134a8a505383d635cc64c80ef1ace03743a18d5d0502358c34f8d7505962f7c6b5862504da4cac6b08543013235c42638ff097bf070416584c5072a3fc404c895d801e358421a860326551d0e0f58d73193203bc06e822926fe4c646b586030c3e35d42628ec1257e35a20f5cc9901de359c0e080dd01ae03440f58d750e8625741428d5d1aca08a448b93252ac60ccc19383130c0618a46b586cd089e2f7c6b881e31ab24b2488193290eee3ec46b487f50e960fd40408515001222342178d6f097a4b324aec74303d635d464c80ef1ace070406f80dd00ca257418990011aba00f4947826b258601fc301862f0c623584838873f1ad6541c91a84c31ada50246b8495d993203bc0e0895d1aba00f4a9a807e92bb07ac6ba8c9901de359cab18d6b089e2f7c0438d710e8a078c81d88f1a20635623a1cc9901de359c0e080dd1ac60af41e3828705e20c4c3a1905285e332646b383c7057a03bc48b8d5d05e20a9c6b08231054107ae64c80ef1ace070406e895d03d635640f18d710e2223c46b182872016391c18987bb122e41c462bd32f1ab923c664c80ef03d635640f18d71098e25746b381c101ba035c068806511e20a146ae8d650452245c5ef932506260ccc1938d6b0c561b3409783f51ad2)))) (q (q (ReplayFast.packedGroup 6 0x357c1218d5703ca359c16381c103be356404b80d11ade07646ad80f703ce35c403482611932113487542618486355c672818104c13ad622291c899cb03446b782431aae077c6ac8097038201ec6af806903b2356c07b81e51ace0b1c0f38d71088643aa23ac443090611e46b9918d1ad109860658092848703446b782431ab603dc25b807b1abe01a40e080cb22c632641308d6703c2356404b847519ca445c830905b0866110c75a4ce588ea03446b782431ab609846b381e91ae2174425b80f700f6357c15d8d6319ca110c3f5843299cb03446b782431ab612dc07b916329e2326223ac2611ace03446b782431ab612dc07b9163193201ec6af80cb01ae18243068d731aea53e42418d6d1d6a3e6a130c0d11ade090c6ad84b701ee458c64c807b1abe032c16395430c1235cc24194531ac9090e0688d6f096e01ec6af885b03ae076c64c8d591ace03cc7b740d18486358c0688c9908fe53c2121cce51ae6034464c86571ab601ec6af81c104fa0aec07a8243088611a423a8d6b1ad218241f2929f23420982121c07b1abe0aec6728d7304fa034464c81c101be032c7c58093011e15e46b4944d02ce00846ae82231486111c6b581811f0e355c301824304b933960688c990cae356c03d8d5f0d52358c15d80f501a2326424080cb19ca3ad60b3809299cb034464c848100f6357c8188d7103d63ad404b800b1ab2077c0f08d571ace339418c8f94a06340c40f38d56a063078c6ac81e91ace01ec6af8319216e3e563b98f9483d7130c0f58d6a9f2b359c03d8d5f01a232647ca8d5d196609d4a7e4eb581a23264240807b1abe01a40e091391f6240c475a8d56a063032c6fb501582fe024a75ac0d11932195c6ad807b1abe339496481e1190a359a672c1c120dd057e6728d6481a3057c6b381db03ca07846ad8d5725920344239cfb1029d03460688d7302be359c0f48d71237e07946ab81e12592076c6ad80ef08e63ad46b581eb1ab2025c03d8d5f00d2070480a913883d7131c25f8d7503d635b280ac07b1abe0aeca7e4eb582be359c0f08d59012e07a46b881e51aae46fc0688d7300f6357c0e084c3167253f2239c44308e635a401f8d170811057e0688d7302be53f20f5c3f91911057e0af8d5703b2356c07781df1ab2025c0f38d7101a235cc03d8d5f04f601ec6af82c700d2070434e8e471aea51e43db415f81a235cc0af80790d3a35d20afc07b1abe03446b9815f04f653f20afc07b1abe03446b981c11baa03c4a7e40d180f6357c13f80d101de356c0ec81d703b6355c6ac8d67063240540af8eb50eea3ec400390110e9607ac30193daa02b03440788d6300f21a846ba40d1a06201ec6af827f038203446b58609089e4a7c3a1c2c71ace46fc3a18d2fa02a021a068c07b1abe09fc6978d71206207048668d6d013603448df8d671dbe41d495e939f8a72355a95ec2c70632096c008903ea37f076c0f28d5b02da355a068d0cd1ada026c03d8d5f04fe34bc6b890310382035c06891bf1aea4af486990db00fe35a46ae8037000e0fc47c686f10a5a180c31386cd201a4e34a1782c11ac64bf46b052bd80f6357c03481c10e8a4c3415d8760a3bb09fc164946ea19b0fe406f8498a06301ec6af827f01be02dc6978d71098612fc8188d6a9a5f01ec6af81c103ce07a40ee8d571a5e359a130c0c300f6357c30484c304c235c40f381e91aae0c646b35037893e0d8c8ee4d2f9a5e356a818d2c11ad93e4622b903697bf03d407888f19ab6195c64c4743838207940f087431aad08d615f82f683d701fc04280f308aa113c6b78d691f1a35aa0afc1d903ae355c8188d5882b3076c0f281e11ab623c46ab407b82b201ec64c94cf046901ee0ac80dd00f601e46ba8d65066209c431793fc80f7057c0ac81d91ab603bc03281e71ae207946b3807b0382037403f874d20e21efc0f5826b258608a46b08d5d1a1e541c6b184c7097235d432cc6a11add07aea67815882bf056406e80d701a200f401f8d5d1ad208a4136826b0de60ce40af83f482b307ac06581591f2219620acc1591aea01ec0658d73219a35ac30292bd17bd433611a815901ba537c13687710de618ac6b18d651aea0afc32b8d5b062601ec0e0832b064e359c36683c71c8e1edc3e883970e2214f46b84bdf8cb235cc11a83130cae356c0ac8d751aae43343b88d6301ea2f7c8e3d4bf1acd43360ac8d7500f6032c00f8229205a023c0ca847f273e35ba32cc23502b235d46ab80cb01ba43346b586590c0609b400f8483011d433606e89b1a9be0eb6312826c83d705646ba8d57193201e40f583ac82b3355c03d80cb01ba4334136826b02b2471c301861f062635ac95e8c9902da356c6b281d703ba076c6ac92c91ae2359c4d88fc6a57b35cc0b38d570cae40b40498d5b00a2014c22193071ad2513467283e51ade12dc9f450cd8196007c86694b72059433664c92bd1ab64334a5852bd83d6355a866c2291aba00f41188d61013208cc03d81c11ab6075c0ed8d5906fe359c1b282c313ee1a7c3508d731ade115c0799037897243d24fbcd611aba358c15389f693631dbc3bb90650fea26c41108229046235746b08297054e4c546b149b184da471c301861f1ad635cc261844f08650eb66ad81db1ace07746b881d71ab201ec06e83ad04da09ac0ac8603062635d48188775106a) (q (ReplayFast.packedGroup 6 0x131426085711ad6485e7dc8d6ca047533c81146338c5618cc36651f19fa635d42628603012e1bc436686191ae6113c76a8734a26735bc975810d020e356c6b18c9902da113c9ba511d805e09b2866c0230052041c8995023805e09aa1a0d0cd056e00bc13590cd068235d416591c69c23408c0aa4341a19a0adc088802f223a133c26c84db09aa35bc6b58d711ada38441398313237e0d046ab8fc720473ecc9264341805e433415b8e1104e604ac1a0833b1ace47c481151bf889a53b464c4e11a23a13646b584d51ada0fac26d8d71099e35bc86680c3022200c400e80230052180c30f8d73089610bc3f6877d1c220d8ca178e831fa604bc6ac4e11a23a1a4c30184d51ada136c6b884d91ad6433415b8111005e01e414f8d610586359c1e18e110626463676c8d56a23b433415b8023005200bc03c80e3223a0a7c6b082c31ace09b4a4d8790a23b00a415b8023219a00c400e802f285e14441368fd38c523f4a866c2b7005e357c16090c18542358285bc02f0541246e1648d7500f2133c88e48ab856e12e42cf807912360cb483e8d59022214e46b5844d115635b42bb924d0fda1fc43be88331d0616a41b1870f078522ae83e8031065a0adc85b8d6307a222ac78293a306bd42de15f8f051ae9420e0ea8da1065a359a82fc81729b132163a2882d190940c60e490eaa017181c164827f04ba1e7440b87d92ac1315e25d84c5098235bc6b58d6d0146224a1cbc70f1ab6071418980e5018e358c16e807900ea05b40878d650656359ca2483c720160e5c6b987d30c3e41c498c8c56a03305b40e280052031408e1618d60828f0744838806702b6541c6b087452056051c005801310860b1c15e8d5f1ac6408c64c932b0c0618c44468d6aa04708c499592c30c3e1dc27cdc1d102da3e54a9a87f782b6020422684571ad635cc3fb8b9e9f2b0744033815b00060024002803d029a35743bb9047264a1fd4301888d1ad618c46ba8f8789760b2c83045ab8b563daa6f2c27b1bc937ce6b58df30c0a120c6b94df39ad60f9425b84431a5f10bc462d05b1022393a030cd691ad60f9425b806b0146110c0ad807909a637cc6ba8f871ab6018403681052a1e444c88c82d11abe35846b3860d038e4f44a8340618146134c6f98d751f0e356c6b58d6900f2326469786030c1a357c99282cf22263574030932b1afa09b46b0802f2a5a50244628d569a5f12dc0ad8d2e9f0f35ac25b8d6902b601e432b81091932444c2f08d5f0c1a3b040b38859043d37ce26984df00f20b4ca87869f090934be760816d2815345e26c807905a6543c00d89251be635ca672c2bb01ea0714111825d0f32404441985311ae212e49b685d1013632de6b68c859f72320e2b885a491e30b7c32b8d5b00da01e408283d12a220f0434780e290b7357c1118d6b022e1e7483a90110fea1314164860d00d2195c6ad9495086a35a4007805310b635c40af8d6f02b653ec848485b8cae356c0e4906101ca023a3a1c2d32105109e213867508c31aa431c43fb82fa413a130c86f1ac90966222905e84870e5421641e780f20adc15f950f1ac5056618c8cb727b5034613c827d1aba3e4c6b140bba02233fa03cc0791ae2090c03dc5311ad501e603c8c9902b2110c0688d6f02b6090c6b5807b1abe070406f80cb0972079c0b392f9011a35740108053088235a4301845101760bb486041e780f232640ac84430196079c6fb8d5683cf03446b784b900f2326432b8d5b02b2110c0ad82431ad601ec6af81e703c2359c163831907f6180c94d8d6d01363fc20f3c07919320564221807b1abe079c15d94f11ac5079e6ac80d11ade12e40ad911680f3056422180d11ade056c1218d6b00f6357c06f845308ae35a46b991f90a62180c30e85391ae235d46ab81eb00f20b24aa191171ace07846ac415981a235bc0ac84b91ae2090c6b584b528fe35b20acc0d11ade056c0e0815904b2356c1308c9903ce359c0f281e103d2355c9648d7108c241bc3bb88171c9d118605d80d11ade056c1218d6b00f6357c0e080cb02ce4c1c23692f928b635741768d6283cf03446b7815b02b202ec12c8d5b00f6357c03481c1058e0fec6ab81e721d635c21fdc07b1abe03446b7815b058e550a05dc0d11ade056c03d8d5f012e02ec6ac81df03c2355caa18d6684c309646ad80d11ade056c03d8d5f04c2025c001800b1ab2077c0f08d571ace05b468b921684c303446b7815b02b201ec6af81c104c235cc13f87432045098603d8d5f04c235d464182611aea03446b7815b02b201ec6af81c1204609eca6a426181a235bc0ad82431ad601ec6af8069038201e4164906120e245cc0408d69006e0fc4230841e84b303446b7815b02b201ec6af81c110b607640eb81db1932355c6ac92c91ace025c16383192046410413d827f00f209566b194ef1ae5056e07980f711e1056630182431ad6056464c846d0cae356c1218d6b01a235bc03d8d5f01be032c220929b00420fc41fd8d6d011a026c97b816702b6355c6428d6703c207a46ac85911ae215dc5f541598c06090c6b580d11ade01ec6af80690382037c0ac826108824a6c1f88d6d01364bdc3ae415980f6357c163825904aa359c8df8d2f02b1098630182431ad601ec6af81c101be0374235845f1ae635a413f91dd007e35d487a80971ab20784a43424380f6) (ReplayFast.packedGroup 6 0x4ac8d789f6825709ec9b88c98822f0fbc0ab81271ab2025c095812906821eac6b182cd059e35846af85e90f2a045c3018d371142326413f8d7302f63eb46b5417b9abe01a4262875f02b6109c6b741178bd21e540ab87ab1ac60b3c6af8069024e35641688d67059a35841b2822702520dfc1f7809706824af43af87bd1ad6183408b88a11aca326407780771ab605ec4ec47bd82ae1eac6b182cf1abe01a41f781271ab2025c1a085e9257a1d7c0ad8d6f05a2359c1668d6106ca04a41bf867501c200c42208fbf2486119c6b88d730e22181c5e245e9824e35640ab87ab1ac60b446b382cd1ac20d941678d5f044e0fbc0708341022200c4832877d053a067c33485e88f5704ac094802f0f56357c3de8d6b0c66058413747bd8f56357c5ef87bd193200bc094812b112a35940938d59025204ac1a0802f066247c41374895850e35cc6b2833104de188c99a47bd82ae033400e93708f57055c066801d0f5609eca5d827d193235ac44a8d728f572f7c29a8d71098e1eaa176cbdf0c1a0bb46ae861b22f635ba3d5c3ef00d2049c6ac80970682418482d9091202214e46b5860d08c34e6c08b43ef824e35640e7831482af292c0ab8d7508c200a4011807907de038c07290231abe049c6ac80970682183426287ab1ab6070c920939c8f57039432b92eb29ae372464c41578f560fbc0ab8d67025604a40188c470c06482c6b589f308c200a4011807907de038c07281571ace408c6af81271ab20d0408884bd062a01a404b81cf208644e4189903307860d8c74147ab8052008c03c83ef01c603940ab8d672046357c03481271ab2025c1a080310e1e1c846b881cf093235b425f8577227220cc2d4446180520fbc8118d5f025604a4018831b1ae611846b5846b1f5d1186014802300f20fbc07180e502ae359c8118d5f00d2049c6ac80970682044401884611aea1834a5d84c51ac6543c72d810d1932356c6b781c31aca44e474d91e5206640dc6b6446188c242dc6b044618062049c094812b07de00a4011807901c6408c6af831b1ae618543d580e502ae359c0348d59012e0d0414887bd0e4235c40e79139106611844f9c4991ad91ef603c8c970f030cb46b24461839e15dc623870f0b510fbe0ab8d672046357c03481271ab2025c1a08029019e12cc23087bd07de35ac3c08d7522b2136c26a8a5d1add1e06a5d8d6323b635921f7c7bd2046357c23083ef1ac2089c25980cf02ae359c03481271ab2025c1a0811109ae134426c8d711ada35d40e785770cd21d9c3c0880306c638eca5e8c9904f635948f28d628f7b11841f78d61024e356409587bd1ad6135c26884d91ae216446b68d750aee19a452f47bd93e635bc8118d5f08c20fbc6b084b300d2049c6ac809706821ef46ba84db09aa29766b88d6d039e46fc89447bd844e12cc0938d590682007408b860d0f3a352c3fa81cf0f7a35c41f584d31ad927ce23083ef1ac212cc06781571ace408c6af81271ab20d0401484cb22b213346b58d751ae218340e78d4a88c3033c0ab8d672046357c093812b00f2056c1f68d6f1aea132c26684c91ad616444f98461193203c40778d631ab60f541fd44619ab2056c6b784c91ada13346b88577099635d432b8d5b01ea358c2308d5f02b635bc2658d6b0c1a29724f9d4bb1ac621ac64c91e71ac921ae13f951687df055c6b383ef1aca0cb46d043ef87de134c0178211053d1ef625980cf085e22342218c99030202321f7c1271ab2025c1a084b32046357c0349139206604440178d6d053e0d8c74183158a6a35c20abc1271ab20444017815707de40cc18a84db09aa1ef46b8431587de40cc0ab83ed024e35648118d5f025604a4014802f062a180c90586151ad635cc18d90c1039a0d04088803106ca352c38dc19f097a17a62b88575893e35b218dc07904fa09fc6b1950f19310c561f79033024e35640e68111006200bc43583151ada0a847d28d610ae2552218ac15710d6049c6ac81cd2046357c094812b07de1f548198111005e323c15086951ac21c3c38d83651dae1b340cf831b062a17a42ba486b824e356401883ef206604440178d7109321ef66b68e8306ca43023d5c7ab1ae212fc7828d6c8f5715146b587ab097a35b23d5d3590a8e1b321f7c15707da049c6ac81cd2046357c0348097025604a41a0803122720fbc6b887ab096e15146b547ab806204a40958157024e35640e680970682408c6af806907da44e4014802300f212cc07183ef1ae21ef46b792eb2262041c6ad8d6322a632621f7c4b9098635ac905951f27010fb6011802900f203940ad80e3099e35ba0abc1271ab2408c6af8023005201e46ba815701ca056c0718d6f099613342648d6b1ae235b42bb931310d638aa0abcd75024e35640e690231abe01a404b8341191e32443d592bd212244e483090111066416c0ab92f91ad61834a4a8e6f086a35a4221801507de0fb4806826306360c5484a8d650e6e326443f844f00fa1be46b9870113e54be60938d590a8a35c471585710aee485a3d5c6f10c0635d40938d59039a0e048118d5f00d2025c0948341022200c400e802f054235841bf822706ca1eac14b829d0cd235b495e91391a9640cc0cf82490ae235747d2823f1ae21cac3888bc0a57b04a409384c7098a35c47df8d6a8f57025c1a081110f564194819875f033e))) (q (ReplayFast.packedGroup 6 0x40ec881816d06260bc20bdc11702ae0664320813105ba0fb46ab81cb012e019c1a091391f620a5c8734131a036483c31a86c70261055e08b8d570cf6045c6ab817b02ae357c6b283191ace1ef464c862d0696180c1898067068200c400e8023005201e444a842b1ac6224c1e88d6f07820ee40ad870f0dd650bc4cf827f1ae6185c30e86cd1aea04bc6ac80970ec9267e01880290046007408b8d5702f60c646b383410696180c31687bd1932225418980791aca10ac6b183d1077250bc4498d6f02b6352c6b092b120ad10ae1a08bdf0c5a0d2c30187bd193209ec6a58d61022e355c0bd83191ace0c4ca50842b012e0f14a4b442b97be528417b800d08561eea44ac2d105ae358c6b08bdf04f6352a0abc7bd193218b41a5817b0626045c6ab8067005e189484e92c304d635cc6b18d6105b62f7c1438d6703a2055c98d83830f7e4bca3dec34b08760074a75462d8f7a18b46b347bd869605ec08b8d5706321ef2316c62d193212cc011802900f221ac07182df2a7921ae08385311ade12e46b8462d869605ec18981171aae00c400e8023005200bc03c886b112a05b4a528d651ab635d4707862d0c4e357c18c8d6705be0f4c85283b890d712cc1a5817b062600a40178079133e03344358d73050e09fc6b191131abd21ae312861d1abe35d413d84bb1ac621ac6b7499f80f209ac6af827f04f635cc6b1861d18ae35d244ac0b701820d2c30181171aae0d04088906f1f6245a43decd5f0f5318c4a9e448d822e355c011802900f21ea21a5c03106961104246951e8f5347340868d6722260c646af448daa8a056c018834b0882045c6ab81d3097212342368c98891b00c41a584410886045c6ab834102221234837901d1f62000c4cf448d82f60c4c08b8d5702da35946ad848d1abe0c649738d668a230dcc6b0448d805e09ba1a5c17b0626045c6ab83410222007401780e1019e12cc26b84d1099613641398d711ada35bc6ba8d5f03a6026c0ad83191ace359480e81670696023468a8c9907df05b46ad434b888611b464c91dd0f5105ee08b8d57068204440bd84b309ae13442658d711ada35bc0e9809b02b640fa0bdc01d06960fbc6b7817b237632620bdc17b1ac60fbc6b780310696144422081171aae04442988d7103a605547d8848d02da356c97588cc891b2f7c30181171aae0d049b38d5f0c6618c40968d751ab2131c88b417b87de35bc011802900f205ec08687432a790fbeaa2815b00620d2c22086030a22045c6ab83410222074c25c903f012e44146ac8d5f025a18ca1a5c34b1f621d2c2368c990f7a357c2468d6308be11ac1f78d688fa7499c6b9448d805e01e40bd82cf09191ef62368c9906963ec43a587752022110c1a087730f7a358c05b817a8f7b110c1a0868704fe1ea62358d728d0f1a1c041477384f63794343c00704b50d2e08b8d57069619ee0e995448697045c6ab811102a905ee08b8d5700ce0d04088803102f60b3c16882cd1abe359c6b081d101320d2c830815b1ade1194220860326c6069e3b98cfe82f7045c6ab8341022200c4011802900f2038c449950f01ca04246b78c991ab605b40e2814d20823ec404b80030e963564040812d025e110c22b8faf1ae5055e04c81171aae0d040888029005e01e40e881571ac605ec6af82cf034e444ca8781091932356c0b6829b2082123662b8d750c6209b214dc2cf052f00bca1141a782ae358c0bd8d5f059e045c6ab81d10132019c1a0802f0966135c26884d9227242446b88d6d1aea1f5441a866921e21c4418986870c0609ca0bdc1171aae074404c806706820c640bd84b309ae136489c8d711aea1f54878417b822e355c18c822702ae358c0e8809900ce0d040888023005201e41a587a90fa6418414e83990e1e19ec6ba82d31a2e038c34a8c99021218746ad8d7302da0c6c80b4157822e355c0e8809900ce0d0408881571ab205ec6b682971abe0c641a587d320c20e6491484b5097e1c3c6ad8d6f1ae2069c7c4429782ae3564097812d022e355c0e88067005e18cc14b80e10966135c26c8273263635c46ba83130fae43c214bc1571ab204b4097863302f635b404c8031005e11043de844309820a5c6ba83131c1d05ee0ab8d59025e04b404c8031005e13440bd8d5f0c6611043de84430bd20a5e08b8d5703a20d0408893630ede1dd47d890650fae1d2c1c983992452356c32b8c99052e0a7414d800705d6020a14bc70f0cf64a346ba417b822e355c0e883410222089c18c834b0f521f4c85a839305d6447c3cc8fb126c5055e08b8d5703a204440bd819f0ae2485c08881171aae07440bd819f068202642b881571abe0c64113903f21ce1234849415781320d0408b8d5703a2019c0cc829722723ec498d8835005e055c6ba87bd0c063ee46b686690d011ef608b8d5703a21eae1a08111005e40fc2f4c31304dd055e16e863102ad0a5e08b802f052e383c213c30b20ad0a5e6ba84c1242d05ee08b8d5703a2026403383410efe40cc82391390256357c14b817a87df489c6b9429785ba54f20bdc4b3022e355c0888023005200bc03c80e302ae18c46ba84bb1ade4bac8668d5b029e32620abc2730626439a095c7830fae1eb43bf9075044e0c6414b825b05d6457208bc157022e35d416982df0252049c16c837f1ab2359c6b08365003a03346b182dd1abe) (q (ReplayFast.packedGroup 6 0x15d464c844d223a180c21987f11f6209ac1899363238d15d60958d59025e055c6b58117006200740118029005e09ac1368ad10c3235cc3b8863d1ac511d636686191ae50bb60d38d710536045c6ab8023005201e46b7922f099a356c07181c5020e32640b681a71ae204ac6ac81571ad6045c6ab8341022240743f7809b089235b46b48587092d0a6e011802900f203940ad80e3099a35ba0d3c02f034e357c14d82db28460bb2215cd8d21150bb60d38d5f05360b6c08b8d5703a604ac6ac834102220bb481f8099084f37b46b042ed805e109a14dc1a71abe00bc14d82ed17be358c1678427884e0fb6301826c85db359c17681571ad6044408b8d5705363f1c3bb87f5208e069c6af81d3025635640968067068200bc81f9507001e358421a82d50c064a1c13942ed82ae35ac08881171aae0a6c7e387770fea411c0d38d5f03a6019c1a082ed207e541c4ae42ed825635640978bdf1ac60b3c9a98603084d0a6e0d38d5f0626045c0ab859f02563564097802f197209ba0d3c1171aae069c18c83ed1acd069e14d8d6302ae35ac1768d750c1a069c08b8d5703a60d040888427220a40fa1f6c3ed1ab60a6c6b181571ad60bb46ba860d034e167c0958d59022e355c1a08111003a008c0148079062635941e892b1078235849d18099085603940ad80ef01c635bc64c84f3011d10ae0e98b9b20390fb614d8d6302ae35ac1768d750c1a069c08b8d5700f210ac1f6842706260c648f48d66834f045c6ab8111059a0b446b08d670632069c7e3442b825606946ac43ed82ae35ac1768d750c1a0a6c6b181171aae0d04aa18d671aca0f447eb42ed8536358c08b8d5703a604ac6ac8341022201e416983ed035640fc17683130632356c6b383d5034a0ee20d5c12b1ab200c40178099013635840d58d6c85db0a6c6b182d307da045c6ab81d30682044480e903f02da4c1c1898319193223c46b3429b822e355c0e981571ad6019c1a08111003a2f7c14d8c990cae356c2158d7505da40743b381670fea118623a809085db00bc04c8d6105da4f1a215cbdf022e355c0e981571ad60d041a5c60d297604c2176c12b1ab2045c6ab811106c60dcc6b383191f8e451c914429b97be045c6ab81d302ae35ac0958d59068200c4017827b026218343048d751ae60a6c04c809b1ac235b416c81ab89aa0a7c0d5849e8537045c6ab834103a63594088901d207e059c0b683130632356c6b383d321bd04c6920929d086904ae0ab8d6b022e355c0338341012e072c0988d5f08c2358c1a58bdf0c0604ac6b884c327ae1d9c0b387f5086610d4221801507ca40346b4827b212a3262095c46106960bb46ba8131022e066480d81571ad604ac25e84b71ada35bc87990f682570bb46ba842b1ace1c8401484611ac604ac0118079022e0664018801d05360c4c1e1942f20ad0a6e04b81171aae072c2308d6317be0a6a215c4610856358a230c2ed1aea045c6ab809702ae35ac1a08023005201e416983ed08c2038ca878109021a32646ad8d6f02da12dc9eb446185da35d408b8d570396025c0ab8d6b00ce0d0425984d5099e1d9c6b68d6f0fea15d21a5c2ed1aea045c6ab81cb012e055c6b580670682358c5ef84610ece1fd41a584d5099e35b46b7857587d646fc216434b822e355c03c82ed1aea358c095834b0262357c18c8d67224635c4014802301c62f7c0e58341012e019c2308767106e00c4552870f0b5215c42bb857488c3045c6ab81311abe0d2c18c8d671ac604ac1768d7502ae35ac011802900f212cc26180e3236235c21a5cd63025604c46af81571ad6045c6ab8023005201e42158d67069612cc25b94ab01c64bac64c888f1ab50d2e6b18bdf069510ae0958bdf0262357c08b8d571ede055c6b581171aae008c0148079096612dc0718d6f020e4bac64c8d9f1ab504ae5ef82ed1aea04c46af81171aae072c0ab8d6b0682044401880e105be0b646b38d6106320d94095871b06950bb60988d5f022e355c0e5809702ae35ac1a0860d098a11842f48d6317be0bb42158c99063222546b345e988c2055c6b581311abe183408b8d57059a54fc6b0446182ae35ac0988d5f0c1a045c6ab8111004600a403c85e908c203940ad8bdf084e038c6b78d63063213342648d671aca35c46b683d123322272230c1571ad613140988d5f0c1a045c6ab81cb012e019c1a090910ece40443fa862d1ac652ec230462d822e355c0988d5f0856359418c8d6702ae35ac26281cb0682025c0339091106a17a43068079116510ae0ab842b1ad517a60ab8d6b098a04c46af860d022e355c0e5809706820444189903f084f055c6b581171aae0444011802900f203940ad80e31ade13342648d711db235b2098c02f0262109c5ef87791ac5109e0cc8131084e00bc2f4834a884f055c6b58117005e13146ba82dd084e09ca098c02f02620b6c14bd4bf04d504c60988d73052e056c5ef9328852f180c6b381311ae6187c14b81571ad635d4215c4c50697045c6ab809703960a6e0888341207d0a5e0ab8d6b1aea131408b8d570396025c0338341022200c401783130536358c5ef826b25861d7c3b380e11ac21df43fa8365033e15c424f8d6d02f70fac21a41318332055c6b581171aae008c01480790c8204c416e83ed02f612cc25b80e31ade4bac899810d020e356c3a28d631932) (ReplayFast.packedGroup 6 0x35d20f5c2c3052202642f4953701de01c403280bb05c618b414382811aca35cc6ae83312a7208a46ab84b30cf61d0c04081eb1ad2017c38d4743896601c405d8037007e35a438dcc6324ce35b425e8d6a8cf70f1c33d41eb888611240f592cc8cf71d2c3c6906c8c5b17a4a9b83131ac62f7c05d94bf1ace0f1c3168d6506620ccc1938d572a064064993462d9ace358404f8d591faa0d9447045e982da53fa2bacd7d0212356c0868d6f0a873594249c31306620cac1938d571f36359a246c31302c911d604d8d6c88c3060c0b2852f0a762e921cbc3f117710e266b383c521910bc60778d5b02b635bc03c839707f5054e1c48d57124a2f7c6b1815b1ade01e403a8159112635ac22780b7016602d40a98d71226213340388d5f06361824a8e951b085d054e1c48d57124a2f7c6b1815b1ade01e403a8159112635ac22780b70166054c178843300e218246af4153889e1fc43fa8fb10e9e054c2048313000a53221cbcbdf1ac603bc42c8d5a871303bc6ad8bdf1ac6056c6b7807902ce2164827415999322f7c6b182d3059e0b346ba8d5f1ac2181c13f8d370f3a1fd40ac8d6b089e39ba0accc9917be358c1678d5f04fe0b4c6ba8607059a358469b879910661f541688d6701de356c0ac9505053702ec03c81650a8a0c4c6b8871121e238ac85d83630ae20a6a0acc0ef1ab62f7c6b1815b1ade01e46ab8d6507ae05640b3904e82b32f7c6b182cf1abe0b446b3827f05a635d430380b302b10bc603c80e502b635bc4928bdf1ac61d0c6ba889301c635ac26481ab07d635b214bc2cf052d05ee16d817b1ac20bc44d88d6a8683537c136417b89824cac81586030c4a05ec6b542f185b60fac81587a5098219a417892b71aba50c498c42f189821f8c1f58e2d0ae240ac6b194310cd20b6c81d87a5017601e498c8d7d04da357419d82211aae0a74a96836305fa3dac1ea8d592a1a356a176d02b24990a6e7b58d588357113c95a41a780f201c492d8d610e9a1efc3a287fb00ca2494071911305ba0b6c6b18d751ace2f7c14384c1247e08d41c492d0833f07249864157821a1d0a095cd5b1932055c095876082af04b403c815705a644c2096c0bb0056006c01680a3124a35b46b984bd1ad618742339382825704ac0b680b7018202ec03c807100e6357c6b5888f1b3e09ec25e80bd0626359c6b680871bf61c843a583c5025a0f0c3c692c91ab20d8ca9d85cd034d055e6ad8c991ac604ac259807901c6055c6af81ab1ace0a6c1cb92470626356c1e38c990256030425980790b960bb437a85710a1a4b246ac90cb0e7e1dbc3ba877d0fae067c8ae8363053e358214dcc99025605b417841ab9ab632640ab8d5f02561c840d5829b05db24746b684bd1ad618c42a1826c853701e4390812b259235640d38363297e0f0a0d5c079248d055e0958079111e367c1898d670e4237ec1e1836302ae4b246ac9247034f030468685710eda053a0abc721096601e40718371025a35b425e8d6b0a7a482c8d8412d9f562472095c2dd05be357c6cf8d66817700c40ab8d6b0256356405d84b3098612f46b88d6d022f161c24f40bb8256356408b8d5706820444011802900f2069c6b880bb05da35d40d584db01c604b46b792eb227e041c6ad8d63193205b445a412d825a0a6c6ad412d82ae35ac0968d5f29ae00a401182ed1aea069c6b88ec31ac6118432b8c991a36182434b8d7288c30bb46ba812d1abe069c6b8802300520a6c6ad86571d86326413d8d62853702ec1768d750356069c6b8829b025a357c0ab8d6b022e355c0338341022200740e29163203a418464c816720b61182176c1a71ae202ec14d812b1ab2055c6b581171aae0d04088801d004600a403c82ed1ac644fc6b784751ab607148b18c992a1e0414269902d1ada059c04d901c88eb02ec0d38d7100460bb46b181171aae04b46af829b0682055c6b5860d2a86359c014930107aa31f2176c1571ad604b46af860d034e35c405d829b022e355c1a08023005252ec09881c51ab6195c9178c99296a35ba05dc12d1abe055c6b581171aae0d0417680bb08ea35d430695431ace0b4416b8d631ac252ec7db8d371ade1e743fa9313292a35b424b8d68817703840968d5f034e35c40ab8d6b022e355c08880b302b62f7c6b78d63091a0b4c16681551aea35843ba860d017511d60968d5f022e355c1a0811105be0b646b38d6103a20c6489342ed825a357c0d38d710256356408b8d57068204442c38d6d01360bb423a8d7505be359c0e8910a88eb0bb40958d59034e35c42c38d6d0ae204b46af81571ad6045c6ab83410c1a550c2498d670cd20b5c6b042ed81c2069c6b881171aae0444059815b17be35bc6b1848d05a60b340aa8d751ac21dbc3fe85e8825b18b46ad8657193215d430181171aae019c17682cf1ac62f7c1a082d51ac2026416d8d6703a2418482d812b1ab204bc09681571ad610cc378844f08e918b6176857505aa358404c8341059e358c5ef81171aae019c16d8d6703a241848238111003a40740a781671932439404845e9825635640ab8d6b0ae2161c7168d6c8aeb0bb41678d6317be045c6ab82db1ace074416a8d6101321eaa176c1a71ae204ac6ac812f025a045c6ab8341022200bc14d82ed1aea3f4c0d58273062640fc0e895251acd0bb617681571ad6045c6ab8111005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cac5b693192a6e358400f8d5d03ce038c816808f02ce110c32b8d5b00c235d42678d6f09b635c42e8815b096602640688d6b00d613c4875881305721e346b18201078a31f20f3c09901a235ac03581951ae6039408281071ac635bc15c82a7050612dc7be40d180c235d40f380d11abe537c5b640d1832a35cc0308d751a2e358c06881071ade0e4c6ae82830cae356c1a088150f7e391c6b3881120ea079c0668bdf09b201e415d822322920bdc12d8d61078a0c4ca908fcd0b5a0ee4220836f24590e4e0f381951ae601846ba8d171ac603440838d6f019a2f7c32b8d5b00a24c646af8069057609f41a088150f7e10ac6ab81c508da4a6c0488d6d02ce12d462d434183ce06546b980611aea345c6b180d1020e35bc5ef84d9053611b422041e7832a35cc0308d751a2e358c06881071ade2f7c492806d0176180c3188d5f057609f40f387bb0f8241d440b825d0442088c6ae8051056b00d414dc3f107f235a46b684512509079e0f38d6100c235d468b8d63032a35cc3188d5f04fa180c06881071ade195c6ad842b1aae0a6c6728d5c8537014486241e780c235d468b8d63032a35cc3188d5f04fa0aec30180d117be195c6ad8d3720ea1eec2158d57038a21ac6a540d180c235d468b8d6309b206546b989250cae356c036807901c60adc16e82d905be357c6b08d6704fa089c068860304ba05fe83a87bb1c8d034632b8d5b00c235d416f8d67038e0b646b080991a2e358c0ca8d7305ba357c13e8069056e2f7c0688d6f1c8e1eec3db90751086447c25c8319293901860ca8d7300c218146b586071abe180c0bf80cd068105fe0ca8d7300c2180c3028d6b0c0e357c236815f811e4acca3d40d1820e262a030c06102be35ba030c0d11ad606546b9863d1ac653c40688d6b032a35cc31e8d630896056c32b8d5b08f235a43b68df320b635c44088061250a35b2068c1951ae6034406784cb09a235bc6b6817f1ac6079c21c8f9324ae35a497b944d08a22fba0f3c0d1099635bc0bf8d6303ce195c6ad84d71ae2174426885e7158231ac6168c73047e17b46fa82b483cf195c6ad84d71ae2132c6b785d103ce179c53141e789a235b42658d6f019e06546b984391f26495ca2692f714a105fe06884cb053503460ca8d7302fe03446b1827d0506357c6888d5c81a305fc0ca8d73124a079c32b8d5b00da01e408291192a1e444c6b082d11abe026411388a11ace01a40688d57038e11a418c8d6f04c6056c83a8f8682ff06546b9892500f205fc6af83931ac60414889439382be0a6e0ca93c882ff06546b9892503ce195c6ad817f1ae207241c98d67093e358c5ef829b1c8d127e0bf8d710726359c38884c7032a35cc49281e700da01e408291191ac234dc3ce87d90d090e4e26381951ae6249432b8d5b00f252bc6b182d12a1d05fe0ca8d73124a079c32b8d5b02fe03040e381c31ace3fd46ac417f832a35cc49281e70cae356c0bf8d6317be0a6c7238d67294a528a14dc069032a35cc492806d01761eec3db9075247e09749c48d6d044235741fc8051006905fe0ca8d73124a079c0368079020a4464a878d6105a234dc6b387990faa20cc1c983191aca355c0bf829a872734dc3cc87d50f2a1ff408280bb00f20e4c2a290bb093e0e622a2cd370f2a41941138385294e0a721c9c0bb00f21e5c1c9849f9ab20d8c7b585710b0e35b426094bd20a910ae32b8d5b0176391c6b38d6502fe41f20ffc2bb096e112c30494d91022416c83a91c2832b06546ba81ff1ad611bc644802129d506560ca8d6b03ff057c3438d6e832b057c6b784bb0cea53cc6b190d702b6195c6ad81ff1aae07142378d65093e357c0ca80990136025c6b08d6d1ab24a6c30191052a86359c298831308550656aa2815f1ade056c25d81ff1aae019ca798d6321ae195c6ad81c50ece20dc6b2846f0ba237c465b815f1ade4bdc0ca9094893f1894a898d5129be0ff46fe826e83ff07fc6b78481020e37da0ffc6571ab602ec03c81ff0392071c0e18d711ace35642a285471ad653e46b684d30b0e127c7b5837126d507fe18a8539097207fc6b192191ad21dc40ad8d6b088a0f943f5842c86531354169950e83ff02ec03c81ff1ad63594237817f202a059404880cf0a820ca40108fae83ff07fc6b4805308f635940bf80908ee3195c6ad85d1062907fe25b86571ab6056c22283e50a6a35c42e88d650cae356c05d817f20fa359c21683c70fe21e340ff4687a96e1a1a3b6c4b7088a462a343c4830cae356ca7c8d6d0126024406780210931186e32b8d5b096e136c6b894ed0ba25362246cd6b1abe12346ae876d1aea52d431e8c991ae6120c42d448d857601ac0ad84b30c3635d426a84db1ada35c404d83eb237e40a405d80790392074c6ad8d570cae326492687f30fea40443a780870d0e059c246476d85760b8c26a8d6d09b635c48df809b02b612cca748c99007a539487a87618392356a3a1c2e31aea13546b684db1ae246fc1f5809b00d6056c2598229046235746b082b9205219ec8a7471b9ac62f7c26c84d11aea35b41368229046235746b0828325c519ee0e981d529ed18b629693531ac9124e0ad82db05aa0b746b38d611aea074404c8f8683d701e42ba9112825b35940f58d63058602642f480ef06260cc42498d571ade3fc408682cf00f212cc62b9113025a) (ReplayFast.packedGroup 6 0x54a20d5c2bf20f2413a0bdc4bd0136079c6b7807101a22f7c0308c99035635cca568d75057e05ec39a90f50c0600f498c8d5c82f7018464c80bb00f219ec0ea81d31ace355c0bd81650e8a059c04341ab81a2018464c8079124a038c2678d750c0a0afc86a81ab1ac9079e03880d105c6018464c807903ce35cc492828708ae038c130871b1ad618f46ba874309b613541398d711ada0c4c33d94ff1c22493400287f50e9e05fa130cd7301a2137c17182611ad618c435542618c0612cc0308c9908ae03445ef80790c7a35d426d84d51ae235b488087f320b61fd43df88110e9e536472793750b9a356c0b3821f078a500444d41e781a2018464c8079136235ac25b81e70c06187c31186191aea0afc0f5825f050235746b294d1206a245c19886851ace0c9c6ab87110d9a07446b88e9b1ada134c2c185c484bf018464c817f006e00f483f8d5c83d7018464c8745205653320f3c9b11ad603441718061193201e498c8d5d007a0a040bf874d0f7e539c1368743228106ae84181d31aad03460688d62832b150c6ad417f889a53720add5291ab505668f594dc82a71304229947481a303443528d7281a3018464c892501a2180c0bf81531abe07ac99282611aba00f40ac8d6b0c0a113c6ba808309aa1d141768d6c82b30b3c316415381a2249403c86070c1235d46b582d30b8503460308c9901a201c46af827f11d2018464c80d100e601c46af827f00de190469881530de60d240ac806f1aae03640308c99032a22e20acc6f300e601c43208d3100de0d2431c8d6b00c232647bc865882a73594068815300e601c4320863901b201e4a9583d11dda0f020a9c061193201c46af827f00e635ac03781531aae190405d80791ace489416381d103fe375425b81672a5235946b78d5b07ae413a068c92500c2326405d807901a2056413f828502fe357c6ae8d6522260b3c800822906660cc481a84b3064e054c1fa8d6908aa056c6b58ec10bd251920adcd691ace35d426b84d1099610e46b8872b1bea2fda0acc0d11aea2494320806100f2097c0ad8d5f0c72079c88c80e31ac2056416880991a6e359c83a8531294a3b7c6b8415b84be03446ba89250c82018464c80bb00f2444c259843f1ad6483c227815b1ade132426695591ada35c41f581ab0fea1d3c1a090011aba00f4178808502a6059c0b2434180c232641f581ab0fe21f5404d844f059e0c4c33d873501de054c6ad833b07123f5a0adc0611932113c49280bb02b60bc46ae900104521bcc1fa8d690eda00fc3fa874f29b9097e49280611932097c6af81eb059e4c946ae826105e218b46b5426180c2326405d80ef02a609846ad43298e7e09b2178c0611932113c01e84b32461097e0688d75124a018464c80790592079c88c80e31ac2056469b902f0e8a097c6b584c503fd097e0308c992a9e018464c8083007e35a41f8845f0881079e164892500c2326403c80e10966079c0ff8d6b1126135c2688d6f1ae235b422b92512016073c0ea82271ab2359c6b0837325fa088c6ae41ff889e1cba0f3c06119320bc40a940d1924a018464c807902ae0b4c6b780e302b612cc26c84d509b635ac6b68d712202026c3f9905b202203440bf9235007a35749928d5f1dbe34dc6b38d6125fa0dcc1b78fc282ff018464c827f050a357c9928d5c81a301e449281571ade018464c84d51ada13646b591010fea1d3c3f9901120b6026c26d8d710966115c0ad82d30d2603446af862f02fe554c0408d571aca065698a83ee82ff018464c80bb000a00fc01e8d691aba400411483f506260ce48c640d180c2326405d807904fe3b7c12f80871ace0c4ca9483c107aa356a030c07900da06546b9892500c235d40f381ff01a2358c169868b01c503460ff81e70c0603446b580611aea06546b9892500da01e40bf8d6f099e3e2c0718d6905ba0b6422383e51abe358413e91a11a6d05fe0ff81e70c0603446b580611aea06546b9892500da01e425b844b02fe0b7407184d50c3635b440883eb27a107fe0f3860301a235ac0308d75032a35cc492806d0176033408281071ac635bc25b844b03fe357c3178329050635746b28051122e08a419380351fa60fd41f183ff1ad210bc6b6905b29e90ca60f381951ae604146b181071ade03446b5844b096e180c1948d570ee20d02194c1951ae604146b181071ade03446b5844b096e079c3018329068350eca6c432983ce01846ba81ff1abe18a40838d6f020a358c072860301a235ac0ca8d730cae356c2e685d11ae20ca415c82bd1ac2359c9618d0d066a2652194c1c5089612dc03583292056210c007842e8653071422584b70f6e0bdc0fc8395086507fe0688d6b032a35cc0838d6f089612dc0828d6301ca033c06681e70c06249432b8d5b06360aec1a081fe83cf03446b581951ae6249432b8d5b03ce357c3048329019a033c0728105020e0c6c6b18d6f03fe0aec25b844b06831dc4757929e865303446b581951ae6079c6af860900c235d449286571ab601b403c817f1ac6055c16983291ade038c6b684b70896136c1f58d2f1ae105fe6af80d100c235d40ca8d73124a01b403c827d02fe038c267848d1add05fe0ca8d7304fa03446b5860900c235d432b8d5b05b20b7c6b08d6702fe34da100c0532059079e0308d75032a35cc49286571ab601b403c82dd251e)) (q (ReplayFast.packedGroup 6 0x6aca56892501c60b646b08099046a41846a590710c06489c7c68d68846b06ac0968d6b00e6132c03c94ad124a038c16f8260835708d40d5425f838a356a11ac25f1ada026c6ba812d1ad6132c0d380d101a6357c15d8061193209ec5ef806500f2181c8be8d6704c23a5491f9043070e1edc11a42619ace07440ea949c84bf04b46b5825f08ca4a6a12fc60301a604b46b580d11aea097c6b381a71abe0aec5ef9543273d097e0968d6b0996069c0398061193203440698d5f04f62f7c03c92cf22fa35846b984672536180caa082598a7207ae2988d5703a635c20d3c12d1ad601cc03c94a51aea069c6b884b9097e35bc6b6846520961a3494d41a7825a01ea0bdca4b025b04b406081a6825b02ec03c81a703d60c4c0968d5702ca14d40be87611ae104b60d381eb025a359c0308c9901a2034c6af827b057605ec6b781e717be1cbc03c81d3038a35c46ad8d652a16064c88341ff862602ec03c81670296549a0f5c17b1ade018464c80d117be034c6af82bb04f6079c0ff94ad1aea1cbc2248d6920b20bb20f3c60d03d5069e0d3806f04b212f42618d6d03ce35c212cc17b1ade03440698d5f0576018464c827b17be04c41a581eb8c1252b46ba41e782f635bc2668061193201e482581e70886542c27e41e782f635bc06880d31abe0aec0308c9904f62f7c6e48d75295a0b643048d611a6e1e7481787f50e8a10c40048de4834f05ec6b780d101a6357c15d8061193209ec5ef8d571aca069c30181e71aea52b4492844f03fe130c6b8812b0bc607ac6b391cb07a634b20f5c27b06324f6c3cc902f1f621d149b180051bc9079e06880d31abe0aec5ef81e6834f03440698d5f05762f7c0d38d7503cf13141a541a79aae05ec6b780d101a6357c15d8061193209ec03c94ad099e182422784251a3643548688d6d1ae204ac2f181a71ac234dc8178745244e35a423884fc834f4f94013946882f7034c6af80611932034413d82bb096e2f7c226872f0c1235cca5a86971ae9054e03291a4825b07446ab83131da9034e0688bdf00c23264032817b056e0b7416a82db1aea35846b38099025a35bc25d81531ad611340d38d5d0452534406986030d0a1a0438886691ae235b495f8ef704b235a2069c0d102f60b746ba812d1ade054c6b5863d1ae6034c6b287010cc9054e069812d1ade05ec16a8d6105ba35d407080d117be018464c81e724ce18946b4929b02a635b20f3c17b05ba0344096939681a705ec16e8d7501a204b46b784bb05aa358404c82db1ace0adc069807117be018464c8443034e357411481e703d635ac2358d732a8a018464c8065017607547c88843006e203415a41eb888612ec5ef8061193207ac3018d4d04ca08a401b824a83d707ac12f41e780c2326406882871ae611ac6b582731ad2018464c80d11aca0a1c6b98bdf02f60b746ba82d51ac2110c0d38d5d025a35bc25d806507ca079c6a683311aae0c7424941e780c2326403280bb00f2180c30c888d08c2416c2498d56825b05ec0688061193204b40f3828708fa35ca0f3c2b705ba35d416a8d6105b6359c0f3844301c22f7c0308c9900f2098417887450f6e021c72382f702ce356c1e2904e85e302645ef80611932019403c87a50fc61fec42195090d0607540e68d5b0e1e0e3c6b88d590bc6172c14e891d0ae2005471d8d6c84c30adc16e8d7505aa358416d8d6703ce018464c84c50982131c6b58d6d1ae2119c22e8d731ad2489c3a291d326d235620f3c06119322f7c221809900ca02ec3348d6d262e35a401f80830e8a1d343df8e471aca356c4378d5703a2210c262949e834f00f414080830e9a1efc179412d82f60b546b082dd1aea03445ef8061193204b46b98287034e35743d382f30cd21eec6b69071262e489c6b441a782f604b46b980e1034e3fec24c41a7845203440308c99050e05ec16a8d6105ba35d415b80e101a601c405d8d6d0cd2069c9138d6900be00d41f88d6b089e291a096c17b05aa358416e8d7501a204b46b5862524064a6c1fe8d6d0cd2079c6a68dfd1aa235920f3cd6100c232646ae828104c104b609681e705db4c5c6b641e782f60b546b082dd1aea04b426282db1ace03445ef8061193201940f387af1ab909ce0308c99050235740f3c229257d04b60308c991ad211240f3817b05aa3584068812d1a9a27e46ae412d80c232640bd82d51ac20b6c6b380e1025a23346ad4265aa0243d20f3c17b05ba35d426282d51ac2026416d8d67056e03445ef80611932180c30c826504e635b498b8d69007e0f9422481e7246509ce6ba8d610132018464c866907d6079c52384491ad24afc6ae8261854e27fa0f3c603098a2f7c0308c9900ca02ec03c82811aba359495f8d69089210bc82d846120c207446ab417b80e203445ef80611932019403c81e71ade412c6b6809b04c235ac0bd84bd07d60a1c14094ad1aba35946ba9319206a245c19882bf0c06359c6ab81d10e7509860f38d6f00e201e426580e3005a24946b9862508ce480a0bdc1e71ade01c403c817b1ae21334071892503571a8c6b9417b83ce35bc0688061193202ec03c817b089e52b46ba81ab0cf607240e98d5b1aae05f40b241ab857e0fac25e809b17be018464c806520c2416c21a82bf17be018464c8065247e1edc3a280bb00f2180c98c8d5d265e059c0d58d5b0bd2) (q (ReplayFast.packedGroup 6 0x546ab80d10212356c0e28061193205b404c80972972002a069c0d101ca033c06480c700c2326405d9173010235a4226805f1ad645d438091f907e215441af8b871945004600a8d5701a203940678061193201946b381d10022358c08681091ade356c0b680d31abe0c646ea827f194e35cc0988d5c81a700446b180d31ace05360308c992002357401e80d1002a355c0848d5b02da04346b781d101ca019484e92c304663584a8390710fed0046069806119320044140827b032a35741148d5e8023034407280611932019400a8d571ace07440a6906120ea411c0bd8d5f0632069c008936282f7034c0308c9902f600f46ae81ab84520344066826a82f7034c00a8d571ace07440308c9900ca0344072814d10861d140ad8d69019a02ec03c90072a52356c975891702f635720adc061193200fc0ad414d81a6359c00a8d5701a2033406480bb0132026c001800d1ac235b40a68d5d045649ec6b4819502b61d1481781a7122e357a0d3c31904b5065606880cd00c2326413d826b1abd056e06880e500c2326405d8079046a01fc975815a829b034c00a8d571ace018464c8281029a357c18c88de829b5594069cd6701a605346af417b80c2326414080d101ca033c04194e302f505360a6809b1ada02646b08da701a1053600a8d5703a2034407280cd00c23264032884320c21d143c3905b034e05340ca8d631ad208d491382811ae635749bf93191ad6180c3b641a7802a355c0e880d100c232646b792eb021a356c6b183c720d9065600a8d5703a2018464c806501a203944218745019e032406380bb09be05346b1810f1aca0c9c19981531aba00f414094e321ea05ee6b584570fa5054e11483f4829b03440308c9902120652069c313002a355c6b381d101a203940678061193201940698dd5194e09fc13d8d5d1ae6358c0868d6f0263002c421906120821d1483a8005002245cc04082631ad2113430191f91ad5002e068810d1ade00546ab80e500c2326404c800b1ac205347128fb11ad21d2c8b940d380c2326406880151aae05b46ad816704a20d0c6b381d101ca02ec03c86f51ede550c1a68d590c061b2c1838f6b0426034c298897d0ab20d82069c061193203440848d6304f64bac00a80e51ad64a2422681530b0e11d200ac0d101ca018464c8065017601e400a810d021235bc6ad81a7205604c406995290bd235946af832d0a72359c6b581c7058e11346a240d382f6357c0d58131034e034400a81091ab603940308c9900ca35941968d67038e0b1c421809901a63582098c0d12a660052069c17b1abe018464c80d304ee35740688015021a35bc0728e251ad245cc3a788170261034e0bd8d5f0356057418981a7205e1f4406880150212356c0868d6f01ca018464c806501a622ec83881e7078a089c1b187811ace071c9ed82c71f0e0e643018d750e1e2a92113c17b1abe069c81781ab0626447c6b0882d01a200540848d5b021a35bc072806119324bf46ae8ca7196654cc05f82c91ace35d461387210e1e35c40f5c5d10b4d079e0bd8d5f034e40bc0d58313223e35840ae86f501a203344d981e70a5e4d120f3c17b1abe06ac18981a70fa2034400a81091ab60d8c1cd8d67038e266a0d5c01501a2018464c81e71abe15d437881aa83cf292c0d3902b01a200540868d6f00c2326422684b71cde10cc6ba86092a9506ae0d3902b01a200540868d6f019a018464c85750c06428c2a08d6b2a6643ea0d3c80d0263034400a81091ab604346b78061193214e429a8d6b1ae2113472740d381a200540848d5b021a35bc0728061193214e429a8d6b1ae2113425b81c9010e04b40b382c71aca22ac6b340159496358c0bd8d5f0576018464c827b02621d14815902f01a6069c0f3825d002a10c20d3c1310e8a40ac0698d6302f6357c15d80611932034413d902f017635bc08784b7085a005412d831320e63592069c1310e8a358c0bd8d5f0576018464c844d1ade079c29a80d31ae104c605d80790262478c0b241319ac605ec6af8313062a0aec0308c9904f60344261812d0392356c97594d702fe1dcc00492070f3904b606880e500c23264032813103ce35bc226812c82f702ec03c91e3299e0592096d1a5000605fa069c4c3205603440728061193201942198435089a003c975876110850346068812d1ad605ec0f540d1835635bc0d3812d1ad601cc06880d31abe0aec0308c9904f62f7c05d8079044e35841308d69007e114c11a90f511de1d1404d800d0c0640bc6b6929b04b6134418992cf1ace0c646ab855b02c909861138d61014206ac6b781a7025a35ac03980d101a6357c15d806119322f7c032807907e20984830809b1ada134496780e31ace0b646ba9547025a35ac04d8d6d09a2034c6af91f9084a181c6b94261844e358405081ab1ade04b46b5807301a201e4130826508824b3c0718d6705b2551a132c12d1ad603841138d610a5a14dc8f74227835635bc0d3812d1ad603440698d5f0576018464c827b17be019403c8099044e352c98d90610c061eb441a9071046a35a41f8826125364e042208d6d1aea03843349009053a1a0c1e283852336359a130c061193203440698d5f04f606ac6b79071046a35a4096845f1ad508d601f845329b906ae0d3812d1ad601cc06880d31abe0aec0308c9904f62f7c03280790996) (ReplayFast.packedGroup 6 0x3ba41558e9c80230ab41548e90801b07847a0400ba2ce00849a6400781ee47da002c00d062600446af80151aae0014068800720023574aad9556800f003418980111abe00546ab80611932002c6ad816d000a030c06880e51ac6043c15f82b9000e35d46b08d6b295a3d7ca7086031ada3b04a59400d8022357c00a8d5700c232640058d5b02da001406880e5001a358c08782bf05720af40038d751ac2359c6b594ad0462113c9ba8fcb0e8a45b46ac400d8022357c00280151aae034403c8d67001a3584aad8d5d04520a5a006c0791ace00446af800d002a355c0308c990016356c0b680d101ca08c47e58d59228a00dc01e82451ab901e6068810d1ade00446af800d002a355c0308c990016356c0b68005018602fc07282cb1f2a35d403f8745028e148a008cd65002a355c0308c990016356c0b680d101ca00446ae90db0e9e205c00282c11ac20b1c6b382c91aea032448d8d6f0576358c061869f1ae63f3422b8e4f09e235c42e6952b1a1a0c944ca4011800a0b046b080d1019a494a006c00501a2033c06680c7001a357c15d82c906360952006c00b1ab6001406180d1018e018464c8079001a359c15e94491ac635bc2a1814c801b0014061800c8017001406881091ac60af46b382b91ac20afc6ba82bb1abe030c0308c990016548c3a2400b81a204246b180071ad6001415e8d670576357ca718790800f001415e8d670572358415f8d750576357ca5f8f70800b0344003807b1ad6002c00280d325d5002e0608d6300c2326413d800b1abd001600380610182034408780111ada356c03d8d6b002a355c64c80b91abe00143a2903b205e13e494d86032a32053a008c0151aae018426084bf002100166ad80b91abe00546ab8061193205b406080d1021e358c05d800700f635ac072807f02b600146b48f8d0c0611cc9b340b98176034406694c7002a355c0308c9902da03046b180bb01a203940668079265e1d143a687a50f7e321c6b08d0f0172359a005c0c11ac6001c0308c990016196a060c00701a204340958d6e8177001c18980bb1abe04ac00a8d5701a2018464c8d6f25d604346ad888f1ac502ee18980c1002a355c06880e500c2326405d8d5d025635bc975810d1ab6358c0b6938f265d04ae03d8d6b01a712e4aa240bb81a2033403d8d6b04521ea4136407b802a355c0688061096e13142618d6f25d600466ba812b1ae1002e11480d1019a018464c826d0016358c1438d7326fe187c8298d6a801703440668079021a315c6b78d75096e18c46b540078022001c6af800b001b52fc00a8d5701a203940668061193209c48018d5d05020a146b18d73021a04243128d6f1ab6458c6b5400b800e357c00880151aae018464c800b02ce05b46b28d5b06564622005c0151aae003412f800d00f61d343df8745205600546ab81cb1ab200440038d5f0016034c6b1812d066a0cf412c8d6b0176357421380d101ca0bca05dc0d125d6033406480c7017608a40a98d6907da1db2096c0d1001a01ec3a287a5002a355c0e58d590022001c6af800b01a6358c07280cd00c2326403c812d1ac202e43c8412d84264ac205cc22522d5003600880071abe002c00a8d5701a203940308c9900ca401c002803d2082357418981aa8017026404b8d611bda3562003c011002a355c0308c99025a1d2c3c68d65000e0f141e98d5b038a41b2003c061193201e40038d5d0446034407280cd0022002c0968745205e096c189800d0f4a04c46b1916b1ac2097400a8d5701724ac48d381cb1ab1003600a8d57000e3574111800b025a1d14817825b1aca004406880e500c23264032816d03fe356c42183d3001904b60038d5d0446018464c803d0016004400a8d5701a20394067807f010605b46b28d5b25d6042411a817f08ae358c6b48d6b1ae609648fc8603271a4b9c8824007801600546ab80d10192018464c80bb02f605b46ad92eb032a1d1411a8d69000e1e7480887f5025a026404d8d61282e35b2096c0611932034400a8d5702da356c97580e526da35c42988d6b089a468c0bf40078016034400a8d5700c232640bd816d1ab64bac0ca8745046a35a402f8007101a04246b180111aca0f4c0b380e504ba096c301831303fe437c0968d731ad6528c14d845f270235d2003c061193208d46b480d10192031c05d8221000e00d40bf83f11ad506560088061193200546ab817b1aca05b46ad83d3001603440728065205e003442181ff0396096c88f8d5904423f2c6b0400d8132025c0068d611ab2331412d417b8016034407281311ac606541e28749001603440728061193201fc03d800302f506560988d630016004400a8d5701a203340308c9900f202e40bd81cb03a607146ac8d711ab64bac03d8745205e09646b594b51aea37ec3908313077e447c288407b81a200546ab81c51ab64bac0e98d7101ca018464c808729ae01ea0bdc1311ac600546ab80611672326205cc0151aae034407280611932026404b80b91ac2356466290168263002c00880151aae03440728061193204246ad81c5202e359418983d101a6026404b94a881a700546ab80d10212356c0e280e500c232640328dca8017004400a8d5701a2039406780cd018e018464c806504f60c6c13b8d631ae635746b2810d02120f446b78d5b02da071400588430e8a034c002901c8017)))) (q (q (ReplayFast.packedGroup 6 0x78412a42c7858e0b0c75e4695870a227a343cb6516d51a0e36286cb268919ee2e392ec8cb71b2436286cb26423d72276c1c309d919660fc8322856b070c15a46578b322182324c44b28bd18f60ee91f28aeb12ec65841cd805e15d20cdc1cd033518be13d930a8c5b12f49f0451188ca144230dc4a12995134e22b84d28bd312dc75a41478de2051a2edc10527c500560c5801487f707641fd45cf813a44522e2c0e7263d170e01c93d28b6305e496a45a78de249f2104c34f0411069e23f81a68b1f1bb490041ad83be06b22c1c6d31d6d0d6e222835a8afb14342c74575803a209a2a3c59928ed15160788f0a8a871654a2c454186124fe2291c64f0c911446265838e8a0b016c7f944ed81d207f2271c2a921dd136602c841f87e6107a269c03d050a5372268c5871f49127e223947c89271b0c68c43f583aa1c443b243efa77e3c9a1f6c143027a1c621ccc2db04e109fe776827f0f8d0e462cd8415252108461f78b5d260a0842191cc41214249ca108c3ef16ba08441c0832307da0fd2108c21116be1bb41f78b5d0d9e0e645a487c70e4e2d5c2df86d9287e2cfc2c986fa84230fbc5ae839916920fb4581870f072208442d08b3f0a1a124c1c2927915dd124e1f68b0307de2d74191935e84230fbc5ae870f07220c8c1cc8b4907da2c0c84b8c8111120e144208aef0bae4f7c10885931666141459f432396a20fbc5ae92f107322d241918b3316a20fbc5ae93cf0b32124a191c3ed16060e645a481f90645124e83386fe87df0e645a48b2507de13942ac8b1487df124c2a78b330da60e645a483ef1649124e1cc81f11e910fbe2cd83ed07de2c0a247c7c5063d12362f585f10e5911d67b5949288cf1b844b6446188d632221f6c46707322a240f88f4907da2d7450b8b510ab22c54329823f1f52104c5e943ed873207c47a484670d9e0fb458a8b512222193c4408fdd26e63fdc5af86db16ae2b64217c6891b110fb62a68b33073207c47a48467164a0e6436783ed1106207412d841516a10a36325825705190e462cf8b5f0dae0e421dfce770e0239921c8c3bf13a210bc1cc8b490b320e42217c3bf13a23ce42ae8474877f10bc1df846716be3ce42308475a7f62d72233c3991692166c592446187322d246788ad90a9e2ccc369859903e22bbc1c68716877f10bc1cc8b4916be2c0c54483bf16ba285c2a782eb166616643ef43bf83f20efc0fc92730c1e222433a88410d56137c2ed442f96be1904217846116ba2d442338a1688e7360c9f790b288cf156458a839916923ce42a78b3315121664209886488c319045a88a1716ae2d7c84b88811092360c544442f8c820e645a4865f0cba2c545ae9097111221041798b24885707e49ef44278b3a229a210c59d272110063678fdc87ff4c5c93643fd8bd618421fad35f16050efe17190be87330e642aa8b5c8733154c58a8b51164a2a24208864f07320efc440884912990e665a88b250aa62c541cc8eed16ae17ac4af884d110e3fda1f7c55d085207e44e843ed9d1e2d221dfcb5f0dae193c37c43998b6a2d7c5a88b250aa62c542aa8b5d0a963a1c5994395a1fe05921c9c6d10da62ff21c7c5e52241087e084821e871350b4904429b80ba149c14d434b8dd233c41a889831b120e9c32e8535068e0d0c1848b6c868312ec8284333868e0d2416d832886373934705816d19f509861308726862b0e3454b42f790aa1842178c4b709d90bb61c293c524e6227c44585cf0fc2310203dc07b0c6d0b767e883dc85b30d642ae8356858339f474f83191c0d009e01382c105be07a439081bb037e048404f82d907860dc417886f105b90b660f4872103760bb40df81210736319401382c1013e136c16f8ac5064a1a5416c899485e7166c9f94027837e1a5c271807300da009c39083810b3e1a649b28485017a25cc44f897485db0b7c0f4872103760efc0d481a5037e343417680190a96051416f872103d20efc0dd81a90aae3432178c72109b6311a176c72109b6311c1608dfb0e4207a416f81bb077e1bd40df81a5060e027c16ec2d90a561b3216cc719009e1a6434d810e85ab12dc8b142c9838a07f2160d33123950ad60b78fde853b42b42e490c684c30f6c1ec8ec30e49097e12f826114a10a6e8dc8420852f0294154896884ff0b6c8eb4273962209965848263882a2c2a130ca4104be103c521425f9986290212ec2ad055239e212dcadb1fc509661a7909884ab463c39340b78fda1d1c21680b7010109465d681f9174109161c1838d17a908ce25f92de846305fc25b93b88453016c84f422790ea1adc2fd41ff8b424a820f3c5930b424c742be41ab8b6229920d3c18b28c50656028809082f707a43e3415b880212720a9c15302b6334c0bd85d1274905ee742827f19e9056e66a828504f234142e88d0282a7054c7248ebb0ba23ae20a9c15302b609dc72a85d11dc5056e67185d11aa5054e9cc8ee0829f0e845e5414d8d6e3dda0a3c5f3087a18d2098c0a309a64bfa008c0111b2636141538d8e825b38646ee816b1a4904ae1838f4e81a70b046a540d18a121b5c294840512fd030e1498368818321f41c681992502227a05dc38116cd02e647e8c7080f71b24360834480f312e40ea884280c30b7c9814015809e47ea004c4b901da128c2bb819d0f0a40cc4018757091e002405440118022) (q (ReplayFast.packedGroup 6 0x35c35a93231541035e06b8651147d07de5fa859517de2fc432186d901ad04d632886431489036e1c9807101b6300c5fc8c07061a167443a8883103a096a06dc0db0726165c09a814b17fe122c2f68fed05262a8a0a5c071156504de24587ba826b165c06d839300e22ff46078501181a122c4988f810b3e3bb460586d90bde0d9c86140db975e2eac5d484151efd03662458597082a1404646881f1032218c41183b3290a15ea06bd37300e31c1c3828071182501de600866b181d01c603b944f00e102f62d7872280ef1c243838c0480e71b8c532825480e31c2c3838bb080df3d440df406384ce235200cc0630aaa0062031c8bd003100961f284168033006446b40238d4a34a200ccfa30a9a154c1de80bd04ee07b400c8023004a36ac1d0945d127a25142cf89010db21f1c4a14025817a07b41de80db01ae018c2cf85cb03524df449e8945004a251a031c1ed077a49ac038893d128a251c49f86d70b422402011c023003209dc0f68553077a02f449786db1ec6222442080631202167ca2e893480c702f44c783a10e81008e497855304ee3d8c444884100461b7c0f683bd0b3e240403140238aa60ef413b81ed00323d8c4448841252e49ac48c4019817a09dc10781ed0aa60ef42218019125e008c46388d3004a167c2d080d912762324286876a804b1b5c4804023925e006413b81ed0aa60ef4012898f24e62224420802300c71b542eb4023804a09dc00c898f01b2008c49e40258aa60ef4497801904ee07b4039806f00c624d436b89010b3e168406c8025127d01c605e807300e201bc03b40d9817a01cc038806f0b3e01de24986f525120f4c45840638aa60ef42cc892f0d9e006413b81ed0db63d8c4808881110e21fc444881b0f421f0c42085dd0972008c4b0870b0602094c036806300ed01b60a581d52671018e45b84df088601cc03680630a0236a46468737026a04dc20284850fee0fa42f8848d09ce409203bc8b70972167c039806f00c6265c2d4850d1066152489c86f100ee03e414689aa8047154c1de859f00e601bc2d08023071a253c012c50d03ee1522011c553077a16842cf80d901ae006418983c3125e09dc039807100da2d9c33a8023129e49a46e781af22fe256412b89151b8e33f2011c553077a24bc2d08f6310fe1f0c2cf80d901ae006418983c30db609dc03683010642008c23781af1b9e49a41c5402384ee0c4c9a180bc803324bc05e827703da154c01283d30fa60ef42cc80d700e601b401180190dda254c3938f6b0b3e24042eb86b3107620f4937881b110604cc28d86ff037a1014320916709091f4e36783bd12961c2c4a98741130a21042c988968e831bb44a98727130a167c94a4025817a07b41de93950e8224f47b1888910821bb44a989850b26175c2cf872707aa00923a0c3bd0b3202f40f6807100da07dc8ce893913da0f5437f8727134222221c5c07300e21d041c689930de23db2129c30104a60e2c18f476b80e601bc2a4926b0de223043a088ce84ef156c00c8023028a1dac0df402580e201b400c8025049a24e2064cdc3195a09dc6dd40bd8fa61fac8548025003202f4038806d0192036417e87fa900733e47248ce304ee39523fdc24902351fce25b842c817b02f447187f30ab223b23fbc9750cbe26aa1e4c38307923d823f9c7d30dee1fac1b047ef8e12443a3ebc0b301011f4e3eb87d30fd6241446347eb8ab63e8a3e9c7d71f461f4c48485530ab607dc1de807300e201bc46887ef0b3e1fac36b86db0db2234c45f88cf068623ec390917e8fd716647f1887f1ece1fac469895311921c249fd47ef8b321b4c039806f0926152445f850d1ec62324440870910d11fae038806f113e37fc1c08343117d1f5e0b38fa30046006448281450aa64f2a249c07300e201bc24992888fab149c49547d38ab21f4c2ae88c28fa702f4485899d0ad24f2a3e8c05d23a10dd63668375268909868568260843308641f046498c92353c4938f528c771b2436286cb0c765234907468385ae1a0a324ccc70c92351a3e0c7011d2504be09791508513191c14446699e7e3cec3348ef28b930edc2e4429d853a42b490d47bd894622123ddc9890f6f23ac1d945db809e023a0c7c5e316f5057e0c7815f020e10fc2ab84fc859f31b41498bba82bf18c40af86ab0bb60414167862b03221edc1ed82fc8f6f0cd45cf47af813e3ff23d6c7b51655063e6f7818f031206fa3d5c3270c651ea61538d7e86ef1c8c1e142438956011422283e50eda508420c400f9df6003c121412b82560ddc7b5468589760afc3424515896a128c27590a70155144e28a851300691e9625d84f08f3b1c143858bc888df375c68e415f88de544c312803302be033413647998142365a3cbc09722bd1e567b18f6923291e469c38a328f0b286c3c0c23f15190cbe5c3832e80ff00ec077816f00fd026604c82b920c11de6316911b24991dd636286c90c6d1dce32285eb27411dc62cf8f808ecb16842a345818da216023b0cb6317651d361c283ca8e9320ec3ed81f91fd638342eb4743a07632fa1e5c3cb2142425a39fc73f0ca219545e8473f946e28e239dc0e726811cd608394d28e5f3734579472d87020d1a395ce1d1c0e17e470a471b8aba26b238bcdb71282380a199c6c906651bee3698a0c8dc32ef432c8be08d8716fc67086ed0e4e) (ReplayFast.packedGroup 6 0x1640f8806f037e49b4436849882bb18ac5cf413f8c82219a05dc13f0b3e02ec33a868910d502ee09f859f01761bdc0ae84db03ee409c32a864f14c2295c528854714b5057609f80bb0b3e1cfc34a815c82bf1b1c29e8634827f04fc33a8eed0176136c39f8b67070a05760f8882e827f02ec37986f7124a19040a3856f02ba0944134886f0c6a14b421f815f0f5a18cc1938203027e065a128c0bb0dee15bc0ae8eed0de619043ba834d04a21aac0f88c9484a302ec37b856f0c8218e40ae86f30eea0d3477691b503e2309a05dc2510cea27d405d859f10d7183c26d40bb8aae1bdc1b082510cea1bcc4468631112e152482280bb10d5225e12885570dee0d84446852f112b0ce47e9488d8cea1bcc320886b16ce0e04439c343068a14e4698486b93ea136a128c6410836155c4fa86f7124a0d84433826910c2097c79182510b6616dc29885350bc2177c0718f191c2a39843558f1d01ca1314a8791631a3d094632088670de621ac19d833504a221be363862b0a9121ae20d886104be399c50d48678de618e43ba8539069121863288655162120be570864f15d520163458795887218e237ecb0f0c9e2d1226dcb190c9e2d521b4c98309b63622191c70b222101ee1d1826907be1bcc16882d300f50c361338f74851b1c143838c7a84e71c1c5df4251973e22ba0a4cb1701830524060886324e621fc7b3825115c20e3458790ab06d62c32128d273110201c45ba8b7316de09162cd911081830524122886315c249cc43f8f67071a2c3c8558b0d11021f2c28680c0848b0524039807116f22dd45b88b7324e6166488888808293152c0a48acb10c62b84786859f1246137c58592731102206c4028273161232342ce8b0d051a12ba0a4c073048a2b2c0a4886304a20c341918bcf24e63c3443f85a106d62f32191c3690cb22c3a186c54b029109460398245159605245d0854b0aa2275c1288de082932b2c36d8073048a218c433830d02922f3c7868fe30b3e16844408bcd0f9626649344149829221845fd414986021b6c7b18f0d0f2a0c8c99c83691102131c0e481690cb205243e586fd105e379a430c65906d10c364338acb10c62bd41868b0a86d30c047b18f0d0f2a0c8c99c88811116131c3e587e106d2379c85882b910c10c3618086db00e23d8c44087cb1bce0664415830d27f5219e5658ba90db601c49fd859d174d218e0398b1886d70e347b387c910e6167c431836a90cb16849e0486383323292430c0f521c1034e1c683010dae1e547b19215110221fc4458f0d03921f2c3e187e1098e0da418f90b101ea034a3b0c119105d09163b08b690ec209145d047618ec20e0c5b18b7880e701cc2a781f690b74c8415248598da24cfa356d2091f5d07de58b81f70d5a07dc42c8b11159629ec1088929141121666c48f7b03ee3624348868f074e1a6c34b83dd040a0fa42708247124a004447b47f7821615ea0fbc7f703ee270a1bdc64b181507de1bd87fb03ed2156149925c83ef0dec0fb921d00e221a44408f63162d07de90e885506fa01c4434888115ea2c5c6498071161e2b840fc93510b3e07da42ac07117a22dd460486ef0e9120f6423885d24b9209e1499244904715dc3bc481d903a128c2508d94903b3c6c2558d9890330e9ca2887368e4f31947b585bb8b761c9a037c06f03791d264348748902b493c3e647fb961e166c58447f9957208423fbc55100e51e6663792ac86f7152c039421d8b760dec10e866a83430e84a1a81a109c10dee17d837a87230bec14ec58f05390dee1c9866b06f501ce1c88bfd06fa01ca144c23f1b060bac42887a305110e461c881f100e5006600c87988f5f00643d7426180320982289c0190a25141600c8504865f006419743ed80320fb2098c01902611c6600c87188fd7006443342dd80320b7214ec01905391f4e00c904a8f77006493d41578032055a030c01900c11eb600c8ad08f430064674477180324fd23b5c01928211d0600c94148e6f006485646d58032436235ac019209119ae00c90c68be3006476145d780322f9a101c019040515f600c857c8b530064631439d80320e720f9c01903e5163600c8b8689c30064270457b80322b1228dc019285d139e00c94368927006488c448d80324c02213c0191cb50fa600c923c877b006491743b38032472a1c9c0191fa1038e00c80e2806b006401a43918aaa27d45888b171626190c36c825316110e2e20a89da861b16542ce8bea81af16bc94987f90b1901ce1c580d700e616fc18640738716035c371850d0b7e409c93a8f591dda01cc9ac91c112f90e2e00c838b01ae143437685bf2676163c7768983100229949d9897d042605940c18ac48717035c1c5850d0dda16fc93a8a6525d225c412a438b8642035a1b3c0190dde1c9c1db81f28643006467685af0a1a1bb40d581f2861b15742868f590756260c371880124ea05949748548851b121c90942778d12409a12dc59d082a0e4435886b3124217ea129c4271f1d07de0388eed03ee2a9c608867525c907de77687230dde2dda06dc0db1c09035e58480d71615052e6c1823f05d6036e3d6885081af035c1c980db02962c3206dcc030a02036c776859f1f02303206dcc030a0216746058c0d0bde036c3b893a281b7122c038935681af0e4c06d8be917d616545f78ba717ea07dc3e3838117e6))) (q (ReplayFast.packedGroup 6 0x8ec26d82a52372080c9a6850d0b1248842cf8b7b0726099c44f42a58112082c11d806f0de62494320850707da050c152839322420f741f0832525720cba105c6f7041615bc03780890de62494320850707da050c15283930d561a3407189870f5a4dbc19a85a6854b1a2c21f8634850b2fb443a426787024dba105c0890c8201bc217843b0a9a46e4095801d126e073483584850b96033c816412b92564aac242406f81121bcc037820b060e0e6c952812b04a313ec27a8c87069a058c249908c841701bc044812b048e0944031c4fb09ea1904492820b01c60e4c3b583a304d20b843ba8063054909467d581b922ce002c00e921318ca1a9c1ee42038dae080a11dc925081a08ec492840d09e61bcc320834507261dac13482e10c6e17d4152423b89e6249416e412b80de137c0958089085e1bdc36789250ade1194206823b068a09440b18c1718ce099c2cf93c5224a02e2133c64124461bcc43786990c69094628685c111f108ee134868d1ec9056e29a892280df0224217806f124a154c26d86d724e621fc49182171ece167c2d985b71fca0e0416e406f82561bdc2b7815b0c820224217823b03e210ec242915b04a201bc84081dd239d01be8ad86410d560bec816801d00dd094609586f70ade056c320823b03e210ec242915b20d601ba11dc15b0c82022409586f7124a15bc21d850d090a456c11d85350b7a17041c986ab04ce308c1d9423b8a1a49e437b812b0a1a1bcc2b7843b0a92056c320848522b602242178603178e487c0df90850042374424c84b30d16201419d83310dee08ec12888711bbe2af428c84a918310946123890d04a217e428f42519d3e3a9c7548ead1d4635fc0ea82cb07ca1d8a11dcf1f1b2a3c647918eeb1e223c7404a806b058603b41fa415b8256106c2a981f102b608ec044842f04a2172c06581dd03c64b140db4251825624dc11d80cf258a01ba0adc12b083610ec32086f3047602240ad8925236e09442d386391eea108c34686c700b223e41c980e30426043a128c12b083610ec3798641011208ec0ad825109fe10bc6338c17080a0a1436b932d03d10a16633820284a31bcc1a489250c8223e41c98250847704ac286841b08be19040448925047614d42de85c10726099c14285a71a7e108c1e98059037d0a1619a825084cf488c1ec832704a108ee3208089085e04ac28691b70836117c37986030a92487c1f9849908461a2c402803706760cc4123823b185e2d5211dcabd0476099c14287111e5a3b6c69542859e263b6c68e426784ce1c4469582851d59099e68e82851d3d08ee7548d271e520a1476d412b82561162031c5f500c504ae09580890a9a10bc26d823b0a9613342cf8925193e44841c9889f07020f7211dc54b02560ffc2a6812b26122f5c0f8806e825708ec2a693092356022421784db24e621fc7b386d704ce19d4346871505424a94037838128e24b14065812a84cf0224320930923561aac17d82f9258a0a84952806e84771904044854d085e136c36b86f324e621fc7b3823b0b3e14c47f2860f070219d4355920f05f64b1429a834707ae06fa11dc089124649b41f985090c824254379823b25d212642a4868b067618e211dd26d0a120224320842f09b61bcc24c92e90d16152431c83310dae1c1455e8c150ff64fea031c26700c63dec11d440d874a0e8c1a240bb876e0ed41a240898112153405d434589e613e407142519fa61aaa0adc68b087209440ad863484a31a2c21c84dc811302ec2ad80888407305c9fd41e994b219446284089817619041a2840d04d2094410180bb0c8210ec0f48335241e1f1c34d86990112032c0ee81e312ad022633a892501c60c1c2cf860f06161b244928641011216340a2853d090a100c8ad92a7194114f65e3840510e214f4359932d166d02265e386cf011212142028059021e21c429e81ed0d664d449968c4c83d302ec21d840d04a2080c379864103d218d429f86f30dee0d841a38d0d0a1a3f4a29fc53f1fa507a61288925081a09a42a386410c521aac05d85350be610ec10186f30dee0d841a381e92a1e173c242862b204e0ebc9b2893700dd18ae0f88fa68a8f02ec206826904a21bcc37b892509f2038c0b181e925dd103612886410de602ec37b843b1a6214d4206453d90e22f1c9fd425181761904128834589e61a2c63e86aa84a302ec21d86f304a20d141a4c6cb067215221a2c251040607c41a286f706c209a47768fd30a5e4a1c4128c2723fa255a1a2c25104ce09a405d843b20d61bcc4928641028e22bc01a86c710de23e407184f901121aac24294db0b9e24ac0df4251817610ec8358eed0c8234c437b83610de6249432086391eea0d141a486750d1a1c641c091f516ce022427c848500be27b450d42038aa602ea0fbca3d0ca22f920aece1902da349209fc64f145d02ee05d85070de604fc33a868909b6183c2cf815d0c6222542a4415d817604fc33a868909b61bdc2a8836116ce0e04379864110e504fe05d873f0de61bdc367854b0aa204fc26d87c703ee409c1d786550c9e2e8c53089b727521d2209fc6410176051c37b892506c204fc134815d241e163421f85070c82050c29487d100b206fc28887af02121aaa0aec6f706c21bcc0ae859f113e14d4396415d817619040a3854b027e099c283892502ba41ac01a81430a52) (q (ReplayFast.packedGroup 6 0x51ca034c0690e710d1e032880a83ff164c0ff4341857e0d0219dc40f0b0508c62268230852f0b8c14b40f581ea5422003c1c9000d07ae0e481ea8013073c004432f9a264f0a192c1c927fd0bf64dd8dd3137d0b8657b8b2114fa0df4161cdd315c50ac602e8422854b104c20889e6853b10f431f4295854e4972142d21b0b8e1cda097c6cd024a04ba10cc1a92762524c0178123282502260658088818344241ee406f899a133c1bb406d80de153403640b98b1e0a7406582130af501be0368553018207c403780b9043101be3858707211e01ba13fc6db27990876390821c8433018c9fd86b30db61b64a25821927ee2e42139c0cb0a1507de0318b970c862e62060c06d0a9a07dc4fa81f71dda03042df8c1684cf51b4596859d163d07de036855303ed08ee5338b7d0b3a2e0a0fbc1f10182018c11d83bb03ee018c37b824706b23a7ca3694268477249403181f104a2030460b808900da018c32086f10876143411d80e12146201211dc0630dee2494320839301c61a3431c82db07b24d0c16e40c1847627d4060413f84fa2caa060c0c1027d08ee13381f100da018c320823b0d1209fc496426780c601b411d89250c821bac34487c707560ea41a286ab072610e4402897b2819094606680cb019e084c1e182dc847707c45e3813e8437131c1fa41f780c61a1c11d865103ee086c1c18a288477018c50e86510d0d086e51a8651178108660318a2316fd04fe03193c527f61b6c51480630ca22b52060c7050e0e29c4146406f8e161c1c5e1406d80de01b409f806303e203020b8c40702e234d42288d42827f04fc036c54b00d904fe09f86db0c9e07c437e8f4927f6083e2cd8b2084072eec2cd8bb4827f193c09f41a38e4e068c2d7825483d30664871406d80da01cc32780630d1227d48138c171b5e4bd45c28b93171a2dfc2a18b8a827f018c512865516e901b626d81e900da0df44308a1280db49cc44087cb00c61b3c06086550c9e04fc1018a5714d627ec4db8301071a3c3499c887d12de2d9c991806d0ae6131c3b041e983d2018c06086550c9e284a101c0631442193c51241e98aae07c20e6cafd0b362bda0b1c70b0e0e2a520add27526b2409a09ac3b50d224dda095c6ef076e16ea031c06300de154c0f8812b00c6080a095c20f0cea056c03186cf03d208ec09a86ef02c6086409582510c962f845de81f90e1607342cd91611c1a4d420b1c23b026a1b3c321865117ba10944738a31137228ec536870b03f2058c5298be324ca458410d935108520a54149848903aa3d5a128ca2f14d21c2c36c81cd0b364fea10dc70b26a238341e6420f80c601bc0ad8641041e13dc355913d1b7e0b8c3678135178e325412881cd04ce192c5f08bbd18ea086c5614267945e28e45348a6b13f60e1477a42518d9e190c3288a53146228ec53689fd04370e148588f8305261f6c77887b1095a0ac2107c06302b61b3c320821b0d560b8c107823b026a4ddc1c08267025607342cd825084cf1b3c321865102c628c4a078a3a847708ec10c812b04ce192c3704267945e196451c420f8c82086c355815b041e4ddc1688fd705fa03fc0dd81bf0242409c72b425184a2192c5f0940f17790946517940f1471083e320821b0d560b8c0ad8063026a083c36b82670c962f841288bbc84cf1b5c5178a3904a3404c858421b82b6018c037892509be094405d821a84a3018c26f815b26ee086e09a81e90476086409581cd24e6166c44488410bba07e410d423b8c8619445ee8a311372196451d421b97c2192c51c415b80c6056c101c55300dd056e10183a702b5082e38582728407080c0ad8925041504ae0958a60843326dc32589ee841f058c9e2420b8d1e172414e839326dd08268228328840736240adc06300de15340ad41e980c6156c03741cd986a192c52841638c8619445ee859b14a5056e0ad80b98dee02e42cd85991831056e9e2813596aa190c3288a6e8257192c63540b997ba2d12044c2050346255a03dc50d291501be29181350a460dec5214063924a19040448063069e02e403784fb09ea086c03d80e3074a0f6a037c0b90112018c1a7892500de133c350868d04121b542bd406f80de190437980890172018c1a786f7124a056c1d183a5081a04ac31a86c7041e15ec266897082572494265812a827f04fc516412b8fee038a05cc0630aae02240ad864100c60d3c1d183a501721a2c35583d5019e0e6c03786f70256255c21f80cf0de618d436389710b7a319400e8121011e2e720adc08904b2018a095c55b00c502e649283930432038a037c55100c70224379806f00c60c1c1cd92a504a24a941cd83070de6321c0ad834c80c701bc0448063011201bc49185b7011201bc491859f085e02e41c08553113e136a05cc217124624942d982dc80c7018c1d286a72119018e27d84f5124a038c1c982470746018c1ee406f83e21904379808900de04cc2178203074a04ac26f8c9f041608141ee86a1039a305c21d81630c6a18e4437859f278a07a405c926f0ba907368dc81cd03465242095c06f011210bc5e381330d9e04ac26d86d704163f8c440888310360a1432a864f04be29842908a568417022410180cb00de249428383ed040a050c05881bb03c623e421e87ac825719040378203209a10ec2a68485126e04aa101c089085e2f1c03789250416) (ReplayFast.packedGroup 6 0x18c43c46358b423fa46d44633a52e3f9c6d4430b8dea0c2a315c05f006917fe57f81f9139917763698b2e811f19940478d288baf106c75945c98a02079a2dac7050e162a622bec23f14f5141699686bb10b11386507823f15011256331870284131ba41048342887339644dd43fd8a5e4702185c30b20ed0e2e9b5849c8693104c58d430f8c8a103217ec5fb0d720bf4427423b860e08ea17ec8210cad01ee03d85d6859f4a0c10842a5826216d207cc0f901e2349213fcffb0a09098e6378165061e0de2044c2470111096e12b8b4e844f1b3c11386b10d5e4cfa12cc70b0929094e59b825b165108764f489eb081e278a10dc2a50715068632383fc80f700b403d41838596086a0a6c0f7206103061f38348817306fc0908c648113053403680b906d236244c181a10cea0e9c12c80c11ef6022424d8183043a1724270421d91e608446bc825283072e8c13193a92135022604484e126924d2a05cc0c1029a08740f8818317461a240b9806d0dee02e41ae8551182e09fc9b9418383e21a240b9868f0dee022433584e10726084c8d8871d07c20d7493a850d25d2060a10ec6f7029a01b406081f1043a2e8c0b980b906ba154460b909a84c7509c55f8c2b18aa31b41678e32843b409c0a640c1829a44f4483821d120e085c49184fb0181094e2e3843905262b8c2458ae6829b098c17e85dd00c6286c594878104a62d342cd814d0afa4dca129c5dd04c60bf42a5806314362cdc5468b29082a4d6c42788210b3a105456d82528bbb17fc13182fd0c7a18ac031909711021c1436786350bb918ae17e82630bfe18f40319097110221243158633141518ae03190971102212431f855f0c56282231fc63d0c6b018c31a463d80c6425c44187050d9e29f431e8e8f150518f653e8063212e2204424855f14f618ae35f82108bff0bf4131862b00c617fc31ad09711022124319ce7f042118ae03186d714fa094c53f42fd96aa098c17e80630a9618aa17ec0630c69098e03682630d9e0bf450d8705212e177444042fd84c618cc17e8a8d1e9a185a17ec2630c661b5c30b8a7d04c61b5c38282fd150518ce5aa862b96421b5c38282fd1689098e131854b143617fe84b8881109218ac5068a0b0bfe0842315ca510c56295a131c2630dee18fc3c0863d0ac618ca31fc26316a918f61ae90630d4a3aaa319c26316aa18f4319935b166e1054594463d95222ac455b86db04a518ce42688871e8d098e13186f70ac60d7493f863320c518de67584491d4518ce1c0889f0b3e1a9c4914263a12e220442486330c6a4d6c2a9826315362c6a131c66704c518d62008b210b3a2cba319c40114fe167453e462b8b3a10022eec5dd1421185e60f82108a3b1474727460fa85a4daa304c9950a1a18220f9cced0b5e07ca28ac0ed0a29182619b85488c0f03847fc43338d8e0cca2eec9771415030627a80c08307060c2a444dd89ba34ca2eacc3718c2122c63c42af855e3174a2345cf8d261e522e3c83d1c0916ee32f86aa845308a48a840778a8e01da2dbc6d122e116d626a87228b6714d412a4583a75e3d6a0bfcf7b049e1c9201ec03d02fd15f635884948af71c143848c688a3f05b471044e38a3e138c65d438b93ba0e2c4f14513a6aa144c2c5454399b2150c730457381c248da247c6df0e2a123c45245478a8e313c2078413186d151e20884131839150e2248e62892b1b4493b407b80f612542be446f88de384a29fce191e2a0c64766453d93be27942d089e08a4716dc2d983928a43185c5cf451f8e2e05bc0b68dac8a3332a413a8caa8a1739c469e816d1c5113e616d935289c7250466440c18e6e030226eccc90632341a24ac49501c512a62548cfa89b7557c87a80e71b3512b625686070c123cb2256cec90c0a3b4a22cc4591a02181468444a99d9211347664489a13a4b2c1ee448588360fba22cc6071a9110fe751844d1d4d10ee73e8d8705563af221cc7b71c09108e01d8039000905c60b8864887df0fbc21189811a4910a611f80da88474eec2228d1e881b1b4c43d884d082617ec35d932c87ff437467143678b6a0d9a1fac9c50b2e272211dd2b90e321eb210cc3ff07ea08ec5c083f504762e3c10c8551171201b412d8b92847708642ab83f5043210342a8823a881b1c1c036909a844f1be444088831092089a1fac3f50421101e6f78cfa87eb0fd41ffc55704310fd610c855100da1c1c133943c85fb166c9b942e18e0e1b3c43442198422086403686ff110221245018a751c0a2b52161c093270a2644611421985860fd403686db0df2222c3f088810f961c1c1708a13165e2a146e992f521662bac2ca81ed04322cea161c06d0db61be444083f50f960b841be82fd04a60b0a170c2e107eb01b436d86f91102212457f8e0507b7281c11f8a7885fb01b436d86f911021f2c53f8dd306fa2b92170c06d0db61be444087cb0e0e0bf45428dd3287a2bac0f888d91676165c17042fd80da1b6c37c88810f961c1c1be943d05fa152c1ed8a831ba62ba21edc06d03f24d842c9919f242a1cbc3618ae685870b0c53e437f85420dfa1e6c6c110dd057e378815e876f0e8440c43b581f21e921d2c0e709c50536357814c83d712e40f5432581ee0c9216ac0ef05a90e6e376867a8707042c31e437b86de1a0a1a7c70724bd089e3688226869b01948034349896a))))) (q (q (q (ReplayFast.packedGroup 6 0x6b60758ecd097202540728df1018a128c2b881179f723b2a086c2b90cb63af202cc0f5088603ac76680cf00b20e5c30e85390a62126c94d8e0b1d9e041407d8103103a182c0338ebf1b0e39340838751105a001c0f582b90e1e44ec75e405981ea110c0758ecd01ca033c76984bb022e3b3c0d68ec723f20fc430185210c4214e4705806703a6043467d80591d7e03fc0848d871c9a0c6c04a85d1199e371402e834d1d8a0b2c211434d81960334063851b0b1a0dda02cc0671d9e3b4c07280cb019a031c171834d1b0e016407e851b0b1a39341bb83df1d8a490c4b18182869b03ac7668ed3057e3b3c03384bb01ca033c04a936d030620d4762868106f6126447a410d81d63b3425d80e5020a03ec0818ebf1b0e393415f80950f2604320d6c1171d9e03ac76684bb01ca114c67d810501f6040c75f8d871c9a12ac08385d11151045e29880f5888603ac76680e509523b2408280fb020601ac25b844508963afc6c38e4d1d8e3b4404a810d0ea241a407a8ed3057e1d7c003845c81eb041475f806b01d63b3425b81031c9a03ec6c38095021a1d4407a8ec50eb6205c3f1906901ca05841a68ecf022e3b2c31685711f3a343208bc1051d7e040c72680fb1b0e025407a8ec501ca0fcc0d68ebd0572045c3af8e7d038a3eec0c08e0a869b041475f80fb1b0e03ac76681031c9a04340b0875b102e12dc07285d109dd06b61bd94c30c2a46c208bc043012a03ac76680cf057240f40038e35022e3b3a0b0c0eb1d9a033c25193f11d95043602981070946107c76541079b3a322c73e8dc503163eea075c10d0202041c75f8d8719f6058476980eb069a06b439d434d8e8e41a40b08ed3020e33ec0808d87021a3afc3cd83a51cfa08e692a8ebc81d70584769810719f601940808d87007202540858e4d021a3afc06580c702ce0c6c0b7847b1b8a047c29c85351d9218fc76781c90b660d343a29071205603d407591c9085a3b1475e8ec707c60ff411c805d006916ce0838cfb0216393418d816702de371429c811f0a4b1f54481434d81ca020c0d6c69d0c5d05860838cfb0202361c01c810b01ca05841a68ecf0a4a240c0d680810b4f14d418d41ad8a4a3b24262834d1d9e043475f82bf020e33ec03281011b0e02540858e4d01ca1d140d68843038638d2292c34d07db14c4767434d82c2043475f82bf0cea041c67d80650202361c01c80950216393407284c703923be43af884320b641c4834878707da240c2d3834d0a4a37148d491788a4b042c72681c90202361c04a810719f6131c072810d1d7e0afc0b080651df241c433a905b07da240c2d38525018e016c29c8e0b0a5a14dc45a822f02223fec01a45a7820e042c2a0c53906350fb667d85c5063614e41f68ec88983494c75e41ad8e8e41a43a281611d8e043475f82bf020e33ec03281011b0e00e404a810b1c9a039426080f510863b140e28e0b0152129c7658587035a0e941b98ebc898313142608ec926d23b2a292c09519f601943af90691d7e1e6c73e4161821639340b08513839211760e28ecf0a6a382a0b0c45d1d9213140868ebf057e041c67d80650202361c01c80950216393407280cb1df241c4289834d00fe059c18d847b1b8a05843ea451388e2041c086893900be46b2284cc8b1b8911760868ebf057e041c67d81011b0e00e404a810b1c9a039406780c708ba0fc47da85310a7214b47678e0b0636131c0e4834d116a24e4088822f0c55126e67d8ecd0952114c8fc8ec688f7393467d831b02de460c6e2443da7de360a21bc58d21fd0abe1c282ae884703bc810423387ce129c119900f0151100e36885dc804f32f401343eda39210cc791860d1d8d0eb616e83438426038a19cca19270e2a2a18ac42301010a9e6bb83191b0d0a7618a8a8e84d303bc043423b80d6026c25e906083570aec13a8dea828f06fc0dd81212555050ea1381f902830f6c57f413da8f60242087c47b212903462ac80930122032c00e816480f71b8c29a85b31eb100b603686bb0de600b43fc807b04221c1c84d859b0b2e509c270850901a206ac0f9878480f74a8c53e402d8a4e04f40a186bb0a4a01ec0448541005a0fb401a8437021d00b601686da821f149435d807b021e050c09e8541028e00d2087c1430d76050403d86f70a4a02241b0813d0a8200d41f689910d460a7413483ad07de1bfc4408849042228242be8e0480f71aec0a1813d0a4a043c37b808900f5043ea22823a80f705041b086890d161a340a186db006617cc7fd829f00f6309c15385350a9a10f4201899109364dac28983390d3606bc0d985a70d46043a153c6890686187c34d8eef1d563c0c78b83db0f0a0a9c1c28a7680f71a2c34681430be600cc21e807b0936100a36dc52502821b6c2a594328db7050c1f687ac8d8707c415146bb8112086235cc57d14111ace6918d270aee332a332c665088e115466e46b1847e289a357c4b5107232721dcc0cd01960ee22d9c1e50b6503ae0758098896b12d4250908684871db43f69069242208fc12142f1888a0bc234ac371258d1a4e81d902b098639ec2044687807e0204a0c80ef1ca51a0e0ed81dd1eb119ee50e8a2a855f0bac15746659cd6113c66d465990da448232bc0cd23bd19566da8cdf02d63802325c06500d63482324c6a10ee118de31b8ea08c7f3b242618ece8c7b) (q (ReplayFast.packedGroup 6 0x9e00186c90d8a1b2c06682a90219003e0758ecd001e3b1c0a6802719f650643a2902b0bd2048a0a6c14d004f048c0078ec701f6361c02280eb1d9a12ac2f487ed20d2009a0a6c535001e3b1c0758ecd0a623b2406780cb019a0c6c1f48d8709560bc2007c0eb1d9a003c25b81238a623b22086c3751d79041e67d80590b8a09a46c380ff073d003e00180eb1d9a032c08385310a6a3b24705810d001e33ec01e8eff1c9a3ec42f091811c6a0dc434a820d042616fc79b400f821a3b24001805901ca033408281031d7e39340e2800f05723af411b836f053d04360b391b702ce000c67d816b1b8a048c3ea41079d8a031c06780cd021a39342468ebf057a041c6c3810319f600e403280950006016407285310a6a3b2470581d1001e1d9c87a816b0fea24e46e2924d045a048c3dd8eca821b3b1402c80e5038e043467d81051d7e0af429885351d92382c0078167236d0436075803d1d99041e0758ecd01f603f467d8e4d007b14c41158ec8804f03ec6c380e50151000e001810d1d9208bc6c3803d029a3b1c0758ecd0956040c72681051d7e01640138ed30aea203c3559069020d009e03580eb1d9a12dc255833f1d8a016407280271a1a17341ef84ea867f040c72681051d7e025402c80eb1d9a039415e81c70eb9009e0758ecd095612dc03580590ae2009c71a85870ef23b2a013c04501d63b3425581031c9a041475f903d057a009c762414d807a000c23c80530a660fda01ec22f1b0e03ac766810d1d9212dc0018059019e032c06680c719f60cfc72685e1091a3afc1a6814d007a0bc4763847706ee3b2c03985cb0ae21de21bdc37b0ea90bc60758ecd01ca0bc41efc81106f7416c2f4403d9d7e39f401e90b91b390dde1f98f08869b000c1178d8701d63b342518ecb09564a64763433f99f603ac1158ecc863b38d499e8eca845f03ac7668003021a3b2407d8cfb01fa3934115c53505aa382a0f5d02b0bd10436298800381d63b3406780cb019a3b3c25c80030ba2393408183e9021233ec6c38ebf01323b24086814d08d614dc29686ac829b01640758ecd01ca4b5c11a410d8006026476480cb019a033c0758ecd1d9e174472683e91b0e128c9748eca8133032c06680cf01d63b3476785d11c9a0fa46c3810d1d96053406580cd019e03ac76685d11c9a0fa46c381091d7e026406580cd019e03ac76685d11c9a0fa46c3810319f612e402c80e528ce2212086c0eb1d9a174472681091d7e032c06680cf07d2361c0818cfb00b20434a2b87bc821b033404cc2ad0552130473e400381d63b3476784b900b2000c76480991b0e04347268103021233ec75f8039022e3b2c25180f50a2a0b947954117820633ec01c81091d7e045c0758ecd09720164072814d09d63cac407893920d222141548238829b03ac76680cf09564fc4763410d812a01ac0758ecd00b2053408b80eb1d9a12e402c812719f6041475f82b91d7a0434408880f20b641a40f5924d1d9507ae0758ecd019a06b46ce92531cf906b62558f0507e63b1a093c1c901d63b3425c805901ca033c0938811106213ac25184ab1d963b1c641937a824f01d40f6805901d63b3482d90710b8a059c18d816f1b8a047c2f481258faa3b1a08bced3022e3afc0848e4d00d601640758ecd024a393c408880d024e20b433f81ea824f016482d87b8824b393404a80eb1d9a01640a64117812a01ac0758ecd0972016407280cf01960b8c15f83b5029a2044407880d1c9a41c4834884300f21e5c081803d03a63b1471a8cfb01ea382c01c85c51d96049c054816709560594763833f18a608bc3dd409980063b2476781171d9e3b2c1f580fd1c9a072407f8ebf00d603ac76684b900b203940928ebd063a0262092cecb01fe03ec0758ecd019a0494929803d99f624e401e8e7c824b0fac0758ecd097201649dc411781d63b3425c805901ca13c407e8e4d00d603ac76684b900b22044406905b022e3504003411781fe3afc15c8da71d79000e7678003022e3b2c1fc81251b0e03fc0d641259d9e000c08b8ecb07f2049467d8105035b06b475f4125822e3b2c1158ebf02120492115c3f9035b0afc7828ed2824b045c76580bf01d63b3425c8c8500ea01640d6411781d63b3425c8059022e204440790710fd21ff483481251d7e03fc08481051b0e33ec0d6c5410b89049602c80eb1d9a0af415f82b91d8a3b4c75e81ad1b0e128c6ce8e7d045631dc763839700be08d467d8103024a14247264125819e031c1f88463006a11047da8627024908d631785c2835b3af40758ecd01f633ec0d68ed109a63f0473e41ad9da601640758ecd0c820e5c763803f094208d41f3861b08320a042e3411780b203ac76680e509d6128c6c380ff29b23afa001c0eb1d9a3b3c25c80c51b0e03ec07e810d19f639340758ecd00b203942a0806510222034838800700060202086c05901d63b3407284f0818b03ac7668ecf0972016407280950a72382c03381d3018903d667d803900ca3afc04a80eb1d9a12e402c80e5019a128c28a84eb1e560aa440689391d7a1e5c03c92fb1c6a0dcc76240c590860314406857109d6128c08b4059888603ac76680cf01ea0164768845708a233ec763810501f6040c1f885311d7e361c72684410a7214b476785d10392382c03381ad057a0afc15c8ec51da63af4905836f0219) (ReplayFast.packedGroup 6 0x23c8f08ec5086e0754163805f108610ec96d408f8dea000c72681d902ce00041668493264213540de808f07aa3a2c1b9913d1049023e488829e810733ec01c84df07e60fc47658ec90952507202cc0071d8e059c02840558002059c0038ec70402137c02a8e0b00b2016e29c84a880b3361c0008167000e3b1c1008cfb00723afc1238e7d12721e6c85c94dc80ab361c0008167000e3b1c1008cfb00723afc0b58dc500ba0154768839f08ae53743a390690f360e9473e90c51d79015629384770835014608f87d4806303b4a3380a8800f059c00080070886114c0498cfa800f361c25580031c9a001c02891e1006101460018e4d004e12ac076946718ed00c6762809f014250d471a8ebd06ca2522003c00719f63afc6c3805120e208d482d84ab0062259c2f4846b1d9101462558755102222146ce8575055239f411c8ed280633afc67d84ab012a416c83885c3046a24e40288dc5006217a4764853900ca382c02a83411da61184287853704fd01560e983ec806337140328031023e04847058e3503960d0476984610bd23b22028c16b1c1617a401ac5391d91001e6c3803500a239f402a8ed10bf2001c02c846d1d91001e0b3800680b312ac02283e5083207ac3f2405582ce00049c9403582ce00d2013c4bb09723b4c2f88ece8007059c000800319f6009c7058169226a371201ac0012059009e0018cfb02ce009c76880351d9a000418b8ec70a72120c7dd82991d924e1473e8ebf1b0e0ab41ad4035804e3b440018cfb02ce1cd2013c167000633ec013920d1d99009e29c91b70a6a3b247638ecf088e23142f4400fa2b6361a003c0010125000e0f68075063614e403a81ed0b4e05bc6e2831b02ce00d400181e501ba3b3c0e4811f01de1f5403a89031d8e3b1471a863f1d920194297853b000e361c8f7800e800700d403a81ed0b4e18fc764800302de371418d811f01de059c000847b0dea14bc0138d87013a01543f5948f0faa15342a78ec7120600fc8e487f50e9e020c13f808e804f38d431f8ec91d9e07240778039023e025c03280010faa010c76391c904661fb482d80271d9500d603a81ed0b4e18fc76781c902de371418d80ef02ce06cc6c38ec9023e00e401a8ecb0faa010c763924d094e4eb201ac09503be047c03280010faa010c76391c90fda416c013d06920c231dc15b87d31d99000e03a81ed0b4e05bc6e2831b023e059c0018d87006a0cdc02185391d9218fc76781c901de009a021c11f0faa01d429c8902806b000c6c3807503da169c76781c902de371418d811f01de059c8c285391d9218fc2928027824a001e762809500ca009c8e4400380ea07b42d38ecf039205bc6e2831b023e03bc032800303ca077c71a85390c7e3b2404b8ec500aa02740078237006a0f8c003842d004f416c83082bd05963afc34d8ed2801f3b2475e8f072a0e004c82d842d000f12a45eb89028007015404e85a70636047c0b3847b066e0c1c18484370a723b140d9814507c63b2431f8e350a4e025c481842d20b6541c8308ebd05964f1c76940018002361c07f8ebf001e3b3c0138e4d01d63b342e884b900b2000c82f878e800700046c3810701fe3afc07d800f1d9e009c72681c901d63b342e8800301ca032c19281fd078e059c762833708f500060078ecf004e39340e480eb1d9a174425c805901ca025402d84eb101e203440990690f1a0c940fe80a902ce00040218039000e39f467d91431d7e0b9c056405b81d63b3425581611d8d009e0078ecf0006033c06580cd07d204246c38ebf00b6371404c877f01560aa40138ebd1c6a073c11b829f022a465a055c0990eaa032c06680cf07d2361c0818cfb017e03ac76692110f7a3b1c9bd8eca8133016c6e280cb019a033c1f48d87020633ec0078ecf00b2416c83885c502d6382c29c8ec90132493408b405b801e3b3c00181af1c6a073c02d80ab045a092a055c0cb019a033c1f48d87012a040c67d803902123afc0758ecd001e3b3c25c805901ca24e473e85c309b60ab43a382bf20d23b4c3de80ab035a3b2a02dc1091d7e032c06680cf07d2361c0818cfb00b203ac766805b00ba24e473e8ec70b860ab485c9210817f15c40758ecd001e3b3c25c805901ca03f46c381051c9a040c0848cfb1d7e02fc04c8ec901ea14e47058129269e048c71a41298072019404a877f206641c43ab91390b860b94053412382123afc0818cfb00b2009c0d7889902d6371207ac00f01323b2476781d3018b14e470540bf820a3934084810301fa361c0078ecf024602fc06280f51d92045e08b8eca824703940758ecd00b2003c76784b90b4a20cc40984f0820b03f46c380eb1d9a003c76784b90006016407280cb03da17440e481051d8a048c70581271d8e16944188837208e1e3c65f81fd1b8a043418d41278956492c63b4105801e3b3c0e480eb1d9a17440f680fd1b0e039409481fd064a0f1c75f810519f60c6c29c81271d9104a60078ecf01d63b3402c851c81fb03ac766800f1d9e12e400180e5019603fc07e8ebf1c9a17440e4810702463b141e383250f0e20b42d241238252072419b81650b4a059c41b878f03f9041e0758ecd001e3b3c07e8e4d0ba203fc75f80fb19f6016407280cf1c160c6c164878b0f0e1e3c8388693102e1a1c0838ec9076a3b1c8fc861d1da5043623c818b1321))) (q (ReplayFast.packedGroup 6 0x1d1c3a590690f1a4b84276831c804b00242ad8024805333ec001800120e217140438d8700ae34a2012cecd000200940148003007e3b1ca0c874b0f1a393407b8e511b0e06cc71a81c303fa174401e8ece807f393401f80511c1500fe004845f1d9211e416a8cfa804b3b340048443004a3b1c23c845f1d9a33ec0798ec9000606d40d78d871c6a17143a287470ef641a49708ecb0faa01440888e0b03961a4c0ce93371d9d0096012818519f5009600180248013000c00080991d8e176c67d803f1c9a00247668025a8321d14815903b0bd23b2429c808f1c150026012803f1c9a061c04c8ec70002176c67d80a70006025c76480090e8a40ac8e484b309f900260018008812f176c9db89b50cba1aa449c8ffb24050096012803f1c9a061c00085db19f6029c04c8ec708aa025c4818ed11d9a19748dc9202807f00042ed8cfb01323b1c001803f1d9a032c7288d86819707b400081b312ad00fe0f68001034e33ec077895701323b1c0d38cfb007e000c0d98d87015602a43aa907121a602fe3518ed0815700042538c9f0cae1f4c76540a781323b1c01280030ade3e5c0c581771c9a33ec70580ef007e02ac04087450e9e40ec40b9181014e38d476681b30d4e361c056cebf011a2262055c0250ade062c04c8ec70002025c48191b51d99029e01e8e4f1d9d0266012841a811f46040d78e34804b15340124029a26a33ea012c0291d9a00942a8808e804b15440148ecd0a4e3b1c04b8517000600044f0910d19f600fca0c87450e8e40ec3f38025082e3b2400980730a62279429c8ecf0b4641bc7054097800211142298ec9002a33ea047c5271d8e000c2558d87270a33ec22989c28053000c0008527005215348da84fd16f63b3c93681a7120615442c7853c80bf49347644029800213242a684fc801317140da8d86800f0fac25e93b90b89000e0048d87005233ec01c80e700ca02540038ecd000639340b3805f0d3a1aa47698ebf057e023405387510eb21efc17a83c5209e0e0c0e094791d9d017e0018e4d000e3b340148cfb1da2017c22785111d91017e02f80031c9a001c76685e5011e14447698ed1124a00246c3802919f6039c0328095000e3b340018e4d02ce18e42568a45073e478476281831d9e0e0c17c83bc811f001c76680031c9a133c890405f8012361c0148cfb0072001c76680031c9a0004221847d08ca11c4768892509e6017c35080611d7e0e7c76282bd1dca023615682471cf9017e0038ecd1d8e3b2476884430012361c0148cfb0072039c769849f0fda1fd4834874f0152170c25389ed1d963fec9a64029800e3b340b3920c8033061472640098012000c72681b51b8a001c7668001229633ec01d85111d92006427e84c9099e1a8c3538ecb1da63b4475f86050a8900660018e4d036a37148a58cfb02d6382c0038ecd07f614d4767851103b2027423e8ed10032055c1ea91d51da61ca42568f651d8a34a48954019800e3b340018e4d036a37148a58cfb0a223b242388ec707ca11f4768844302d6382c29a863f036238d402f81d90076025c08a809d1d7e0e7c078834721ea4f7415b86d5095900260018e4d000e1794766400780123b2425b806b000e137c0018e4d036a06c46e28e35022a006467d84a901e605ac70581d90052017c02c8ec707ca14d4767808d1d8a10b404b87ed20b61df48308f87033a0adc769857707d21354765408d82ce00ec745853b0a5e08c47f7893880bf073c29a8ece80b300049624029800e00040148055a58a3b1a014c007000639340d88e35036a371400c8cfb0bc23b3c2e6803b0012137c2548ec90052015476585770d5d01560018e4d000e006467d80f3036a37140d88e35022a002476484b700d637a41148ebd12723c1c8f08ec4805303cc25b8158803340e40034009800e059c8ad80070006393400481b51b89002667d816b0189001e0038ec70052382c02f8cfb02d63714293800907e2117c87c4009800e3b1c014805f19f6382c0b58dc50a4e000c726800903ae38d40ee8ecf1b0e137c76484a900b23b2c1f9801908ee43e200ccd870006393400481dd1d9e00a470581db1d8a015403380ed012a3b4434d801880bf001c76381670002080202cc4a31045006676984ad030500260038ec700aa00a470580671b0e03b40018e4d02ce46dc67d816b1b8a01748f08ec50032087c0d785e11c6a3b3c08c84b900123c1c7658ebd07e60b3427382a28033000c726805523c249fc02a80031c9a00a47058167000e3b1c8db8cfb02d637148f08ec503a2019c6c380ed035e38d408c80191d9e12e47838ebd059a1b0a00cc0ed012a00042988ec9096e3c1c75e82cd003204c47698ecb05961e4c97040298a72361c0018e4d03b2059c02c91831b8a010402a81650052009c00e80ed09be0004764806b00be3b2ca0e8443011a12a202fc0031c9a07640b38c6f1c6a0594088802f0002017c7628f071d7a0b34131829e80bf07640b2802905a20f5421385730dda0a9202cc055000639348f0805f1b0e001c763805500b23714020830b000639340ec8167072a0c2429c8ed1124a0004764844b283a3b2c2d487bb00a634a467d8edb095a0b4c26a905c80bf361c0038ec700aa01646e2804101da025426f80031c9a059c000831719f6019429c852f0a6a3b242548ecf0c7e507476580a307e6) (q (ReplayFast.packedGroup 6 0x2843508ed305963b140f288931d9232d40c08d870532129c7688c8b2472127a02cc001057a0ae415f8ec51d7a3b4c0509158808b00d476380091b8a004c65f804519f6016c6c38def00123714089800f1d9612fc001844308d2016476440459f621d2c05a80351d8e000c86980199da21aa434e8018806b004c0e481ed001237140018045088600d47058113197e1dbc8238fb10ed21e2c3a5805f016a0b240fd85cd1f1633ec0cb803b00fe04ec17485171d7e15bc35493b680bf004c01a8e0b0012371408980450886003c76584bf0392026c001901d116a03bc75f928b19f500d60228f8b19f602fc2278034808b011471a809f00f2077c02f94c519f5017e0078ecb002600246e280030002019401d80ef01021d14815819f056e038c265805e80f300246e280031c163e2c67d803b01de02043a18744808b004c0078ecb001237142bb82b5249233ec3bf8f85208e060402b401597ae3b32009cecf0a62005400980790062011425440799d9e0054030c0011c3d01166f78d868027004c767402581d203bc2038d86802714c4764800f1d9600240098dc4802b14c4764800f1d9600246e28443002714d492680451c15003e00a8ecd001e39340098ec70012371401285310a6a3b2470584b7088a4724022cfb3197d00960078e4d002a3b3407b80031d9e07242e881fd008a1e1a00ac00f1c9a13249608014801f00246e280131d8e012400180251b0e003c2648511071e3b24221847f08fa01ac67d8ed100c20adc34c8ed31eca12b424f84c5084a3b040598cfb0006416c3fa90610e9e03c40428ebf23aa27b2030c00f09920e3c22185111d92004c76380a300123714001800102621ad482e8ecf0c7e38d4705811500b1003e0078ecc804f03747668cfb01e6019400080611d8a074480f80270926541c75e406185be109c355400f80263b1c00180450e8a506467d8191001d01160098ec7205640ec2f480451d91003e0078025804a0184018402599f6039c05280091b8a004c7638049000600c42f280791d92240c1f28025062a02ac3a2847d20563b442188699095901e6288803080c30644906405988121ddc3fa91c8802701640098d8680bb01647634053a1fa0202022c531007a3b3a020c37b18ed00c676680ed00123714020804500a63b240188ec71f3246dc0098e4d03023b2c70584a3197e48ac0544031896e00c2029c0091b8a0104001846d0a6214e47678e0b007a044c3b790690ed231dc09d8ec70a2e014c8b240318956111401840459d9a00246e28041000633ec7288ec7008a009425180131d950116766800319f6394476380ed095201742988ecb1d9e4b843aa9047007b00246e280030a720112009c3f30146000c000809500f2110c22f847908e211dc7648cfb0c963b3476880f30b8a12dc3a2902b085a10cc00984ad0116135470585351d9e00f4726806120b901e602e80791d9a132400a838f1c9901e603c8cfb010e15448db407981da020c76484b70012371402083f300063bfc04090330e8a40ac21680130116382c29a8ecf007a393403c8e35039e4de42b88c3e807b174401e407987e63b2404180ed000600246e28041010212dc3a2902b085a004c0458e0b03be14d4767806b012a028c000817d011a1354071806180c20adc03c8ec4811b3b2425b80030012371402080ed01021d1403580951da6023476282cb00f1023600180091b8a010407680810e9e205c83891e11d7e0ed477c80730b462792045c0031dfe3ec48c084091c6a1344767408787e6014c20e408387e6137c22184a900a613a48db405d87e64b6202dc0091b8a044c0208003197e1dbc3b4813880af32fc70540159d9213240008083002a33ec23f8e2309fa3b3c02d91771b0d00560418ec901de015c3a2874b20561e3426480030002021c763808b09fa11f4768849f1da61a84289805d1d7e1f4c89680148117000c2e685df03fa072476740878992000c00083f308e2134427e8ecf0b9a259202bc0ef0012371401d80751d92000c03f80811206113c1f98ed11e12015a041c1ed001206e202ec00305a60b7c75f912d1d89016e2e6805b0bca393202dc095098601ac0048dc5000600040e480e9204207f415b878b0fa6411c0ef8c9b1c1501169318e0a808711b40c88092807f506487484b4802b078476240098012361c00091548013002400a8ec7007e38d409085570fa900f607380030b8a00f43a5946b1d9d00fe0f4803f19f600e400a8ec700ba002400181af1c6a010c705882b0bca3b34041805b004a128c24e8eca8087000c0e580430bc63b3c8c0876f0efa4d3c2b88577092e3b2a021c1190396000c89b8ecd19f6039c3a892e11d960fcc954403f802a043476340199da60afc75f4015802a039c074801919f5005600485cd000200fc7058043034e00542ed8ecd1d92110c25b8126808701142e6800319f6394476685e51c9a071416487890f1641c48698ed10d52023201fc0090b9a000c00081770a6a3b3c0458cfb1ca23b342f28e4d039207f43c5907100861712012c5c501ce47b2004c0250012110c00180871b0e00fc24086a9015a33ea01fced1004a021c6c3803f1d8e0024221800308ca3b241f281a719f6171444c874520564ad476986a1011b023475f4087a366009202bc6a9127100fe0048471004900f607b80030b8a) (ReplayFast.packedGroup 6 0x199c4d74035895e121c90f859f22490096014803c80331bdc01289cf006a006401d89d4806b1bdc35d8025139e10bc01a40598b02084201ec9c5007a272410880d90ac2271a01ec6e30b7216bc06b803d10020df40d14029805215644e14029935e194c01489c4807b04ac37781f3042227244e6803d0ac2271c06c89c4804f173410886ef0da21c1c0f880590cea36247f0802713820e044dd8db1135d01664e589bf0bda1b4402c834f0b36271202cc293137500f64e9801913aa00944e7803b8d121aec379806d229a009c17082108033274c01289cf0dae00fc00c865f1386104c01e402593a600ec0128035806a2752012c6d9004900ee4e982110bda1aec649888110be00d44ea8d890cea19bc14892a5137e21544dd403593a61b5c01d89ba806315644e9402980ba00a44d789cd27ce26f4018805b082215944e1403187423f8433a93e7137a271c20a805900c100a600b805d137e2734014805f138e26ec20a80310c0219d4423885d00f100a602e89bf139a270c2088601108e21740328035137600a433a807990aa0842032c54f00b9018601a89ce80bf159402ec08913a5016e1d08fe10cea016434489ce80b306844d18de280af0a4c15740559a163b9c1408e8880a729d450140518f0a2d52026c17700a101263588b94808f0cf419440459f8a0592021d14b028d00fe108806d12fd00f601689c68077084460f89ae802b00544df4035939a1a240184029939e1b8c01489c7204e27243848559061e270a018c9c7135e10e42ac902713862724209865322dd00a64e382670b2a02f44e44027938a0fd42cd80bd1395009603686f91102217c10885ed043226ec012867105220a4c7cf89be804b0844036897f0df222043839111094a271200cc06d0dee0d841238eab002f10e44e6401593964fac4e382670e1621a441d89c5002e270c133870b27d621a4440855913a600547b180631379005e207939106760bcc7bf84ff090e167c2c489c8802b426c4e9401391ca34aa007cd330a3e39a2004c6e90929001e1c2863c80070a148c340018002110c00a8cfb000e003c765800308ca117c7668ec701e650643a78817250900060048ecf00023b1c00a8cfb000e004c7268003007a3ec43a59419003100262988006800300246e2801519f6019400380131c9a003c765809b0006000400b83971da6009476680f30a6214e47678e0b007a044c0e9904725a63e1c15b82bf1d8a476475f40258d46005e00380131c9a005c00cc5111d99005e00380c50006005467d8ed108ae00246e2803b01e602043a2903b20e2137c492800707e2004c7268001193646040e98e351d9e135c62180270f5d005600380131c9a000402140078026393400a8017000e05e49064007802e33ec0038ec9089e02fa003c0091b8a00ec0078ecb1d920fac0098e4d0006001c05b8d870ed206c471a81150271005e00b80131c9a00c46c381b1088612a439e92ba802f004c72680311b0e3b3400a801901e6005a00cc00f1d963b2492687f50e9e004c72680311b0e00540048dc5000630a400bd15719f50056764800f1d96382c00a802500321dbc9268443002e00042bc8e7d0012371408980091b8a011c3b48003027100660078ecb1d92382c00a8025249a110c1f584bd002e00246e2811300d6026c001800102a210248c0941b06263b3c71a8ec50af239f4023801909221ffc3998221044a3f2c75e40198002027c1d9800f003100960048dc50226003c76583eb097a000c00087ed0fe21ff47d8849102a210248c0941b06263b3c71a8ec5013e0ecc00cc71f11e9005e7058ec9001e3b2c0048dc5000633ec01d80170052493200bc0091b8a33ec01d80151c16044c0078ecb1d920fac25e806b0136000c22184a9089e3b4434e8ed300c23b3c0e98409002e1dbc3bb82210ffa1fd4248843511ea19e480e80f128523afa00ac0091b8a382c0078ecb1d9212f400180251d9a005476384a71b0e006467d890300924724014c7f10fea3ec43a787d7193500660098e4d009a3e8200ace0b004a3b3476480131c9a00546c380191f3233ea00cc0e700123714089800f1d9612f40098e4d0136000c00084710bca2dec767800703a6113c00c901c802b0054012c00f1d96000425184a100aa361a009c0250062361c02e8029004a00c46c380131d9a17440078ecb000600fc20340298026009476685d1001e3b2c00180351d9200a4763803f08da33ea01ac443006a00a47634035801e3b2c1f58013004a3b342e880f7097e1284275881120b61fca014c443004a004c76685d101ee0724001847908ee00a44654025802607240078ecb0012371400180351d8e01240228025088611fc2328cfb1d9203bc04090710475009601a8ec70026003c76580091b8a00946c384a719161d54834904700b200f47644025808a00d400981c9001e3b2c0048dc500a63b24012823b00b6411c02b890280a701140078ecb002612fc0e4809b0a7200f47058fb100ce014c89c405b808a004c0e4800f1d960094a2a823a80b301140078ecb002612fc0e4809b00d600943af4057996a015a029c0ef080d011605a80091b8a00d47638049001e3b2c00180451c16016467d85391d92240c0294059808a382c02c8ebf00b63af416286a11da5016e0228e0b00b23afc15b80351d8e003c76580091b8a)))) (q (q (ReplayFast.packedGroup 6 0x4a61e58c8103da1c4a093c313078a086202dc6e3029e2f2c02d868f1fb5049619080348247103c02a40bf83e223642a9854b017d048673f896b19a104665468a1b15ba2c1c1448b5a822f06244c841159b6601aa07bc32100d503b6368870c81cf0c9c6984073803e00842fb406b967601cc035854f163a106c02a8411048e138475087011d66194c507408b87de0152039c55900d701ac5a08b4301fe152c039406b822a2d0410c8b410e1e03cc440887f1106217c7b3806b1676022c57380f7060e4abc339802d1679022e5a0808b167601ac07988811092018c4c48e0510be4f1441384a5022d022e5a0808b157501ae0358b410e1e311455a80f480d719b408a8afb15022d0462f802d01e6222c3f0887f1ece221c42b88810f96018c18986d70166158c5738b3d002a3cd43a690b1000e333433e908903ea1e9c0e482e7070a256c1b686bd060a0c0c0ce8783206620d407380ed0d0201ac3094117955608fc527408b81e6220442484e1011504560448b40822310442af805481f3104c02a40f191161f8444087cb188242c4a41895a8183156402a4073950202cc59d4071847e0a3a02bc38522c10156588837d00aa2bd453d821114122c4411f807315c2015c58c405584220154038836300e62c4435c8a090bda2c6453d8acb01e21b7c06183010f9a1f3c42587c50f6617f409f831e80e32c441be8ae080ab01c49f3835119e21ba455686970d4a1a8c504824716220f841ec857d13520e8c1278ead0f823a9c49c805501f20ca462583350d8e46ac75080c11d4a4ba4a61805d071501c658b807100da2c4435d80f31102212410889890a96037a038cb170d7603cc44086cf00e21fec434410d8a9603fa085ce9d28b633da07fc0ff0d750426105886881ff1b3c07f826701e622040f88869020f058c059820a81ff1aec079888106421b3c1b3897928862544434406f8dc601bca0f85e103e1035e0c8940280df01bc2ac853100ca01cc083940301fe035c0b841078ab201cc03780650a620d542b38191090901be9d1898302e63d641e993d5135201bc341866a80df4e8c7ac83d327aa1a7408486e3019e1254037854f0836041c1f741098f8e0f4c5564107812a14c42208983285903264b480c90f523642082cdf9007b00f46a740ff8a9e106a07ec1bb26ba06fa05cc0b90375031622c80c481f70ea4348921a81ef1b3c79c887481eb03cc44080630d9e21a42008709168503ce03186fe81a3034420640f196320e345704069921a01a2077c90d0e6103b6486913881d724343af40e9921a4242073c90d20f5039661e8aaf05262eda06fc26508220d2204ac6e30129037632e93d50dc63bb43e3868902be501206cc17b1dd9035e38083ee81a3104c35b82fc81971b8c43b40c992d20a5c1558e92818b341c6a3860d1aa902fe414807706fa313c4d28c370baa31846468fd9103e066440484b1014a06ec10a82070e8215ec1be8c4f186e31845888501084102f636991c4816f01b437f40b58aba0052059c0b7016602f401a80b51876166c05f8881064607c45e240bf9ec607dc37f40b5805a02d205ec0b7016a02cc594811d0822153443140b7811202f403180b70dae1c140e69372817b02dc0e680b703e22b7c56486cf0e0a224405b86d7016a0dac1c6803510ca2bea05bc0b503e202dc03186f70c9e15340a440b78dae1c149b981f1006a166c1768ae2816b1aec0318267016600d42008252816701b401a86ff1102222c42487cb10be1f8405a82670b3602dc01681f115c62c8c4d383c90aa22b3400a8c2126c20e049bb8675016502de04481cc816b426c38382108167084414a808a815302a41d640ad87121102055c5830ca902a610283dc814f42f41f040a3a37a4b7204dc6d1142502660648519050209ec6dc40978d06413a04ac39b2aa1023e04780951c960a0c72a409584f209d472e408f9c8238fc13e8e48811b10442db408b842201b47024087a8821262042c43d288d00c633280308107060406840818d820cca03fc59712a9016e06f805a80df156403940658216063a030c59523fd017e2fa830c80bb1bd4304405b81c201ba024c0c704a100f60b58e2e807710fc6754035842200ec5a381f115d200d45a28a83142200f45a5865d0dca1c0c1a88afd05d610a43298048806b00f45a5803515a608440f88a1115062ba401e8b4b0ab22c3c02d8b4d01861f3442585031689016e108803b168e07c45088a8315d20a4c01e8b4b0cba1b940bf8b45284e091c3298e9080931564587403b84222d1401d81f115d100ee54182930bde00f45a58a11284e191c6c1814b0b8e211c57e86750cee1f0c4298b4d00763624569403d80922d1c01e8b4480931aec0318b4515062844a138049085e1f1c57e83af05d62ba406d8210809328445418b45169a1b5c30b403da84e422201dc6112756119a01ac54f165900c673a8e710892338a014c3450b75009e0248a8e804b17b42db4019848a220200ac031139a00644e98029004a272c01389bd138a166c4e086d10422005438385ed0aca22444e182450f9210443ed81f10b6e26ec1e489be806300c44ea401583e20052018c9cd0032274c018854f138d00c64e6801913a627142aa89cd006200d44e14031803200c201ac9cb006a1d944e4403589ca10542ce87050da200d44dd88071096) (q (ReplayFast.packedGroup 6 0x4dc00b851704ce006c01a864101a21b4c5758a13150a1c2c38680b4802f018c086802b026e07c400b8135074e36241b481270d3e02a2031c02b0cc6004409b8063026a006c1a5806f00e60e040a082470c821b0c57f89a7108e214442e87b5140e2b7c53c82110526048442a80db1d120acc17f82e30656029412e80950c1a0192039c06306962bfc031801b06964ddc33a806f0056050432089a7108e217456f807914f101be0088b0080c704dc0f8801680bb104402a405b8e02398a018c03100a900ae02d803b0036005c377813719e21c0c1a9840304ce00ac0358709002200d4108801500c60174060406394262a143868afe80bb1c2402e850102c219149d3405d95f229fc0768a0c80b7153c01dc0070022052c015806b026e05240a78593059e191c05f402b8b7e006c00b931124ea056c974805c803704dc0f840178056006c37180110ab2163c031807b015a00ec295872324c209541dc86830e360154380869d2726005c1f7403b80361b8c015871b00361b8c015806300f6152402d80110ab2015409b870100de0fbc048801f003a00ea037c24707061cd42a186370286005202dc01b0ab2016c20d40638aba006a02dc54f003500ee03980628057006c2a7802a802f091c02a829b021e369400b803a805705cc04b801b00de0f741d5802b01f6021c380805b01c61b8c1aa8011011a02e204bc1730721023605784751f9e4e2c097402b803600ac93a408780de0f82015c6e30c1e021a014c5bf00d5006e0928149000e00440a585eb026e00d405f81090b36191c12c40118d121f1c00883a101ba001c0a4801b0c82409c108806b0bda3814423885d024a0514718401b8d121f1c00883a71dda1bac0af940d215d0046046868900520044355865d024d0046014802b0036093449280d5018e0274050809f011a04dc27e865f002203d42b6809712ad01967468d8105523a62014c08d0dd61f1c06c8689048e01945568149019600a432f83b105b60b5c9e18e890422034c14980f0819701945568247011a052474986891d5a001c3e380d91dda180c09b870f019601d46f78d7f01fa1aac75382110c8212ec0a386851c0a1f6442887a3051623740808191254d040672181c51c0e37bc1618175037d03f632b912e819701545568149000e091c04687c71dda1a2409b80cb16f6195c08080fd1d56194c06986c3019103f637580bf12721864312852b280d032e02a8aad0d563a9c01d81470c4a24e2032c0650cba0d840c9824700ca19741ac87c70292197c195832d06c2032c6f78117037d032e046865d0626197c2a880bb80aa106c09d8e091d2e3a04677888f1c89019604687c701b23bb434481370d5602ec06e8b7b00ca0d6408083af204e03f205dc0bb01960d62046c08d0ab2023432f87c70d1204741d382fb076e51849ec85ce823b023432f82110d121f1c77682d104ee5184a4085f50542091c0a49489079d0236344902702c6015417187c70702036409b806b0e12163c1c980dd042205240948007243a17b4046811c82c7037409341618b2a26320acc555016504de2aa80070aa6084402a8321227a27d42a5806b0cea052c322813b026e04920abc4e500a904767c1811c800f001c5a94151800e1e42072c00701c9009e0038026829f001c5a5414d800e0a720a5c00716b105260038338828f001c5244145800e309209fc007285501de00380768277001c2a34139800e1e72098c007123d04ae0038c7e8253001c62c4127800e24ca092c007164d04760038bda8223001c618410d800e2c12084c00715e1041e0038b3481ff001c53940f7800e2b1a07ac00711fd03ce0038b6081e3001c51940eb800e2952074c0071515034e0038a00817f001c50c40bd800e289a05bc64500a902ce00380be81130dcc9024085900201aa036c3070d99018e18886cc807f487c035400780c6152c35d80f3110200fc003828d0d9e21a4036859d164101b60038b2e80c71aec0f8808901e6220401a803f000e0a3436788690b3630e410182ed17b100fe01f810d006900fe2e681f10d7603cc44080070d9e083c08440078112001a016c48700331624035400780da00b40038019007e018a036c6bb01e6220c01686cf00da1c2c04282450fde0494035408581fe29f42a580b280db1aec0798883005a03d457186cf00c61fbc07b406381ea02cc0838ae9048a2a4a01fc0b3151a0bb401a402d910202da003c10d000d006607a86bb01662a7c07985b500322a72003c0070aa200b400a806d007e2bdc0318b0080db2ca45ad80638222047201fc0630abe1b5c02a8411007d018e07a8a7d121e2b8c59183851926190c844811d010a1d340948c8110f2090411e81ef03ea13dc26386770cfe015407880eb08160c14077400781ea001c57b8ae316520e1403180550c9e04ac5054063870a13dc09480630ca2190c0698acc800f01b436b800715f2105401f40078e0a001c3ee87e1110602f40798127159d01b659b84150b3a01b411340078d76018c00384010b3a29fa003c0f500c603cc200888110fe16744248f6715ca244c1c28ccd2162001c3a68129098e0bbc17381c909ee03a402a88350ee61afc34040f583e21b3c46c806b00da08640798881110621242a580f50fde306c5548e7f149903d628b80ff0ae2165407a412ba12e222c3f0944714f9) (ReplayFast.packedGroup 6 0x1bc2d0802c8007001c2ac86e7000619044928cf10e0600a4109820507ae00ac01f800f01c213342678549011a010c123832f142a02dc509402b800e157400186410ab200a4a0181ed0aaa00d400e82670022100c123841b00f648ec0284029800e000c3208cf10aba02d401e8029015602bc2448555006a156400e829b0146021c030853102a601fa014c6410d4e0f740038cf10ab215540088c9f0cae07c41e1400f800e15642aa91b48007001c05a855d0ab21b9c001807d001e084ca01802919e21c0c6a7803f1a2a038426584cf011a18e406284dd15ad00a600387010d463492007c007016a00f401480b1000e02d401e80290aba4ccc2ac800300fa155401a86e7003a33c438184e3026602bc24480b302360f4404c86a1001e13746aa8add159e1c440158d5300c6019416e40b3800e157400e80a2815f00744f8403d800e15742ac82c28007001c2ae85590586001c05a803d000600a405780b18e021aa41f040af800e157400e91b9016a156403f90f90a1501fe00e825e8053001c1df815d0e02353c0b68e2e8007001c01e813311b61b9c0f68213035e06d403f80af0e0202cc05c802900061c8413084d5016102e6003801d0df6155401a82672476286a059c0070e021a941ec40af800e084c2ae86e719e21c0c7178da31c7a280c68a83d71e7a3c3c18c819b1dc24b0c77e407f800e084c0f6801d141a155401a855d0dce02bc6788703007e34540708bcb00fe176450d40af800e084c0f688db003a28342aa80350d3a000c01f8a1b01c218cc03f403d800e236c05a8555006a1b9c01e87031b4a04b4109869d007e000c26584cd1436152470d80ad8b42011a01ec007016a1c04271803d01c2041401fc0070ab21554890403d800e02d438084e307a60814109835111b600745068555006a1b9c05d8bcb143600fc01e83bd0daa132c2a4808d008e010c2d08edd142900fe0f68df90c660ef43e9803e8033001c373859f0b42152494d8018813f156400340998c92001a046c00704e2428c36390ce80f73ae4679807b1d61021e012808700e63d2a043c06100ef01ec0438d42804b009404f808d015a34d2012c0251a7a01546a340739ea602a46a740619a72389c736816d0029010e00386c70ed6433a012c0a1014a3d12003c01d000d002e07c8504800f00940598061042e02e41238149000e002c0218fab0372452c65480bf00e6370435186a50bce423404c85851f92188c27c4073842e002c04a828709ee36ec03985e68087018410b80b9031a00548dc80430562154c123814900ee02bc67740b9848e02e4012c267004902e605f8061016605240058dbd000e154c8318557012a0a6c6df86a501b101860868107002202cc09c8fff021203cc1c280e9024a16746d880be80bb02c435980a51e5238dc2bb8f24807700ec68f80a51e3100ee02a80a11a4100be0178dd8805b122c0304027809201aa012c011000e052409f82110256009200ec54f000e15340138095005a034c05e8011042203fc075805d0292007405980f0804f091c2a8854b0a9e00b41ae854f002a009c2a681490076390ca0180d4815f01f405f403b8a9e052400382112506174c01a40278172153c003854d005a141c2a58657193e004406d80b300760f0c10886c316f613f43e984cf00321a8c0578669004e0b3a06dc0b90a96153464f8657002200b41e0854f0aa202cc00a865906be04c472f81431d3d02e62a8854f005a0d7406d4027804e02e40a8838d01e5036e753854f0291030e0088c3281833c7469280a91e4d00b62a78551002a00b405986f50a0e03042a680c3002a0524123899101ab035405f40c3800e045c0a4824710b602fc03e8cef0186339a06cce911d66030e02e80e48183149c016c54b006a153c05985070a5210142a680110272487407981250b36055c6c591251012167c2d0802d095d01e603c946900d502ee102834280ff011c035806300ca1e82030c12300c2496403f40b181823cba053c21b043900be65780a91bb5007640a80c2801700740ac8133042e06e400581e30b5500760058133042e06e403983e10a6a3eac846914b0022152c017801d034a02c4802831306a2029c2a98249029202ea039c9070a45002e10b85e70d4e085c2f381331f56459c00e800b09ea13ec0dc8907211a07841ce8073007d035603e8cea81a303447398e77013a337a068c0d1014a02b467140d199ba027c73a40cb9b363c041568ea6818f38640b48e6481833cc42bb8e388173053407b40af8b26165c088406d8dea01b2014c047005201aa02ac44500a902b622580548153112402a40a5889a0152050c45300a9027e22b8054813b113c02a407d80fa015204bc64d00a902563298054811b114402a4087888e015203dc45500a901e62b8849c80e715c47b5406b8b1601aa037c59100d501962de806a80c717040354049835201aa023c50d00d5006e00d839880770044024402b8b2a18d200dc2db008d005e00b93472419005e2ae8734802304dc01a803b00c615fc00d86d1002e00443858063005600ec331805500ca29fc2b38015143e29f2032c017002200ac32082eb0852084200dc6d1002e00443858063005600ec3318055141a159c00a8a1f1415004600b80630076004400d8ae50ace005457581f914ee2bb42398a0480c700ac01d866300aa))) (q (ReplayFast.packedGroup 6 0x63d58000805f039c000402d82160002015c0c100010096a2d800080470cc400040218162000200cc32b0001005e0328000800b00a40008193000a179404f80dc800b00040c98013002e001400c80010326091c00980d9262a005c08d81ed003a007e0088a1b0e0a026c13388690fb601fc6208a048033004c0f84017a2b6061405d81d70379001600e80010326004c06c93150d5618c404f841b000900360cc85c9009100260348000800b00040328025002d00060088013005a006400d809f000a00ac00485390a5a14c4040806d003e00bc011800506260034220802107c6024468f8cc11a4e32bc025806703a6044c0aa876f01de088c11280012656342a017cceb004604f200fcffb00461102004c2470056001406f809f00121a8c0454009800a006c9068009013e264401a815701260334048801f04da035c7b99385015e06dc53e80c9053e02244884019813e006403e801b0029006600280190d46037a00cc02f013e002405080310a623c7c29c8a1b003200d2018c09f005e14e400d9193016e00c400a402f80ea027c01780a9014a002401586a300ed00c603a801b013e0a6c6d2402f813e0074015825f1e3100ae04f80368047001407080db0195001604f801b000a008c009802b193e0592015c0230156018c3548005010600b49388013003a02fc29a85390022047c8de8fc5127200bc0188015143605bc01a94390109008e0028539000a020c0048c6f0a6a14bc01d804d0046002401d81b700d6136402e402383b200740224005805a027c00280130022008c04d8a1b0e0a091c015801d04ce097c4348ea11146509c02980bd1bfe0066056801880570044009841b00c207c42938015011a03542374023848e004c002802b004624e2015c27104de038432b8033235600aa002c01b000a013c7de803c800b0014020809f1ee501061238011241a00248ad91b7007a007c010826f27864ef40289393019e02e4220807300a63a8c02a8ea0807b4834048902d0906030a002c2470026001404f80d6800b0054906800922b646dc0db809d007a120c23680050146398473180411af500166ed800500823762051c03502d207e439580a2807b00548db803d04be38540b48e60813b46dc05381f10a5209cc04940738002095c160807306320a9c06282431c2d01de7908f19013a347a039cf1100aa3c4a00bc01700ee01ca00bcd391e9602747a14007802e001a001c0030231037e9da800681bb000c32c40db8006181a044c003011103660018f548107020c00340d5800619ea069c0030bfd032e1048006818f000c1ed40c588b6001a060c00305b102fe00183fa817b000c0a040bb80064a9a05cc0030b5902de001886c816b15a400340b3a61e001a058c353000d02be374800681571b9c00340a78aca001a051c003147102660018af8811b000c1dd408780062c0203fc003140d01ee0018afe80f3000c583406f80062b22034c00306ad0196380800680c71c0c00340618ace001a02dc25b15a901662b6800680a3198c00340438ad6001a01cc003012a2bfa004c0070ab2001c2ae8009006f007420d4009803a3c7400480a680531974003400d888200748dc40098006001c0148e65001200dc006812d1a4a01f40b3801d0aaa06bc8dc886d0072010c14d808b0a6214b4220861d1e6201ac6c685a11435010e9db80068073001c00e8555165a059c0068037025a0024692807d05363c7407c8a60806f007400680090a72106c060402980120034692816f02ba377402680288013001c0068d25001200e2006c0070ab2001c0b3915b1b3600347328991212a06540498f731bba3c7475380cd1e02031c45680830a7214d43aa83130dd23c9c798852f20b641d41f284c3086a06ac3018329000100360b3800d0026000c00394031eaa4a9c2d881db276a1984104400d800e000c081816722b606148769403232240b41008ddd1c323a9c00f80371e3a044c2b4848308da3d549538f331e4e09ac00683e500023c5429f827900d100e6001800702ce01d40288e6500263d5402c8d9b00722ab4138800100c23c04021805a80c3000c7eb405b9b363c0415d8753048e032a02cc00302ce06d43cc812c80a3001c03a816f02ba377402685390ab20302021c07527da0a0448b8ea68063001c01886410e02016c1ff80a91cc100fe0238026807b42549068093012237646ee80cf004201542208dda805b2ab400340278b3e1684013402b8882022a014c5390115006e2ae800680271554003400f812a4d6a001c0070aaa00d42ac800302ae00741338b211416084406f80950b01000e00380030aaa0074506800f04ce156450980f900b1000e0038011016a156403e80030a6a14e429780290e02197401e8d251a4e00ac34e8b55169e34ac388801300363472015c0070e02156400e802b0836347a015c0070ab2007406f4029800e004405a855900fa003c00185350a5e155401a855d19e2020c6378d5300522d542d0806a8053001c05a855900fa007420d80df1a79003e00380030a7202d42ae85590c8233c40418c6f001e01f404a8097169e18ec624800700222d5400e8b2f0a6a14bc2aa80350ab2106c5908079024601bc2d08d3a801f001c00e8641141a000c2ae8cf118de14d429c852f0aaa00d42ac80111436284c05b8a150c76312410880791416) (q (ReplayFast.packedGroup 4 0x445aa87050806005c3148019001a015c575400d86fe01b40cc84ff03ce011a003c01d0006034c0058b4f001200a4017801500222d545978017016618e40118019079a167c21588450fc23104575800d06f1000600d80090016000c5a78029000a004c296803501a6001c00082471005001e0148005000e00940ca86ab0c62023a005c037013e025c00b8603000600445aa86dd0062003c0108ad500b60e1c005400f803a000c0088b550b9a099c00b801501a607fc41f804715d62a1401380328017465424788a50d7a0bda001c01d013e00440158b3701f2002c00b8a8d0006003c010807d002900ae00e809f012a002c00b802b0042005403e803914fe2cc40168d828073027c0158021002a01f404a800b002e03e40078a870bd61b7401885fb002e211c4278f6710421c546468381070a045453b400f812a003c016c79f00e1002e04f8013012a00b40088f39003a099c0058a7e805b00741088029002e0bac11f824700720254016807d002a010c1339282807300740088f39002e02d402c8267006a03b400a4017813e01ec00e807f0072026406380f9048e175c0148087002e004403c4017803a17ac03f8039013203e40638601108e214c12380310c2201bc010801500fa005c1618cf6806f004c01a403385d61f7a018c6770421) (ReplayFast.packedGroup 2 0x13003a005c008800114361c14506809f142603e42018267006a006c00a81f926a23dfc01f801e8003027c01b80010036002c0018b4f0052001406980070012003406886a119ad00360128195011d002600e800b00062d3c00d8001000e1a340698b2f0b320024014802f00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41472 : (runProg 6 (evenMask 217) (s41472,get4 s41472 0) p41472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s41472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z783,(R (R Z5071 u84 84) u86 86),Z783,Z783⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u54 54),Z7197,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z982,(R (R (R Z5200 u26 26) u86 86) u90 90),Z982,Z982⟩,⟨Z1863,Z5957,Z1863,Z1863⟩,⟨(R Z2848 u56 56),Z7493,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4254 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5347 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3117 108),(R Z7692 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4546 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1553,(R (R Z5460 u102 102) u117 117),Z1553,Z1553⟩,⟨Z2320,Z6952,Z2320,Z2320⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5090 u84 84),Z811,Z811⟩,⟨(R Z1762 u114 114),(R Z5725 u102 102),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2647,Z7263,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5247 u86 86) u102 102),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1925,Z6726,Z1925,Z1925⟩,⟨(R u120 Z2914 120),(R Z7523 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4288 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2162 u44 44),(R Z6841 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3257,(R Z7746 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z628 78),Z4670,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1583,Z5509,Z1583,Z1583⟩,⟨Z2404,Z7017,Z2404,Z2404⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z5128 u84 84),Z883,Z883⟩,⟨Z1814,Z5761,Z1814,Z1814⟩,⟨Z2666,Z7400,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z315 7),Z3994,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5293 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6754 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7583,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4342,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1387,(R (R Z5395 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z6863,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z7797,Z3339,Z3339⟩⟩,⟨⟨Z705,(R (R Z4786 u26 26) u90 90),Z705,Z705⟩,⟨Z1604,(R Z5576 u114 114),Z1604,Z1604⟩,⟨(R u107 Z2440 107),Z7093,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3551⟩⟩,⟨⟨⟨Z87,Z3805,Z87,Z87⟩,⟨Z942,(R (R Z5172 u84 84) u114 114),Z942,Z942⟩,⟨Z1847,(R Z5826 u114 114),Z1847,Z1847⟩,⟨Z2700,(R Z7445 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),(R Z4136 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5328 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2032,Z6790,Z2032,Z2032⟩,⟨(R u57 Z3033 57),Z7625,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4418,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5417 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2280 108),Z6889,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3385⟩,⟨⟨(R u71 Z745 71),Z4842,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5638 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 Z2487 108),(R Z7136 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,(R (R (R Z5076 u26 26) u84 84) u90 90),Z790,Z790⟩,⟨Z1714,(R Z5687 u114 114),Z1714,Z1714⟩,⟨Z2623,Z7207,Z2623,Z2623⟩⟩,⟨⟨Z180,Z3863,Z180,Z180⟩,⟨(R Z992 u28 28),(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1874,Z6005,Z1874,Z1874⟩,⟨(R u120 Z2856 120),(R Z7502 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4262 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7709,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z586,Z4564,Z586,Z586⟩,⟨Z1563,(R Z5469 u117 117),Z1563,Z1563⟩,⟨(R (R Z2342 u110 110) u125 125),Z6965,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5101 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z5731 u102 102),Z1768,Z1768⟩,⟨Z2652,Z7270,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u14 14),Z3886,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1079,(R (R Z5258 u86 86) u102 102),Z1079,Z1079⟩,⟨Z1935,Z6734,Z1935,Z1935⟩,⟨(R u120 Z2923 120),(R Z7528 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1370,Z1370⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6846 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7751 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4702,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1588,Z5522,Z1588,Z1588⟩,⟨(R Z2427 u43 43),Z7046,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5136 u84 84),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1822,(R Z5768 u114 114),Z1822,Z1822⟩,⟨Z2674,Z7409,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z319 71),Z4018,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5314 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R Z4380 u102 102),Z496,Z496⟩,⟨Z1391,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z6868,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7809,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4791 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),Z7099,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z5178 u84 84) u114 114),Z961,Z961⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,⟨Z2735,Z7459,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R (R Z5333 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2048,Z6795,Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z7641,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4476,Z547,Z547⟩,⟨(R Z1469 u30 30),Z5431,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2285 108),Z6893,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3413⟩,⟨⟨(R u71 Z751 71),(R (R Z4853 u102 102) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1669 1),(R Z5653 u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2507,Z7147,Z2507,Z2507⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z797 78),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1724,(R Z5698 u117 117),Z1724,Z1724⟩,⟨Z2635,Z7241,Z2635,Z2635⟩⟩,⟨⟨(R Z191 u84 84),Z3873,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1023,(R Z5221 u86 86),Z1023,Z1023⟩,⟨Z1894,Z6031,Z1894,Z1894⟩,⟨(R u120 Z2860 120),Z7510,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z387,(R (R (R Z4271 u26 26) u90 90) u102 102),Z387,Z387⟩,⟨(R Z1282 u90 90),(R (R (R Z5357 u26 26) u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6824,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,(R Z7733 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z590 108),Z4624,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1571,(R Z5494 u114 114),Z1571,Z1571⟩,⟨(R Z2347 u125 125),(R Z6982 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5110 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),(R Z5736 u102 102),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,Z7308,Z2658,Z2658⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3931 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5267 u86 86) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1949 u54 54),Z6739,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2939 57),Z7541,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R Z4307 u26 26) u90 90),Z436,Z436⟩,⟨Z1375,(R (R Z5377 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6851,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z680 78),(R Z4754 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1594,(R Z5528 u117 117),Z1594,Z1594⟩,⟨Z2431,Z7074,Z2431,Z2431⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R (R Z5142 u84 84) u102 102) u114 114),Z917,Z917⟩,⟨Z1830,(R Z5778 u114 114),Z1830,Z1830⟩,⟨Z2681,Z7416,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4392,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1427,(R (R (R (R Z5404 u26 26) u90 90) u114 114) u117 117),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6877,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5592 u114 114),Z1637,Z1637⟩,⟨Z2463,Z7120,Z2463,Z2463⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5189 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1855 108),(R Z5842 u114 114),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2744 u54 54),Z7466,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4187 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R (R Z5338 u26 26) u90 90),Z1203,Z1203⟩,⟨(R Z2055 u56 56),Z6799,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7655,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4490 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1485,Z5444,Z1485,Z1485⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3425⟩,⟨⟨Z765,(R (R Z4890 u114 114) u117 117),Z765,Z765⟩,⟨(R u65 Z1689 65),(R Z5658 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z7155,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R (R (R Z5086 u26 26) u84 84) u90 90),Z801,Z801⟩,⟨Z1735,(R (R Z5711 u102 102) u114 114),Z1735,Z1735⟩,⟨Z2643,(R Z7252 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5234 u86 86),Z1046,Z1046⟩,⟨(R (R Z1920 u102 102) u117 117),Z6713,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7515,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4282 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5362 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2154,Z6834,Z2154,Z2154⟩,⟨(R Z3235 u64 64),(R Z7741 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R Z4650 u114 114),Z599,Z599⟩,⟨Z1579,Z5502,Z1579,Z1579⟩,⟨(R u62 Z2360 62),(R Z6995 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z5121 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R (R Z5742 u102 102) u114 114),Z1797,Z1797⟩,⟨Z2662,(R Z7357 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z308 7),(R Z3978 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5285 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z7559,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4321,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1381,(R (R Z5390 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6858,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3325,Z7777,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4763 u84 84),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1600,(R Z5562 u117 117),Z1600,Z1600⟩,⟨Z2435,Z7082,Z2435,Z2435⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z5156 u84 84),Z935,Z935⟩,⟨(R Z1839 u44 44),Z5821,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2689 u56 56),Z7436,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6783 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7609,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,Z4402,Z525,Z525⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6885,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3378,Z7831,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),Z4821,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5602 u102 102) u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2478 u64 64),(R Z7129 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3613⟩⟩,⟨⟨⟨Z159,Z3837,Z159,Z159⟩,⟨Z974,(R (R (R Z5195 u26 26) u86 86) u90 90),Z974,Z974⟩,⟨(R u108 Z1859 108),(R (R Z5858 u114 114) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2838,Z7489,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4222 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),(R (R Z5342 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),Z6807,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7668,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z577,(R Z4516 u102 102),Z577,Z577⟩,⟨(R (R Z1496 u94 94) u125 125),Z5453,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2313,Z6918,Z2313,Z2313⟩,Z3434⟩,⟨⟨Z777,(R (R Z5061 u84 84) u86 86),Z777,Z777⟩,⟨(R u65 Z1698 65),Z5664,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7165,Z2576,Z2576⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1706,(R Z5681 u114 114),Z1706,Z1706⟩,⟨Z2613,Z7200,Z2613,Z2613⟩⟩,⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z983,(R (R (R Z5201 u26 26) u86 86) u90 90),Z983,Z983⟩,⟨(R u108 Z1864 108),Z5959,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2849 u56 56),Z7496,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4256 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),Z6813,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7695 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4548 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1554,Z5466,Z1554,Z1554⟩,⟨Z2332,Z6954,Z2332,Z2332⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5091 u84 84) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5726 u102 102) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2648,Z7264,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5248 u86 86),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z1928,Z6729,Z1928,Z1928⟩,⟨(R u120 (R u118 Z2916 118) 120),(R Z7524 u28 28),(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1367,Z1367⟩,⟨(R u108 Z2164 108),(R Z6842 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7747 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4675 u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1584,(R Z5515 u114 114),Z1584,Z1584⟩,⟨Z2411,Z7029,Z2411,Z2411⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u26 26),(R (R Z5132 u84 84) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,(R Z5762 u114 114),Z1818,Z1818⟩,⟨Z2668,(R Z7401 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5298 u86 86) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6756,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7586,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4350,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1388,(R (R Z5396 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,Z7798,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4787 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1605,(R Z5577 u117 117),Z1605,Z1605⟩,⟨Z2441,Z7096,Z2441,Z2441⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨Z943,(R Z5173 u84 84),Z943,Z943⟩,⟨Z1848,(R Z5827 u114 114),Z1848,Z1848⟩,⟨(R u120 Z2709 120),(R Z7446 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4142 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1182,Z1182⟩,⟨Z2035,Z6791,Z2035,Z2035⟩,⟨(R u121 Z3045 121),Z7630,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4467,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨(R u108 Z2281 108),Z6890,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3386⟩,⟨⟨(R u71 Z746 71),(R Z4843 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5639 u114 114) u117 117),Z1659,Z1659⟩,⟨Z2489,Z7140,Z2489,Z2489⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z794,Z794⟩,⟨Z1715,(R Z5693 u114 114),Z1715,Z1715⟩,⟨Z2629,(R Z7217 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R Z188 u84 84),Z3864,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z994 u28 28),(R (R (R Z5206 u26 26) u86 86) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1879,Z6009,Z1879,Z1879⟩,⟨(R u120 Z2857 120),Z7503,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4266 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R (R Z5353 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6819 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7713,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4566 u114 114),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1564,(R Z5482 u114 114),Z1564,Z1564⟩,⟨(R (R Z2344 u110 110) u125 125),Z6966,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z5102 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5732 u102 102) u114 114),Z1771,Z1771⟩,⟨Z2655,Z7273,Z2655,Z2655⟩⟩,⟨⟨Z270,Z3895,Z270,Z270⟩,⟨Z1082,(R (R Z5260 u86 86) u102 102),Z1082,Z1082⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z7529 u28 28),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5374 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3263 u125 125),(R Z7752 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z644,Z4706,Z644,Z644⟩,⟨Z1589,Z5524,Z1589,Z1589⟩,⟨(R u107 Z2428 107),Z7048,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5137 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R Z5770 u117 117),Z1824,Z1824⟩,⟨Z2675,Z7412,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5315 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6769 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4382,Z499,Z499⟩,⟨Z1392,(R (R Z5401 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6869,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3355,Z7810,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4792 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5587 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z7100,Z2451,Z2451⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1852 108),(R Z5838 u114 114),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2738,Z7461,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),(R Z4171 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1193,Z1193⟩,⟨Z2052,(R Z6796 u28 28),Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R Z7644 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4484,Z548,Z548⟩,⟨(R Z1470 u30 30),(R Z5437 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2287 108),Z6894,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3415⟩,⟨⟨Z754,(R Z4862 u114 114),Z754,Z754⟩,⟨(R u1 Z1672 1),(R Z5655 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7149,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z798 78),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1726,(R Z5704 u117 117),Z1726,Z1726⟩,⟨Z2637,(R Z7248 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R Z192 u84 84),Z3874,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1032,(R (R Z5224 u86 86) u102 102),Z1032,Z1032⟩,⟨Z1897,(R Z6549 u28 28),Z1897,Z1897⟩,⟨Z2868,(R Z7512 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4273 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5358 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R Z6829 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),(R Z7734 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4630,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1574,(R (R Z5495 u114 114) u117 117),Z1574,Z1574⟩,⟨(R u62 Z2351 62),Z6990,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5113 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R Z5737 u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,Z7309,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5270 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z7544,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R (R Z4308 u26 26) u90 90),Z440,Z440⟩,⟨Z1376,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6854,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3321,(R Z7761 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z683 78),(R Z4755 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1595,Z5531,Z1595,Z1595⟩,⟨(R u107 Z2432 107),Z7075,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R Z5143 u84 84) u102 102),Z922,Z922⟩,⟨Z1831,(R Z5784 u117 117),Z1831,Z1831⟩,⟨Z2682,Z7418,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z325 71),Z4046,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4394,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1430,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6881,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3373,Z7825,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4797 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z5594 u117 117),Z1638,Z1638⟩,⟨Z2469,Z7121,Z2469,Z2469⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5192 u84 84),Z969,Z969⟩,⟨Z1856,(R Z5843 u117 117),Z1856,Z1856⟩,⟨Z2745,Z7469,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),(R (R Z5339 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2062 120),Z6801,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3059 121),Z7658,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,Z4506,Z573,Z573⟩,⟨Z1487,Z5447,Z1487,Z1487⟩,⟨Z2299,Z6899,Z2299,Z2299⟩,Z3427⟩,⟨⟨Z768,Z4896,Z768,Z768⟩,⟨(R u65 Z1692 65),(R (R Z5659 u102 102) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7156,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z803,(R (R (R Z5087 u26 26) u84 84) u90 90),Z803,Z803⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5713 u102 102) u117 117),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2644,(R Z7254 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z5235 u86 86),Z1047,Z1047⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6721 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2908 118) 120),Z7517,(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4284 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6837,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3254,(R Z7742 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z620 u14 14),Z4654,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1580,(R Z5504 u117 117),Z1580,Z1580⟩,⟨(R u62 Z2362 62),(R Z6996 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5122 u84 84),Z859,Z859⟩,⟨(R u107 Z1799 107),(R Z5746 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2663,Z7370,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z309 7),(R Z3979 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5286 u86 86) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6746,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7564,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4322,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1384,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6860,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,Z7785,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R Z4768 u26 26) u86 86) u90 90),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1601,(R Z5566 u114 114),Z1601,Z1601⟩,⟨Z2437,Z7084,Z2437,Z2437⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R (R Z5166 u84 84) u114 114),Z938,Z938⟩,⟨(R Z1844 u44 44),Z5822,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2691 u56 56),Z7437,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5325 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6785,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7613,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4404,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1443 u90 90),(R (R Z5411 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6886,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3380,Z7852,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R Z4838 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5606 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7130 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,⟨Z976,(R (R (R Z5196 u26 26) u86 86) u90 90),Z976,Z976⟩,⟨Z1860,(R (R Z5859 u114 114) u117 117),Z1860,Z1860⟩,⟨Z2839,Z7490,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R Z4226 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),(R (R Z5344 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2076 120),(R Z6808 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7671,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z578,(R Z4524 u102 102),Z578,Z578⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5454 u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2316,(R Z6936 u28 28),Z2316,Z2316⟩,Z3441⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5067 u84 84) u86 86) u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5665,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u54 54),Z7166,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z787 78),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1712,(R Z5683 u117 117),Z1712,Z1712⟩,⟨Z2619,Z7203,Z2619,Z2619⟩⟩,⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z986,(R (R (R (R Z5202 u26 26) u86 86) u90 90) u114 114),Z986,Z986⟩,⟨Z1867,Z6001,Z1867,Z1867⟩,⟨(R Z2850 u56 56),Z7498,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4258 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),(R (R Z5350 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z6815,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7705,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z583,Z4558,Z583,Z583⟩,⟨Z1557,(R Z5467 u114 114),Z1557,Z1557⟩,⟨Z2334,Z6957,Z2334,Z2334⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5096 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5728 u102 102) u117 117),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2649,Z7265,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5250 u86 86),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z1929,Z6731,Z1929,Z1929⟩,⟨(R u120 (R u118 Z2917 118) 120),(R Z7525 u28 28),(R u120 (R u118 Z2917 118) 120),(R u120 (R u118 Z2917 118) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1368,Z1368⟩,⟨(R u108 Z2166 108),(R Z6843 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4688 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1585,Z5519,Z1585,Z1585⟩,⟨(R Z2423 u43 43),(R Z7043 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5133 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1819,(R Z5764 u117 117),Z1819,Z1819⟩,⟨Z2669,Z7403,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),(R Z4006 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5308 u86 86) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4362,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1389,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z6866,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,Z7801,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4788 u26 26) u90 90) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨Z2443,(R Z7097 u28 28),Z2443,Z2443⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z5176 u84 84),Z956,Z956⟩,⟨(R u108 Z1849 108),(R Z5833 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7448 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z334,(R Z4162 u84 84),Z334,Z334⟩,⟨Z1183,(R (R Z5330 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2041,Z6793,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7631,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z540,(R Z4470 u102 102),Z540,Z540⟩,⟨Z1461,(R Z5425 u114 114),Z1461,Z1461⟩,⟨(R u108 Z2282 108),(R Z6891 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3388⟩,⟨⟨(R u71 Z748 71),Z4848,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5642 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2498 108),Z7143,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z795 78),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1720,(R (R Z5694 u114 114) u117 117),Z1720,Z1720⟩,⟨Z2632,Z7218,Z2632,Z2632⟩⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R Z995 u28 28),(R (R (R Z5207 u26 26) u86 86) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1885,Z6011,Z1885,Z1885⟩,⟨(R u120 Z2858 120),Z7505,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4267 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5355 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6821,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z7716,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4584,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1566,(R Z5488 u114 114),Z1566,Z1566⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6972 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5103 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R Z5733 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2656,Z7276,Z2656,Z2656⟩⟩,⟨⟨(R Z271 u14 14),(R Z3903 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1088,(R (R Z5261 u86 86) u102 102),Z1088,Z1088⟩,⟨Z1939,Z6737,Z1939,Z1939⟩,⟨(R u57 Z2936 57),(R Z7530 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R Z5375 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6848,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3317,(R Z7753 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z651,(R Z4716 u117 117),Z651,Z651⟩,⟨Z1591,Z5525,Z1591,Z1591⟩,⟨Z2429,Z7051,Z2429,Z2429⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5138 u84 84) u102 102),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1825,Z5773,Z1825,Z1825⟩,⟨Z2676,(R Z7413 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z321 71),(R Z4026 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6771,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z514,Z4384,Z514,Z514⟩,⟨Z1393,(R (R Z5402 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6875,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3357,Z7815,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4793 u26 26) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5590,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,Z7102,Z2454,Z2454⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5183 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1853 108),(R (R Z5839 u114 114) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2740 u54 54),Z7463,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R (R Z5335 u26 26) u90 90),Z1194,Z1194⟩,⟨(R Z2053 u56 56),Z6797,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7646 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z551,Z4486,Z551,Z551⟩,⟨(R Z1471 u30 30),Z5441,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2288 108),Z6895,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3422⟩,⟨⟨Z758,(R Z4877 u114 114),Z758,Z758⟩,⟨(R u1 Z1674 1),(R Z5656 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z7150,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1729,(R Z5709 u102 102),Z1729,Z1729⟩,⟨Z2640,(R Z7249 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z5231 u86 86) u117 117),Z1038,Z1038⟩,⟨Z1908,Z6609,Z1908,Z1908⟩,⟨(R Z2877 u117 117),Z7513,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4274 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R Z7736 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4644,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1577,(R Z5497 u114 114),Z1577,Z1577⟩,⟨(R u62 Z2354 62),(R Z6993 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z5114 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R (R Z5738 u102 102) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2660,(R Z7322 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5275 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7547,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z444,(R (R Z4310 u26 26) u90 90),Z444,Z444⟩,⟨Z1378,(R (R Z5380 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6856,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3322,(R Z7762 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z689 78),(R Z4756 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1597,(R (R Z5536 u102 102) u114 114),Z1597,Z1597⟩,⟨(R u107 Z2433 107),Z7077,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R Z5146 u84 84) u102 102),Z924,Z924⟩,⟨Z1834,(R Z5817 u114 114),Z1834,Z1834⟩,⟨Z2686,Z7421,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7605,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u43 43),Z4396,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1439,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6883,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3375,Z7826,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4798 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5597,Z1640,Z1640⟩,⟨(R (R Z2475 u44 44) u64 64),Z7123,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z971,(R (R (R Z5193 u26 26) u86 86) u90 90),Z971,Z971⟩,⟨Z1857,(R (R Z5853 u114 114) u117 117),Z1857,Z1857⟩,⟨Z2825,Z7472,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4200 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),(R (R Z5340 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2064 120),Z6803,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7659,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z574,Z4510,Z574,Z574⟩,⟨Z1490,(R Z5448 u114 114),Z1490,Z1490⟩,⟨Z2304,Z6900,Z2304,Z2304⟩,Z3428⟩,⟨⟨Z775,(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90),Z775,Z775⟩,⟨(R u65 Z1694 65),(R Z5661 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R Z5088 u84 84),Z804,Z804⟩,⟨(R Z1760 u102 102),(R Z5715 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,(R Z7255 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R (R Z5236 u86 86) u102 102),Z1049,Z1049⟩,⟨(R (R Z1922 u102 102) u117 117),Z6723,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 Z2910 120),Z7520,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4286 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1361,Z1361⟩,⟨(R Z2159 u44 44),(R Z6839 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3255,(R Z7743 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z621 u14 14),(R Z4658 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1581,(R Z5505 u117 117),Z1581,Z1581⟩,⟨(R u62 Z2365 62),Z7009,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,(R Z5126 u84 84),Z871,Z871⟩,⟨(R u107 Z1805 107),(R (R Z5748 u102 102) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2664,Z7390,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3986 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5290 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4330,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1385,(R (R Z5392 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6861,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,Z7789,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4784 u26 26) u90 90),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1602,(R Z5572 u114 114),Z1602,Z1602⟩,⟨(R u107 Z2438 107),(R Z7085 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R Z5167 u84 84),Z940,Z940⟩,⟨Z1845,(R Z5823 u114 114),Z1845,Z1845⟩,⟨(R u120 Z2697 120),Z7442,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4130 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5326 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z6786,Z2024,Z2024⟩,⟨(R u57 Z3029 57),Z7615,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4408 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6887,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3382⟩,⟨⟨(R u71 Z740 71),Z4839,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5616,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7132 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z977,(R (R (R (R Z5197 u26 26) u86 86) u90 90) u102 102),Z977,Z977⟩,⟨(R u108 Z1861 108),(R Z5862 u114 114),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2842,(R Z7491 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R Z4235 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5345 u26 26) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2078 u102 102),Z6809,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7680,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4528 u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5457 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2318,Z6939,Z2318,Z2318⟩,Z3443⟩,⟨⟨(R Z780 u14 14),(R (R Z5068 u84 84) u86 86),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5666 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u54 54),(R Z7192 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z788 78),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1713,Z5685,Z1713,Z1713⟩,⟨Z2620,(R Z7205 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z166,Z3862,Z166,Z166⟩,⟨Z989,(R (R (R Z5203 u26 26) u86 86) u90 90),Z989,Z989⟩,⟨Z1871,Z6003,Z1871,Z1871⟩,⟨Z2851,Z7499,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4260 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R (R Z5351 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6816,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7707,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4560,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1560,Z5468,Z1560,Z1560⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5100 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5730 u102 102),Z1765,Z1765⟩,⟨Z2651,Z7267,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,(R Z5253 u86 86),Z1077,Z1077⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z7526 u28 28),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4294 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1369,Z1369⟩,⟨(R u108 Z2177 108),(R Z6845 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7749 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4695 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1586,(R Z5521 u102 102),Z1586,Z1586⟩,⟨(R Z2426 u43 43),Z7045,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z5134 u84 84) u117 117),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1821,Z5766,Z1821,Z1821⟩,⟨Z2670,Z7404,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z318 71),Z4010,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5312 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4366,Z493,Z493⟩,⟨Z1390,(R (R Z5398 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z6867,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z7802,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4789 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5583 u117 117),Z1614,Z1614⟩,⟨(R u107 Z2444 107),Z7098,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5177 u84 84),Z958,Z958⟩,⟨Z1850,(R Z5834 u117 117),Z1850,Z1850⟩,⟨Z2731,(R Z7451 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),(R Z4169 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z5332 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2045,Z6794,Z2045,Z2045⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7633 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z546,(R Z4472 u102 102),Z546,Z546⟩,⟨Z1464,Z5429,Z1464,Z1464⟩,⟨(R u108 Z2284 108),Z6892,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3390⟩,⟨⟨(R u71 Z749 71),(R Z4849 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5652,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7145,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z796 78),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1723,(R Z5696 u114 114),Z1723,Z1723⟩,⟨Z2633,Z7220,Z2633,Z2633⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z996 u28 28),(R Z5220 u86 86),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1893,Z6029,Z1893,Z1893⟩,⟨(R u120 Z2859 120),Z7506,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z386,(R (R (R Z4269 u26 26) u90 90) u102 102),Z386,Z386⟩,⟨(R u121 Z1280 121),(R (R Z5356 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6822,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3211,Z7725,Z3211,Z3211⟩⟩,⟨⟨Z589,Z4586,Z589,Z589⟩,⟨Z1569,(R Z5490 u117 117),Z1569,Z1569⟩,⟨(R (R Z2346 u110 110) u125 125),Z6980,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5109 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R (R Z5734 u102 102) u117 117),Z1788,Z1788⟩,⟨Z2657,Z7285,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z284 78),Z3915,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5266 u86 86) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1945 u54 54),(R Z6738 u28 28),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2938 57),Z7539,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4306 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6849,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3318,(R Z7754 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1592,(R Z5526 u114 114),Z1592,Z1592⟩,⟨Z2430,(R Z7072 u28 28),Z2430,Z2430⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z5140 u84 84) u102 102),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1828,(R Z5777 u114 114),Z1828,Z1828⟩,⟨Z2680,Z7415,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4390,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1426,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6876,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3359,Z7818,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4794 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z7106,Z2458,Z2458⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R Z5186 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,(R Z5841 u114 114),Z1854,Z1854⟩,⟨(R Z2741 u54 54),Z7465,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1196,Z1196⟩,⟨(R Z2054 u56 56),Z6798,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7650 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z557,Z4488,Z557,Z557⟩,⟨Z1484,(R Z5443 u102 102),Z1484,Z1484⟩,⟨(R u108 Z2294 108),Z6896,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3424⟩,⟨⟨Z764,(R Z4889 u114 114),Z764,Z764⟩,⟨(R u1 Z1675 1),(R (R Z5657 u102 102) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z7153,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z800 78),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1734,(R Z5710 u102 102),Z1734,Z1734⟩,⟨Z2642,(R Z7250 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5233 u86 86),Z1044,Z1044⟩,⟨(R Z1919 u102 102),Z6611,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u118 Z2905 118) 120),Z7514,(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4275 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1355,(R (R Z5361 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z7739 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z593,Z4646,Z593,Z593⟩,⟨Z1578,(R Z5498 u114 114),Z1578,Z1578⟩,⟨(R u62 Z2356 62),(R Z6994 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z5115 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,(R (R Z5741 u102 102) u114 114),Z1794,Z1794⟩,⟨Z2661,(R Z7355 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5276 u86 86),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6743,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z7554,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z455,Z4316,Z455,Z455⟩,⟨Z1379,(R (R Z5381 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6857,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3323,Z7769,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4762 u84 84) u114 114),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1598,(R Z5540 u102 102),Z1598,Z1598⟩,⟨(R u107 Z2434 107),Z7080,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z5151 u84 84) u114 114),Z926,Z926⟩,⟨Z1837,(R Z5819 u117 117),Z1837,Z1837⟩,⟨(R Z2687 u56 56),Z7427,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6782,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z7607,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4400 u114 114),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6884,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3376,Z7830,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),Z4814,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R Z5598 u102 102),Z1649,Z1649⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7128 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3611⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,⟨Z973,(R (R (R Z5194 u26 26) u86 86) u90 90),Z973,Z973⟩,⟨(R u108 Z1858 108),(R Z5855 u114 114),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2836,Z7481,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),(R Z4208 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5341 u26 26) u90 90) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2073 120),Z6804,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3071,Z7660,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z576 108),(R Z4514 u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5449,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2310,(R Z6907 u28 28),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z776,(R (R Z5059 u84 84) u86 86),Z776,Z776⟩,⟨(R u65 Z1695 65),(R Z5662 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7164,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R Z5089 u84 84),Z809,Z809⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5716 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2646,Z7258,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u86 86),(R Z5240 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1923 u117 117),Z6724,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2911 120),(R Z7522 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4287 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2161,(R Z6840 u28 28),Z2161,Z2161⟩,⟨Z3256,(R Z7745 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨Z1582,Z5508,Z1582,Z1582⟩,⟨Z2401,Z7011,Z2401,Z2401⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R (R Z5127 u84 84) u102 102),Z877,Z877⟩,⟨(R u107 Z1808 107),(R (R Z5749 u102 102) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z7398,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5292 u86 86) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6749,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z7578 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4338,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1386,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z6862,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,Z7796,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z4785 u26 26) u90 90),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1603,(R (R Z5573 u114 114) u117 117),Z1603,Z1603⟩,⟨(R u107 Z2439 107),Z7090,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R Z5168 u84 84) u117 117),Z941,Z941⟩,⟨(R u108 Z1846 108),(R (R Z5824 u114 114) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2698 120),(R Z7444 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4131 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5327 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6788,Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z7616,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,Z4416,Z531,Z531⟩,⟨(R Z1445 u84 84),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2279 108),Z6888,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3384⟩,⟨⟨(R u71 Z742 71),Z4841,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),(R Z5626 u114 114),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2485 108),(R Z7134 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3618⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z980,(R (R (R Z5198 u26 26) u86 86) u90 90),Z980,Z980⟩,⟨(R u108 Z1862 108),(R Z5871 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2843,Z7492,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),(R Z4248 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R (R Z5346 u26 26) u90 90) u114 114),Z1235,Z1235⟩,⟨Z2083,Z6810,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7689 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4530 u102 102) u114 114),Z580,Z580⟩,⟨(R Z1499 u125 125),(R (R Z5458 u102 102) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,(R Z6949 u28 28),Z2319,Z2319⟩,Z3445⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5069 u84 84) u86 86) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5668 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),Z7195,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41472 ok41472)
