import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35680 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 7231817312605183361044) (lf 90117)) (node (lf 55528357404677) (lf 1080987064931844192) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385855918090) (lf 126450682888236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 9150548943038434689100) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11342585993) (lf 126453166161948) (lf 7969885235038023893014) (lf 11342585993)) (node (lf 90068884532267569981440010) (lf 128649974415388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 131948912115764) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 8486529212276024311894) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879587985) (lf 131948911951883) (lf 7453277329477995986980) (lf 11879587985)) (node (lf 4228309031) (lf 1026943867054456860) (lf 4228309031) (lf 4228309031)) (node (lf 1108004270018969750) (lf 8633995060882726027318) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204243271870) (lf 675614717204676616) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119857371897994) (lf 125353654517832) (lf 972870984309342250) (lf 119857371897994)) (node (lf 15235342531) (lf 1035920280117641256) (lf 15235342531) (lf 15235342531)) (node (lf 105785658223678075989245982) (lf 1144040757645852730) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522861) (lf 8781316788803793485836) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3375473) (lf 6493992585651732906004) (lf 1204359)) (node (lf 56628540203047) (lf 1053968765970890854) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1117009263874179116) (lf 42336231399437) (lf 42336231399437)) (node (lf 136354878750888) (lf 8855491109851092566092) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 112709673787525) (lf 92368305455144) (lf 7453223280784909303834) (lf 112709673787525)) (node (lf 7449485359) (lf 1144014369366392860) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1080980466318344244) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 8855464095949909688410) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 954863185889493046) (lf 7969903257133114802212) (lf 12013756563)) (node (lf 1107989974220062870) (lf 1117021358502264860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 8265123229802647207990) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1035940071326973963) (lf 891817186132803646) (lf 6375612447)) (node (lf 125908377182403) (lf 8855392010868080934952) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709555343520) (lf 1035944469373550664) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391803) (lf 6272613637970259607564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 6272586621870053474326) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 92363808899100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747535) (lf 1144039658134208556) (lf 7449747535) (lf 7449747535)) (node (lf 130857655943338) (lf 9371927890719907987540) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187975) (lf 100059182366727) (lf 972862188216320026) (lf 1187975)) (node (lf 16040583343) (lf 139646433034268) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1026943867054456884) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 9150639026026098540640) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1053942377691824182) (lf 7305793449980110340134) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 92362869473320) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 8855491097756464660534) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7969849198544423469064) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 1080980467862077524) (lf 936857580453101638) (lf 10625756950164884652048)) (node (lf 56630151012419) (lf 9150593959243499175976) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442787) (lf 1080983764853276744) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 7453250294686092181516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3489890315) (lf 7010528442413815775254) (lf 188423)) (node (lf 11342766245) (lf 119852807585820) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 1116992771199516724) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361574202983892762670) (lf 8855491114249139077204) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731789) (lf 100064618266676) (lf 8781559994178788212768) (lf 2214731789)) (node (lf 16174686377) (lf 1053958868151468060) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 963870381587251254) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563844233) (lf 126453166161978) (lf 8781623047872106397734) (lf 14563844233)) (node (lf 1564833) (lf 8043600163634562908200) (lf 1564833) (lf 1564833)) (node (lf 12839366270349736509468) (lf 1080980466318344250) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309861) (lf 8781623031379431981064) (lf 3309861) (lf 3309861))) (node (node (lf 11476967587) (lf 1144031961552699403) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 131948911951916) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 1117021358502264904) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 909804096851623948) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 7969687075554907602964) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144037459715145824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410282221763) (lf 139646433034284) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175128805) (lf 8412724216084984234060) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 136348502523932) (lf 936831192174034966) (lf 221195)) (node (lf 128654337392778) (lf 100059450884124) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 963882476215304244) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372022478413690945710) (lf 8634112172065223917654) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 136348770959412) (lf 8781505953182282924068) (lf 1204243)) (node (lf 34638307581975) (lf 1117015860944044060) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 8265096208204882935862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 7453205256490795139080) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 131950455947336) (lf 7674728336952530599984) (lf 18143888236557)) (node (lf 1613893) (lf 1144006672785145896) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 963882476215304264) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 7453160222693544607756) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7969741118750436147220) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1144040758250029158) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 1117010363385823276) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 9372062994310682837068) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112159649513604) (lf 1008898684836642856) (lf 7010528444612839030810) (lf 112159649513604)) (node (lf 4228243495) (lf 125351036928028) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1008923970718318644) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 9372026973210245202010) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 981884783385329718) (lf 7305676356389798494246) (lf 46732801187861)) (node (lf 8120606761) (lf 1144050653250650140) (lf 8120606761) (lf 8120606761)) (node (lf 15101272279) (lf 8486511180285328752694) (lf 15101272279) (lf 15101272279)) (node (lf 3293453) (lf 7969741112153366380552) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 963886877818667092) (lf 7969930293024530235454) (lf 4228112407)) (node (lf 125908377182341) (lf 8412679160297501147176) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 1144030862041055304) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 7674566187574735667212) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 7453205264187376533526) (lf 10000343173)) (node (lf 26940786663461) (lf 1008898681950502940) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 1117021358502264876) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 8855446078252865290324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 116553870049287) (lf 7453232291282698944544) (lf 1302667)) (node (lf 62125695688749) (lf 1008918473160097820) (lf 62125695688749) (lf 62125695688749)) (node (lf 118761551708356) (lf 1117015860944044084) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986798679) (lf 9372063005305799114848) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 1116992772475125814) (lf 7453376409769309945894) (lf 14429905047)) (node (lf 11732412989545260630046) (lf 963862685005807656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 112155286896698) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 7969876220142187741192) (lf 3162395) (lf 3162395))) (node (node (lf 1319071) (lf 1144030862645379156) (lf 936859779476357194) (lf 1319071)) (node (lf 98531217785703672605851654) (lf 9150611973642008690728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542244) (lf 1080987063388209224) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162443) (lf 7453277316283856453644) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 9328607260) (lf 7453277321781414592534) (lf 1237127)) (node (lf 97318121808009) (lf 131948911886364) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 117653516009524) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9372026969911710318676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473609) (lf 9328607284) (lf 7010510435711887654948) (lf 3288473609)) (node (lf 1466419) (lf 981902372551442460) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1116992771199549494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130777) (lf 6493884492663606050824) (lf 16712130777) (lf 16712130777))) (node (node (lf 118757323341960) (lf 136347495383051) (lf 7969786166841337839658) (lf 118757323341960)) (node (lf 1597507) (lf 8633895973994342301736) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 1117010363385823290) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 1035947767908483079) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 954863182198259756) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 8043735291414593568844) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 5682272796012252938260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 6272613642368306118676) (lf 548883)) (node (lf 125355601207458) (lf 1035953267949748324) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314768067) (lf 1117004865827602476) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175128745) (lf 9150593979034708475980) (lf 16175128745) (lf 16175128745))) (node (node (lf 1269899) (lf 139647305891868) (lf 6125039693076896153626) (lf 1269899)) (node (lf 26941055082509) (lf 963870381587218460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 1117004865827602484) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 202317723713584) (lf 9372062999808240975958) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 100064886734902) (lf 7969876235535350530084) (lf 1812127763)) (node (lf 105015642742935) (lf 1080989262411497500) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 9150539923744552026166) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 7231862342004387381256) (lf 3350935) (lf 3350935))) (node (node (lf 1946378253) (lf 139647037456456) (lf 7674755358550294872112) (lf 1946378253)) (node (lf 46734412161093) (lf 8412634124301227360296) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1035940071326974024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 7231817308207136849932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3473779) (lf 7453277320681902964756) (lf 1597603)) (node (lf 100617059377319) (lf 1117021359777448042) (lf 100617059377319) (lf 100617059377319)) (node (lf 936861435992506508) (lf 1026943867054456876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545428901930) (lf 8855401042256591503444) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 1035920282600914984) (lf 7453340374375221149722) (lf 647185)) (node (lf 11879702695) (lf 112155286896668) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 1117010363385823284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 8855464099248444571744) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1008906378532012043) (lf 7453277330577507614758) (lf 14295408787)) (node (lf 34638576115755) (lf 954855485616783400) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 9371954895824997842998) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 7231916385199915925512) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 7674737355146901635140) (lf 10805829783)) (node (lf 1026937276495052932) (lf 9371909852132142661672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 1035945568885194824) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 7674584207470803320854) (lf 11074117765)) (node (lf 26940786663433) (lf 1116985074618007580) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 918834384642424884) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 8634103163766457532500) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433735) (lf 123154631229484) (lf 7453340377673756033056) (lf 1433735)) (node (lf 11215841098488869093392) (lf 1080976068271767580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551593620) (lf 1144039658134208564) (lf 118761551593620) (lf 118761551593620)) (node (lf 16712130791) (lf 8855491123045232099428) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 9328721978) (lf 8781541983078813581350) (lf 10805764245)) (node (lf 12819292335) (lf 1080956277062271016) (lf 12819292335) (lf 12819292335)) (node (lf 745549) (lf 136347495497786) (lf 745549) (lf 745549)) (node (lf 3293467) (lf 7969885227341442498568) (lf 3293467) (lf 3293467))) (node (node (lf 15100813457) (lf 1008923973604081750) (lf 1071971067906211920) (lf 15100813457)) (node (lf 127008023044291) (lf 9372062974519473537064) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789637) (lf 1080989262411497544) (lf 15369789637) (lf 15369789637)) (node (lf 3342667) (lf 8781505939988143390732) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 117656804573212) (lf 855766398881218582) (lf 40134926016521)) (node (lf 792726454291169416) (lf 3892740124) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192721) (lf 136347495383092) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485287) (lf 8486484176279750525014) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436219409) (lf 116553870114827) (lf 7674593222366639472676) (lf 5436219409)) (node (lf 12282388643) (lf 1144031961552699420) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 1008906378532159542) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640414) (lf 7231790284410349322248) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 32437673631771) (lf 112159246352456) (lf 7453367404769078444074) (lf 32437673631771)) (node (lf 6644359235) (lf 1008898681950650408) (lf 6644359235) (lf 6644359235)) (node (lf 69825364451407) (lf 1026943867054456890) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 1117012563684425818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1053942375476805676) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 8634031101774372962380) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 7674566191972782178324) (lf 1138821)) (node (lf 125355601207428) (lf 1117018059967332363) (lf 125355601207428) (lf 125355601207428)) (node (lf 8634058124478159274122) (lf 1026937269984591916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711983273) (lf 9150611993433217990732) (lf 16711983273) (lf 16711983273))) (node (node (lf 42334217805837) (lf 819747500218302504) (lf 7453205266386399789082) (lf 42334217805837)) (node (lf 1433647) (lf 1035927976698888220) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1008922871206674484) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 8855446081551400173658) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 918834384642424843) (lf 7969885242734605287460) (lf 14161191059)) (node (lf 855784546461073558) (lf 1080990361923141660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 8486466144289054965814) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 7969732104954111623176) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 981896878281670732) (lf 7453367415764194721854) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7896161319033439420456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709555343520) (lf 963886874261880904) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227961) (lf 7969687071156861091852) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 7969885233938512265236) (lf 1409359877)) (node (lf 127005338427555) (lf 92361929850908) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 1117015860944044076) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 8412697198885266473044) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 1080956278874701864) (lf 7674755346455666966554) (lf 647199)) (node (lf 12819226795) (lf 125351037042716) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1053962166686400564) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 8855473106447699329120) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 1035927976698888199) (lf 7453340380972290916390) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 1053934678895329320) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087635) (lf 9371972910223507357750) (lf 6376087635) (lf 6376087635)) (node (lf 3195157) (lf 8781442887394336833544) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 1026937272601968724) (lf 936856480941473860) (lf 12819095703)) (node (lf 56629748359235) (lf 9150566937645734903848) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772475619) (lf 1144031961552699464) (lf 15772475619) (lf 15772475619)) (node (lf 3293509) (lf 7231871351402665394188) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 7674593214670058078230) (lf 13221798021)) (node (lf 2751766537) (lf 3892674588) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 1008906378532012084) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291535) (lf 8634112170965712289876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695919) (lf 131950724382764) (lf 8781541979780278698016) (lf 1695919)) (node (lf 11879702697) (lf 981901273039798300) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 1117024657037197364) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 9372063008604333998182) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942551) (lf 123154362794042) (lf 8781559997477323096102) (lf 14563942551)) (node (lf 17114325151) (lf 819747495990444072) (lf 17114325151) (lf 17114325151)) (node (lf 794653) (lf 1144026463994478650) (lf 794653) (lf 794653)) (node (lf 3277089) (lf 909801897828368392) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1053959969877868630) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 116553870114860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 125909249589412) (lf 1080990361923141704) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 7453376395475658784780) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152082650513412) (lf 123151744991243) (lf 7674728322658879438870) (lf 9740205152082650513412)) (node (lf 58827831877675) (lf 119852807651356) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 119852807815220) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 8486511197877514797142) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 123154362794036) (lf 7453250307880231714852) (lf 14026940557)) (node (lf 3557072917) (lf 1053962166686400540) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270019068102) (lf 1116992771199664182) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114775790) (lf 7231799291609604079624) (lf 17114775790) (lf 17114775790))) (node (node (lf 85231410240267290920763402) (lf 117657073008712) (lf 909820589526040618) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 963862685005971496) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664186958) (lf 1144037459110920250) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3375405) (lf 7453151215494289850380) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 1026943869671735392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 116553870164012) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8043744298613848326220) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 7969669061156398088212) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 7305604288900155785236) (lf 155653)) (node (lf 55528894275589) (lf 1117015861950873696) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 128649974579244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 8265123241897275113548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 756683911430455428) (lf 128652189450268) (lf 891795195900248086) (lf 756683911430455428)) (node (lf 95668988559498) (lf 131948911951900) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 136347495497780) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 8855464093750886432854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 136347495333895) (lf 7674638258362913259556) (lf 14027071633)) (node (lf 4228309015) (lf 1035951066443415580) (lf 4228309015) (lf 4228309015)) (node (lf 1108003719927611542) (lf 9150503894947532996662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 8781325793804024987656) (lf 3162371) (lf 3162371))) (node (node (lf 119857170497674) (lf 126452897726536) (lf 7453340386469849055280) (lf 119857170497674)) (node (lf 14161633475) (lf 1053934678895558696) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1080992560946430010) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 5682272791614206427148) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3408241) (lf 7453223277486374420500) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1080990363466727526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1144030862041055276) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549855912) (lf 9150639015030982262860) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 79174300680324) (lf 954855489039663144) (lf 6272640667264605274138) (lf 79174300680324)) (node (lf 3154468903) (lf 116553870163996) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1117009263874179124) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 9371972930014716657754) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 7969930278730879074340) (lf 14161240211)) (node (lf 3691421737) (lf 1144042956669141020) (lf 3691421737) (lf 3691421737)) (node (lf 136903762043093) (lf 8412697182392592056374) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1117004865827602443) (lf 7674755366246876266558) (lf 2080595991)) (node (lf 125908377247941) (lf 9150539916047970631720) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 1053958868151468104) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 7231844329804901122060) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7453178242589612261398) (lf 4630618117)) (node (lf 8486322024707362447494) (lf 918826688060915740) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302214727) (lf 1053968763756265516) (lf 5302214727) (lf 5302214727)) (node (lf 129207784521898) (lf 8412724220483030745172) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302673) (lf 100059182366731) (lf 8781623041275036631066) (lf 1302673)) (node (lf 8781505959783715651750) (lf 954875276826345500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1035951066443415604) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 9371999954911015813216) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 1080963975187660854) (lf 7453367402570055188518) (lf 12282159251)) (node (lf 69823216705591) (lf 92363808997416) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698561738) (lf 9150639002936354357302) (lf 14698561738) (lf 14698561738)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455674396) (lf 1117009264881107028) (lf 972886377472131142) (lf 1297089471455674396)) (node (lf 56630687883331) (lf 9371954888128416448552) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 1144034160575987784) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 7674611223571009454092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 9328558108) (lf 7305676347593705472022) (lf 319495)) (node (lf 97318121824393) (lf 123151745122332) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434569) (lf 1144014369366392884) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090855) (lf 9150639019429028773972) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 100059182432267) (lf 8781623044573571514400) (lf 3288473613)) (node (lf 132503030800529) (lf 1080980466318344220) (lf 132503030800529) (lf 132503030800529)) (node (lf 65427317907527) (lf 1008906378532044854) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957162926262) (lf 5682227753418909384712) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14563942537) (lf 128652189450298) (lf 1071947978162028582) (lf 14563942537)) (node (lf 12819243169) (lf 8264961092519480180776) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 1117009263874179130) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 1071931485487611912) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1144031962425442390) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 136347495333932) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 1144042956669141064) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473751) (lf 8781559983183671934988) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 8781343814799604269076) (lf 286731)) (node (lf 125905424130211) (lf 1144037459983581280) (lf 125905424130211) (lf 125905424130211)) (node (lf 129206375243971) (lf 954875276826345516) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711999717) (lf 8486511192379956658252) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 136347495137291) (lf 972859989193064470) (lf 352267)) (node (lf 26941055131685) (lf 100060390408220) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 981896874993221684) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 9150621006130030886998) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 139647037456436) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 105015642841255) (lf 1144037459110920220) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 8412670160794827784246) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 8781370829800298774536) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 131950724382792) (lf 7969876242132420296752) (lf 2214830107)) (node (lf 55530236715075) (lf 7822338313941447966760) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018337) (lf 981896874993221704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 6051225687487578062860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3359091) (lf 8781397857995132813332) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1144040757645852683) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1144031961552699436) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 8265105231896812109908) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139275) (lf 1026913083077722152) (lf 7453250302382673575962) (lf 139275)) (node (lf 7449468967) (lf 128649974464540) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1026938369496236084) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 9372063002007264231514) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 981884780365135883) (lf 7453250308979743342630) (lf 10182836931262867980292)) (node (lf 171527438237736) (lf 819747494782402600) (lf 171527438237736) (lf 171527438237736)) (node (lf 16711885015) (lf 8634085132875273601078) (lf 16711885015) (lf 16711885015)) (node (lf 3162383) (lf 747672311242735624) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 981901276059746388) (lf 936853182406590526) (lf 6375596055)) (node (lf 1026937276964839618) (lf 8486466136592473571368) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181492323) (lf 981902372551442504) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7969714092754625363980) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7231862349700968775702) (lf 11074084997)) (node (lf 2751782949) (lf 1026913080728420380) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 1144050653250650156) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 9150593983432754987092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433739) (lf 116557292929068) (lf 7453250305681208459296) (lf 1433739)) (node (lf 26941055115281) (lf 1026932871938015260) (lf 26941055115281) (lf 26941055115281)) (node (lf 118761551708308) (lf 1144037459110920244) (lf 118761551708308) (lf 118761551708308)) (node (lf 7986798647) (lf 8634112179761805312100) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 1144014369970962486) (lf 7674737338654227218470) (lf 100615985488019)) (node (lf 11732696719070832476190) (lf 981877083783725096) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410617757850) (lf 116553870278714) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 882780300064096264) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 981902375571374166) (lf 972888576495386698) (lf 15100813471)) (node (lf 98531217821732469624815622) (lf 9371972902526925963304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 1117015860944044104) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 7674638245168773726220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9060286492) (lf 7305766419586253045782) (lf 1368199)) (node (lf 11879653541) (lf 136347495268380) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 123151745237044) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 9372062998708729348180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957257) (lf 9060286516) (lf 7231871364596804927524) (lf 5435957257)) (node (lf 3691421747) (lf 1008923970718318620) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1144014369366425654) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712122584) (lf 7453115184498247565320) (lf 16712122584) (lf 16712122584))) (node (node (lf 118757994446984) (lf 136348770959418) (lf 7305766430581369323562) (lf 118757994446984)) (node (lf 4765294659) (lf 8855256902879259574312) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 1144031961552699450) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1035947767908483083) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1008906378532012076) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 8265096220299510841420) (lf 15504007335) (lf 15504007335)) (node (lf 3178845) (lf 5903633724897170210836) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 7231844334202947633172) (lf 548899)) (node (lf 1026913085091496068) (lf 1053967666459263076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8043708269824413548682) (lf 963886874261880876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16711999657) (lf 9371954907919625748556) (lf 16711999657) (lf 16711999657))) (node (node (lf 1400971) (lf 92368305225768) (lf 6272613645666841002010) (lf 1400971)) (node (lf 1351106279510458404) (lf 981884780365135900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 1144026463994478644) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 8412724223781565628506) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 100060390408199) (lf 882795693226885156) (lf 10134659219)) (node (lf 135802505322663) (lf 1117018059967332380) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 9371900852629469298742) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7305649318299359805448) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 954875280248963148) (lf 7969903263730184568880) (lf 18143888187405)) (node (lf 55530505183301) (lf 8486421100596199784488) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 1080976068271767624) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 7305604284502109274124) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7453340371076686266388) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1144042957541720170) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362968260748) (lf 1035951066443415596) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630361895557480490) (lf 9150548947436481200212) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 1053934681110429736) (lf 7453367395972985421850) (lf 253963)) (node (lf 12819243183) (lf 116553870278684) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1144031961552699444) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 9150612004428334268512) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 1008906381418037302) (lf 7674638259462424887334) (lf 14295408773)) (node (lf 34638576050203) (lf 963862685005742120) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 8486529194683838267446) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 7305703361494888349704) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1008922871206674443) (lf 7969885260326791331908) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 8265123222106065813544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 1053959967663112264) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 738672808569372694) (lf 13221601413)) (node (lf 2751782921) (lf 1144006672784883740) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 954863182198259764) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574767) (lf 8855464092651374805076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 126450682658827) (lf 7453367399271520305184) (lf 1695879)) (node (lf 11216124826914795126824) (lf 1117004865827602460) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 1080990361923141684) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 9372026978707803340900) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 116557561364538) (lf 7674755353052736733222) (lf 10134659209)) (node (lf 12819292319) (lf 1116985074618105896) (lf 12819292319) (lf 12819292319)) (node (lf 745501) (lf 139646433034298) (lf 745501) (lf 745501)) (node (lf 3178785) (lf 891787499318853640) (lf 3178785) (lf 3178785))) (node (node (lf 1843361) (lf 1026938371845161046) (lf 1071975465952723032) (lf 1843361)) (node (lf 127008023109831) (lf 100059182432300) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789605) (lf 1117018059967332424) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7453367388276404027404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 117657073008668) (lf 8781505945485701529622) (lf 9740061023700435124228)) (node (lf 1400875) (lf 4832264220) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 112155286896692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411994831) (lf 8855419057754612645974) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 117656804573236) (lf 7969741127546529169444) (lf 9731940489)) (node (lf 12282388627) (lf 1008926169741606940) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1026920777310076982) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 7305577260705321746440) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738724379) (lf 116557292929096) (lf 7453376411968333201450) (lf 50031738724379)) (node (lf 97322144410151951708749891) (lf 1116985074618155048) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451359) (lf 1035951066443415610) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 1080963973643681836) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 8855392030659290234956) (lf 16577781959) (lf 16577781959)) (node (lf 3342687) (lf 7010438369321756573716) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7969714097152671875092) (lf 1204357)) (node (lf 1368103) (lf 1117018061242564708) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1035944469373550636) (lf 1679437) (lf 1679437)) (node (lf 16712081577) (lf 8855473095452583051340) (lf 16712081577) (lf 16712081577))) (node (node (lf 80999653353768227677749252) (lf 819747494782369803) (lf 7674566195271317061658) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1053942375476805660) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1026937269984591924) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 9150593986731289870426) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 891802892481642532) (lf 10403111059)) (node (lf 1107989974220161190) (lf 1117019159478976540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210438565960) (lf 8855401025763917086774) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 738665111987978248) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1008918476045942860) (lf 7453376422963449479230) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 8043735271623384268840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101264032) (lf 981901273039798344) (lf 15101264032) (lf 15101264032)) (node (lf 3277113) (lf 693631314737446924) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 7674755343157132083220) (lf 2483101701)) (node (lf 127005875298467) (lf 92362466721820) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1144037459110920236) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 8486484175180238897236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 1116985075893731368) (lf 7969903251635556663322) (lf 647215)) (node (lf 16040452267) (lf 126450682888220) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1080983764853276724) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 9150621011627589025888) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777031044682629126) (lf 1035927978913873974) (lf 7969849215037097885734) (lf 10256777031044682629126)) (node (lf 1414164371814563866) (lf 1116985074618040360) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087627) (lf 8634112154473037873206) (lf 6376087627) (lf 6376087627)) (node (lf 3227925) (lf 7305766411889671651336) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1035944471588290644) (lf 8781587035567761784900) (lf 1318945)) (node (lf 56630151028807) (lf 8412724196293774934056) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 1008926169741606984) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7305658327697637818380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 92368305192988) (lf 7969741119849947774998) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 4832198684) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 1026920777309929524) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 8855473099850629562452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 136347495268363) (lf 7674755349754201849888) (lf 7600842271574581133446)) (node (lf 132503030849705) (lf 1008922871206674460) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1144046255204073524) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 9150666053121420951658) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563860617) (lf 123154631229498) (lf 7969930279830390702118) (lf 14563860617)) (node (lf 140200551833759) (lf 7527091329569755938856) (lf 140200551833759) (lf 140200551833759)) (node (lf 696397) (lf 963886874261880890) (lf 696397) (lf 696397)) (node (lf 3293473) (lf 7969930263337716285448) (lf 3293473) (lf 3293473))) (node (node (lf 2885984291) (lf 1080981567373705302) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 117653515960364) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 1117019159478976584) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7674737324360576057356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205152083120300038) (lf 123154631229468) (lf 882787996645490710) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 123151745187868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 123151745351732) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 8855446079352376918102) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 125351036878859) (lf 7674611236765148987428) (lf 10805715081)) (node (lf 1387137825643986964) (lf 1080983764853276700) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 972895731106496662) (lf 1144014369366540342) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204243271870) (lf 7305586267904576503816) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590831888008332066826) (lf 123154362794056) (lf 8781559999676346351658) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 981877083783888936) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 1053967664244621370) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 7674512144379207122956) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 1035951068658057312) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 136347495383084) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 8265105227498765598796) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 6051225691885624573972) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 7453178241490100633620) (lf 286725)) (node (lf 88253503491431971867082756) (lf 1117015860944044043) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 131948912115756) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805189808295) (lf 8486484170782192386124) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 131950724382748) (lf 7674755344256643710998) (lf 1138699)) (node (lf 1053937981793255562) (lf 136347495333916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 139646433034292) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762365821102) (lf 9150611998930776129622) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14027202705) (lf 136348502523956) (lf 7969786163542802956324) (lf 14027202705)) (node (lf 3691307031) (lf 1053965465221333020) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 7896161326730020814902) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 126450682888203) (lf 8781505959779352690736) (lf 981871590588432522)) (node (lf 15235375299) (lf 1080956277062434856) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1144046255204073530) (lf 6510338129) (lf 6510338129)) (node (lf 3211569) (lf 5903633720499123699724) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3441009) (lf 7305658332095684329492) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1117019160485757030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167947789) (lf 1035945568885194796) (lf 5167947789) (lf 5167947789)) (node (lf 136355549839528) (lf 9150666036628746534988) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 918813498284261508) (lf 963862688294420520) (lf 7453232287984164061210) (lf 918813498284261508)) (node (lf 4228243499) (lf 119852807700508) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1144030862041055284) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 9150621008329054142554) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 963870381587218443) (lf 6494019617145101828134) (lf 7748434236364146507923)) (node (lf 8120623157) (lf 1117024657037197340) (lf 8120623157) (lf 8120623157)) (node (lf 14564384981) (lf 9150566945342316298294) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117004867103031372) (lf 909831584642318398) (lf 4228112411)) (node (lf 117111747289221) (lf 9371900844932887904296) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 1080980466318344264) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7305631306099873546252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 693636812295585814) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 954855485616750620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1080990361923141676) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 8486511196778003169364) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 100064886702124) (lf 7305649331493499338784) (lf 1433745)) (node (lf 1450033) (lf 963882476215304220) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1053965465221333044) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 9150666047623862812768) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282224791) (lf 1080963973643681803) (lf 7674728331454972461094) (lf 12282224791)) (node (lf 69823216705567) (lf 918826688061014056) (lf 69823216705567) (lf 69823216705567)) (node (lf 14698561690) (lf 9371999931821271629878) (lf 14698561690) (lf 14698561690)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 1297089471455674384) (lf 1117009263874179083) (lf 1071965570348073030) (lf 1297089471455674384)) (node (lf 56630687948871) (lf 8486529186987256873000) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1026943867054456904) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7969759128750899150860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 100064618266652) (lf 7453250300183650320406) (lf 581639)) (node (lf 11879653543) (lf 125351036813340) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 4832313396) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 9371999948313946046548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957261) (lf 9060171828) (lf 6272640672762163413028) (lf 5435957261)) (node (lf 16174686353) (lf 1117009263874179100) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1053942375476838454) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 5903588682303826657288) (lf 2039929) (lf 2039929))) (node (node (lf 87970997764232) (lf 131950724382778) (lf 7305703380186586021930) (lf 87970997764232)) (node (lf 1450145) (lf 8412535045109425029160) (lf 1450145) (lf 1450145)) (node (lf 69825498701915) (lf 1144030862041055290) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 1008926172627337306) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 139646432870444) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012120989734) (lf 1117024657037197384) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490135) (lf 936825694615896076) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 6051252713483388846100) (lf 548875)) (node (lf 125905424130181) (lf 1035953267681312868) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314784459) (lf 1008918473160097836) (lf 129207314784459) (lf 129207314784459)) (node (lf 15504023721) (lf 8634085144969901506636) (lf 15504023721) (lf 15504023721))) (node (node (lf 614411) (lf 136348770959388) (lf 1071939182069006358) (lf 614411)) (node (lf 26941055131661) (lf 918834384642424860) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 1008918473160097844) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 9371981935014948159574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 139646432870411) (lf 7453367401470543560740) (lf 1812111379)) (node (lf 105015642841239) (lf 1035953265466703900) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 8634031089679745056822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 6125057697579801018376) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 136348502523976) (lf 7453376415266868084784) (lf 15944730714125)) (node (lf 46734412128323) (lf 8043699242826365239336) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 1008918473160097864) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 6125012663782550487052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3391859) (lf 6494019607249497178132) (lf 1335443)) (node (lf 100616656707747) (lf 1080992562758418538) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724033677) (lf 1008926169741606956) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 8412679184486756958292) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253969) (lf 1026913083346157608) (lf 765696605356900378) (lf 253969)) (node (lf 7449600047) (lf 136347495383068) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1035945568885194804) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8486529217773582450784) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 7674611237864660615206) (lf 10182981046450943836164)) (node (lf 171531867439144) (lf 92363808931880) (lf 171531867439144) (lf 171531867439144)) (node (lf 136904298930389) (lf 8855446061760190873654) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 7305676339897124077576) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 981901276328181844) (lf 972881979425620030) (lf 6375858207)) (node (lf 954875284410613892) (lf 8855401018067335692328) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024067) (lf 1008923970718318664) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 6125057699778824273932) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7305649325995941199894) (lf 13221568645)) (node (lf 22542605918217) (lf 1053934678895296540) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 100059450884148) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 9371954912317672259668) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 116557561364524) (lf 8781415878990712094752) (lf 1695883)) (node (lf 62125695672361) (lf 1035940071326973980) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 1080989262411497524) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986667575) (lf 8855473108646722584676) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1144014369366392843) (lf 7969885243834116915238) (lf 118209782145171)) (node (lf 11732696719070564040734) (lf 1008898681950601256) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 794715) (lf 117653516124218) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315))) (node (node (lf 15100813471) (lf 981902375839809622) (lf 972891875030270032) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 9150638995239772962856) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 1144037459110920264) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7969786150348663422988) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 112159514787868) (lf 7453340372176197894166) (lf 1630343)) (node (lf 11342749833) (lf 139646432804892) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192777) (lf 125351036928052) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 8265123247394833252438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288604689) (lf 4832264203) (lf 7305658340891777351716) (lf 3288604689)) (node (lf 3959857203) (lf 1080981565829988380) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 954863182198407222) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 5682263782215928414216) (lf 2089087) (lf 2089087))) (node (node (lf 118757994430600) (lf 139647037456442) (lf 7453340383171314171946) (lf 118757994430600)) (node (lf 5033730115) (lf 9371765736944066543656) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 1008926169741606970) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 1053962168901124186) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1026920777309929516) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 8412670172889455689804) (lf 16577847527) (lf 16577847527)) (node (lf 3162463) (lf 6124994653782087483412) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 7305631310497920057364) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1080989263955099748) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634004080183119200394) (lf 981901273039798316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081637) (lf 8486529206778466173004) (lf 16712081637) (lf 16712081637))) (node (node (lf 1663115) (lf 92368036855848) (lf 7231844337501482516506) (lf 1663115)) (node (lf 1351104630041640972) (lf 1008906378532012060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 963886874261880884) (lf 5839167571) (lf 5839167571)) (node (lf 202317723467824) (lf 8486511200076538052698) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403094675) (lf 100064618414134) (lf 7453376408669798318116) (lf 10403094675)) (node (lf 135802505322647) (lf 1144039658134208540) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 8265105215404137693238) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7453223270889304653832) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 954875280517398604) (lf 909823888060923952) (lf 2214830093)) (node (lf 55531042054213) (lf 9150503887250951602216) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 1117004865827602504) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178809) (lf 7453178237092054122508) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3375481) (lf 7305793440084505690132) (lf 1089541)) (node (lf 127005875314855) (lf 1144050653854679160) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713499443340) (lf 1053965465221333036) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411962059) (lf 9371909876321398472788) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 1080956278606266408) (lf 7453376403172240179226) (lf 385035)) (node (lf 16040468655) (lf 119852807815196) (lf 16040468655) (lf 16040468655)) (node (lf 5704933445) (lf 1008926169741606964) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 9371972933313251541088) (lf 1728691) (lf 1728691))) (node (node (lf 116558232961156) (lf 1026920779659116598) (lf 792724800190939174) (lf 116558232961156)) (node (lf 32439015923739) (lf 1008898681950535720) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 8634103147273783115830) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 7453277314084833198088) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1008922874092453972) (lf 7674755369545411149892) (lf 10671579287)) (node (lf 1026937276964839556) (lf 8486484150990983086120) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789635) (lf 1080981565829988424) (lf 15369789635) (lf 15369789635)) (node (lf 3457347) (lf 7674584201973245181964) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 3288670245) (lf 3490021404) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 963870381587218484) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 9150611997831264501844) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 126453166161964) (lf 8781532972581023940640) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 1144026463994478620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 1144040757645852724) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 9150639029324633423974) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 117657073008698) (lf 7969903258232626429990) (lf 14563860629)) (node (lf 17114325175) (lf 1144006672784982056) (lf 17114325175) (lf 17114325175)) (node (lf 794709) (lf 954875276826345530) (lf 794709) (lf 794709)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 1026938372113596502) (lf 15100813457) (lf 15100813457)) (node (lf 963883583311200390) (lf 3892740140) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 125909316706469) (lf 1144039658134208584) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 7674728317161321299980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861532) (lf 7305793441184017317910) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 112155286732828) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553901283135817486237712) (lf 116553870278708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994799) (lf 9150566962934502342742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 119855827861556) (lf 747687704405524516) (lf 10805715085)) (node (lf 100067571941522) (lf 1026940568519524380) (lf 100067571941522) (lf 100067571941522)) (node (lf 118211661586583) (lf 1035927976699035702) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563509310) (lf 7453151213295266594824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437673615379) (lf 116557561364552) (lf 8781541985277836836906) (lf 32437673615379)) (node (lf 13356277955) (lf 918826688061177896) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1080987063388209210) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715))) (node (node (lf 55528357404707) (lf 1144034161448697946) (lf 55528357404707) (lf 55528357404707)) (node (lf 12101460469257547055112) (lf 1116992771199516716) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 9150539935839179931724) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 7305586274501646270484) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 8781370836397368541204) (lf 1335429)) (node (lf 56628003282983) (lf 1144039659006836836) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921925) (lf 1053958868151468076) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549855972) (lf 9150621000632472748108) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000833945388945089052676) (lf 92368305340456) (lf 7969714100451206758426) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1080963973643681820) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 1035944469373550644) (lf 6107586627) (lf 6107586627)) (node (lf 16174948529) (lf 9371954915616207143002) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 8781541981979301953572) (lf 12013723795)) (node (lf 1107989974220161174) (lf 1144040757645852700) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900403601495457864) (lf 9150548930943806783542) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1026932874287022156) (lf 7674737351848366751806) (lf 2214846487)) (node (lf 117111747289283) (lf 8265096200508301541416) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 1008922871206674504) (lf 15101198496) (lf 15101198496)) (node (lf 3309881) (lf 6051252709085342334988) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 909808494898135060) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 819747494782369820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 1035953265466703916) (lf 5436465223) (lf 5436465223)) (node (lf 130857656139978) (lf 8855419056655101018196) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81605370723245044590002182) (lf 1144006672784883723) (lf 909811793433018394) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 131948912115740) (lf 12819226791) (lf 12819226791)) (node (lf 5704818709) (lf 1117012562409111604) (lf 5704818709) (lf 5704818709)) (node (lf 8121147495) (lf 9371981940512506298464) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238822162438) (lf 1035927976698888203) (lf 855775194974240806) (lf 10256777044238822162438)) (node (lf 1414162721943142426) (lf 1144006672784916520) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 8855473083357955145782) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7453340364479616499720) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777233) (lf 1035944469373550603) (lf 7674755370644922777670) (lf 53328528777233)) (node (lf 56630687899719) (lf 8486511172588747358248) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 1035947767908483144) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7453232280287582666764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 9328492572) (lf 747680007824130070) (lf 1105927)) (node (lf 97318121824421) (lf 112155286667292) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523156041) (lf 1035927976698888244) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567638062) (lf 9150621005030519259220) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187857) (lf 136348770959404) (lf 7969903254934091546656) (lf 1187857)) (node (lf 16174686383) (lf 1026937269984591900) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470535) (lf 100060390441014) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 9372063010803357253738) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 125353654517818) (lf 936839988267057190) (lf 10805747849)) (node (lf 1144019320927797406) (lf 7822239234749645635624) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 696349) (lf 1008922871206674490) (lf 696349) (lf 696349)) (node (lf 3195173) (lf 936823495592640520) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 1117010364392734806) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 123151745187884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 1144040757645852744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7674755338759085572108) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9731907717) (lf 125353654517788) (lf 7453376400973216923670) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 125351036878876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 125351037042740) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452463) (lf 9150593984532266614870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 126452897726516) (lf 7969759141945038684196) (lf 11879456905)) (node (lf 1499191) (lf 1117012562409111580) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 7822338321638029361206) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114775742) (lf 7453160220494521352200) (lf 17114775742) (lf 17114775742))) (node (node (lf 85232590957989897410068490) (lf 123151745351691) (lf 936842187290312746) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1008898681950765096) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664121374) (lf 1144039658134208570) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440941) (lf 7969660049559096819724) (lf 3440941) (lf 3440941))) (node (node (lf 55528894308389) (lf 1035951066443415563) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 116553870278700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 8486466156383682871372) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 6125012668180596998164) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 7674539170375017906196) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1117015862219309152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509478091) (lf 136347495497772) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 8855419052257054507084) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 136347495137287) (lf 7969903249436533407766) (lf 106507)) (node (lf 128654538793098) (lf 139646432870428) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 954875276826345524) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762097385646) (lf 9371972927815693402198) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252833928) (lf 136347495333899) (lf 7453340379872779288612) (lf 7674638256168252833928)) (node (lf 7986405415) (lf 1080987063388209180) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348821) (lf 8043735279319965663286) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 7453178234893030866952) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 128652189450312) (lf 7453367408067613327408) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1116985074618269736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 954875276826345544) (lf 6510338081) (lf 6510338081)) (node (lf 3244337) (lf 7231799293808627335180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3457393) (lf 7453232284685629177876) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1117019159478976523) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 1080981565829988396) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 9372026965513663807564) (lf 1925227) (lf 1925227))) (node (node (lf 112159850864778) (lf 1008898684568207400) (lf 747682206847385626) (lf 112159850864778)) (node (lf 7449468971) (lf 123151745237020) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 981902372551442484) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 9150639022727563657306) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 963870385144250422) (lf 7010528451209908797478) (lf 1220629)) (node (lf 8120623145) (lf 1144046255204073500) (lf 8120623145) (lf 8120623145)) (node (lf 136904298930391) (lf 8412724203990356328502) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 963886877550231636) (lf 8781560010671462629438) (lf 6375596059)) (node (lf 125907840311429) (lf 8265105207707556298792) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 1117009263874179144) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7453205258689818394636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7305631311597431685142) (lf 9463472261)) (node (lf 1384489) (lf 981877083783626780) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 1144040757645852716) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8634085149367948017748) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 9328607276) (lf 7453223284083444187168) (lf 1695889)) (node (lf 26941189365801) (lf 981896874993221660) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307415701) (lf 1080987063388209204) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 9372026976508780085344) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429708439) (lf 1116992772206690358) (lf 882796792738512934) (lf 14429708439)) (node (lf 69823216672799) (lf 954855485616848936) (lf 69823216672799) (lf 69823216672799)) (node (lf 14698496154) (lf 9372062982216054931510) (lf 14698496154) (lf 14698496154)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455658000) (lf 1117009265149542484) (lf 7969930299621600002122) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 8855464068462118993960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542276) (lf 1035951066443415624) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490121) (lf 8781415867995595816972) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 100064886702108) (lf 7305703369191469744150) (lf 1122439)) (node (lf 11342766217) (lf 128649974349852) (lf 11342766217) (lf 11342766217)) (node (lf 53331750395977) (lf 116553870164020) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 9150666041026793046100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731785) (lf 3892740107) (lf 6494001601647080685604) (lf 2214731785)) (node (lf 1080961229026295952) (lf 1144030862041055260) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151174) (lf 1080963973643714614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 6051162634893771505672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118757994446996) (lf 136348502523962) (lf 7453277332776530870314) (lf 118757994446996)) (node (lf 12752126112) (lf 8486322021404397453352) (lf 12752126112) (lf 12752126112)) (node (lf 69825498701911) (lf 1008923970718318650) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1026940571136852058) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 100060390408236) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 1144046255204073544) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 8781623033578455236620) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 6125039689778361270292) (lf 286739)) (node (lf 92370051022980) (lf 1035953265466703883) (lf 92370051022980) (lf 92370051022980)) (node (lf 129207314800843) (lf 1035940071326973996) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081639) (lf 8855446073854818779212) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155211) (lf 139647037456412) (lf 6051252716781923729434) (lf 1155211)) (node (lf 24741897609229) (lf 954863182198259740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 1080976068271767604) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723713616) (lf 9372026971011221946454) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570207763) (lf 100059450884107) (lf 7674728330355460833316) (lf 5570207763)) (node (lf 100617327796375) (lf 1053967664244621340) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 8855392018564662329398) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163))) (node (node (lf 1946378261) (lf 136348770959432) (lf 7674737344151785357360) (lf 1946378261)) (node (lf 55531042021443) (lf 8265060171711282511912) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510223393) (lf 1026932871938015304) (lf 6510223393) (lf 6510223393)) (node (lf 3424565) (lf 6272586616372495335436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3424627) (lf 7453250299084138692628) (lf 1597587)) (node (lf 127004935774371) (lf 1117021358502264843) (lf 127004935774371) (lf 127004935774371)) (node (lf 114362968260804) (lf 1035947767908483116) (lf 114362968260804) (lf 114362968260804)) (node (lf 1630363545429098538) (lf 8634040113371674230868) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385041) (lf 1035920282332479528) (lf 7453277323980437848090) (lf 385041)) (node (lf 11879702699) (lf 139646432919580) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1080981565829988404) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 8634103170363527299168) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1008906381149601846) (lf 7305703377987562766374) (lf 10182981059645083369476)) (node (lf 171531867422760) (lf 918826688060948520) (lf 171531867422760) (lf 171531867422760)) (node (lf 15101272277) (lf 9150593966940080570422) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 7453250292487068925960) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1008922871206674439) (lf 1071961172301561918) (lf 10805829787)) (node (lf 1026932878448541828) (lf 9150548923247225389096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913024035) (lf 1026938369496236104) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 6272631652368769122316) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 7453223278585886048278) (lf 10000375941)) (node (lf 3288670247) (lf 1080956277062172700) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 100060390408244) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 8486529211176512684116) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302663) (lf 117657073008684) (lf 7453277327278972731424) (lf 1302663)) (node (lf 62125695672337) (lf 1053954470104891420) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 1117018059967332404) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114800375) (lf 9371981942711529554020) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026205551422750854) (lf 1144014370239397942) (lf 891803991993270310) (lf 7896026205551422750854)) (node (lf 96114251522628260181950494) (lf 1035920280117477416) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 745557) (lf 123151745351738) (lf 745557) (lf 745557)) (node (lf 3277083) (lf 7674737322161552801800) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 1008923973335646294) (lf 8781623070961850581072) (lf 1319057)) (node (lf 98531217821735768159698950) (lf 9150666016837537234984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848296484) (lf 1053967664244621384) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260747) (lf 7453340366678639755276) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 116557561364508) (lf 7969849206241004863510) (lf 1122313)) (node (lf 11879653513) (lf 100059182432284) (lf 11879653513) (lf 11879653513)) (node (lf 62127843385361) (lf 131948912001076) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735727) (lf 8412697199984778100822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436088337) (lf 116557292929076) (lf 7453232293481722200100) (lf 5436088337)) (node (lf 3959873587) (lf 1117010363385823260) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 963870381587365942) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 139647305891898) (lf 8781505956480817807402) (lf 1269787)) (node (lf 5033746499) (lf 963862685005856808) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 1080983764853276730) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1035927976698888236) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 8486457149184428113996) (lf 16040911047) (lf 16040911047)) (node (lf 3277151) (lf 6272568606372032331796) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 7453205263087864905748) (lf 1106053)) (node (lf 125355399856260) (lf 1080989264223535204) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 1008922871206674476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175112361) (lf 8855464088253328293964) (lf 16175112361) (lf 16175112361))) (node (node (lf 1155085) (lf 92362466721803) (lf 7305631313796454940698) (lf 1155085)) (node (lf 1351106279510409228) (lf 1026920777309929500) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933443) (lf 981901273039798324) (lf 5704933443) (lf 5704933443)) (node (lf 16175194321) (lf 8634085152666482901082) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 100060390408203) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 135801968320663) (lf 1053968763756265500) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 8412679167994082541622) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7674584199774221926408) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 963882479772155980) (lf 8781560002974881234992) (lf 1946329101)) (node (lf 55531042086981) (lf 9371864816135868874792) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101264080) (lf 1144026463994478664) (lf 15101264080) (lf 15101264080)) (node (lf 3211577) (lf 7674539165976971395084) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 3408249) (lf 7674728321559367811092) (lf 872488965)) (node (lf 100617059360931) (lf 1144050654123114616) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968211596) (lf 1080987063388209196) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411962027) (lf 8265123246295321624660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 1080956277062172683) (lf 891797394923503642) (lf 385055)) (node (lf 11745452199) (lf 123151745351708) (lf 11745452199) (lf 11745452199)) (node (lf 5704933397) (lf 1026940568519524404) (lf 5704933397) (lf 5704933397)) (node (lf 135255098540210) (lf 8634112177562782056544) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 1026920777309929483) (lf 8781442903887011250214) (lf 1237015)) (node (lf 1414164371814629418) (lf 1035920280117411880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 8855464076158700388406) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7674638242969750470664) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 1026937272333533268) (lf 7969930296323065118788) (lf 12819095707)) (node (lf 1630279) (lf 8634058103580927934504) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1117010363385823304) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7969732107153134878732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 9060286475) (lf 7453232285785140805654) (lf 13221666949)) (node (lf 26940786647049) (lf 100059182366748) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 981884780365135924) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 9371972926716181774420) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 128652189450284) (lf 7453376406470775062560) (lf 1695903)) (node (lf 11216124826914795094032) (lf 963886874261880860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 1117021358502264884) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 9150666050922397696102) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805764233) (lf 119856096297018) (lf 909818390502785062) (lf 10805764233)) (node (lf 17114325167) (lf 819747495050919976) (lf 17114325167) (lf 17114325167)) (node (lf 794701) (lf 1117004865827602490) (lf 794701) (lf 794701)) (node (lf 3244321) (lf 7674755336560062316552) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1035945568885194763) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 4832264236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 1053968763756265544) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 7969876222341210996748) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 123151744991239) (lf 7453367393773962166294) (lf 79791760605864921497911300)) (node (lf 58827026571307) (lf 116553870114844) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553901350691461298454544) (lf 117653516124212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773485263) (lf 8412724221582542372950) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 119856096297012) (lf 7305676355290286866468) (lf 11879456909)) (node (lf 3557187621) (lf 1035947767908483100) (lf 3557187621) (lf 3557187621)) (node (lf 135804116066455) (lf 1080963973643829302) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310388927) (lf 6124994647185017716744) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738740763) (lf 117656804573256) (lf 7674755355251759988778) (lf 50031738740763)) (node (lf 13624713411) (lf 954855485617012776) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 1117015860944044090) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275619) (lf 1026943869403299936) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039078920) (lf 1144014369366392876) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 9371900864724097204300) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 6272631656766815633428) (lf 1597573)) (node (lf 56628540153895) (lf 1053968763756265483) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 1080980466318344236) (lf 44535388921869) (lf 44535388921869)) (node (lf 131956832239784) (lf 9371981929517390020684) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 81000834017446539126980612) (lf 92368037019688) (lf 6125057707475405668378) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 1116992771199516700) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 1053958868151468084) (lf 14430150867) (lf 14430150867)) (node (lf 132507124760752) (lf 8486529214475047567450) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161207443) (lf 954863182198259723) (lf 7674755351953225105444) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1080992560946429980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987498056) (lf 9371909859828724056118) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326217) (lf 7010510420318724866056) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1026932874555457612) (lf 7969885257028256448574) (lf 4228128799)) (node (lf 125907840311491) (lf 8412670153098246389800) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709555343520) (lf 1026937269984591944) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359035) (lf 6125039685380314759180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 5903651740395191353366) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 92362869375004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 1117018059967332396) (lf 6376005711) (lf 6376005711)) (node (lf 130857656139946) (lf 9150566961834990714964) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187979) (lf 1144006673658003496) (lf 8781559990880253329434) (lf 1187979)) (node (lf 16040452263) (lf 136347495497756) (lf 16040452263) (lf 16040452263)) (node (lf 12544182333624451366932) (lf 1144034160575987764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 8855491120846208843872) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044239291965446) (lf 1053942377423388726) (lf 8781505954281794551846) (lf 10256777044239291965446)) (node (lf 11584834533905444192282) (lf 819747494782468136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287405265141786) (lf 9371981917422762115126) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7674701293364533772296) (lf 3211543) (lf 3211543))) (node (node (lf 1297054836638056464) (lf 1053958870366240852) (lf 7969930297422576746566) (lf 1297054836638056464)) (node (lf 47834057990211) (lf 8855446054063609479208) (lf 47834057990211) (lf 47834057990211)) (node (lf 15772442819) (lf 1053962166686400584) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 7674593209172499939340) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 9060122652) (lf 8781397859094644441110) (lf 73735)) (node (lf 92919941079177) (lf 116553870049308) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 1080963973643681844) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332299202606) (lf 9371981933915436531796) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1140957193) (lf 139647305891884) (lf 909815091967901728) (lf 1140957193)) (node (lf 11879653521) (lf 1035944469373550620) (lf 11879653521) (lf 11879653521)) (node (lf 52232641470487) (lf 954863182198292534) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781943) (lf 9372063014101892137072) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942549) (lf 126450682773515) (lf 972868785286086694) (lf 14563942549)) (node (lf 1564849) (lf 7896026211044618059816) (lf 1564849) (lf 1564849)) (node (lf 630813) (lf 1053958868151468090) (lf 630813) (lf 630813)) (node (lf 3227941) (lf 972852292611670024) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 1144031962157006934) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 125351036878892) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 1080992560946430024) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 7969903243938975268876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520453) (lf 126450682527755) (lf 7674737329858134196246) (lf 11342520453)) (node (lf 90068884532267570048622602) (lf 126450682724380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132506252353741) (lf 126450682888244) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 9371954913417183887446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940553) (lf 126450682724363) (lf 7305703376888051138596) (lf 14026940553)) (node (lf 3691405351) (lf 1144034160575987740) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 8265060179407863906358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114710206) (lf 7674521149379438624776) (lf 17114710206) (lf 17114710206))) (node (node (lf 86871821664394) (lf 125353386082376) (lf 8781587021274110623786) (lf 86871821664394)) (node (lf 14161600707) (lf 1026913080728682536) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424395685918) (lf 1080990361923141690) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457325) (lf 666609716973174796) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 1053965467167572064) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 117653516124204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 8855401037858544992332) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 6272586620770541846548) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p35680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b414e80e904a24d860d1935f860a49aa3d5c76710661eaa9aec2531e694d6e180830320ad4d660d4926a8fa31ec43e8474990861d229abc10b02714d56017801b0761020e0338082a40f012c90353538362036a9a8c14302494d3e0ef8212a4f349e414051ef812647ba999c06326654d36078843f01791cc639880bca5f7018c97d534b81fa008c00e9344a69304149a3c45101b54d161378082a6871a3423a53418f761c52970c06b25c14cfe97781c4a67b0dbc98a533b80be094c039800504454a3e94780bca6730a8c92e5337820a4cd23e5c8450f954cd604982af01b54cce180822aa5231bbc2c047bd817a4a4409d472f817a1cac397884310661c543de8075000e0f1a998c31106b9106604a8418a65f01ac15880daa57f01ec95f81c4a65306940449328a65b0c0492e532b861249aa994c11106124aea993c281001e05e2992c6491bc54c8e2c1857ea6434af43b9531d8876017c1b7931ca63f017c98ec3e707914c6698c80bca6371f4c23a53198e5e4af403b52db80be00ec0ed92db05011cd639a80bca62f017c09d53158c52100a901c58d24051c2e02f870aa6270a2c16853118e5602f292fd25f04494c0e98180bc905b211c41686a8a61f017c126803b00e54c361998348a6174af43c3530981ce094414e926aa60f0664982526b80be4a743f8876b0446003c002926aa53b017c38e874525394a3e9478228a60b1bbc1a653038e621eb640d87aca6031a7417352ff8b1a4bf605e926fa4de071297dc1110346022c199830902f21d3697992930e994be63f887768f6f20cc3db47c38f621f0a97bc1e1041d1cb639680bca40702f423b92030e554bd695f81bea5e7044409c427b866609ea927c06b249d4bc6045827a8f43211c3d052efa5261d5a976c81b0ee94bae282859aa5d3019c02480fd01054b9e13e92e581364b8e3bb87f10e514b862fb83daa5bf023c07b92aea5bb074c2d0470f8e1e1f6296dc777002a1fc438652d9856208f2927c2b1249d1fa642387e8a5af4a4c3b94839907620e2429c73301791f963f287f710a5486e3b7921b05a14b5611a831aa5a71b142b386f4a5a306dc1ae52cf85de0d0c19c52cd81ea4952424c84b109248ea965c45301b54b260799288a58f018c3988769017a19641155279817a49e43b852c590861dba961c1dd0bba08aa960c8330ecd4afe3ab92bd90661c6295bc06304a24ada95dc061017a4a440a0479f90961e7a95cc0d706b94ade01c8072a56b211439152b3a3c61fe2958c5c924cb1aa493287f8a55f014405152a18116018c0ee92a104fa1d94956c8450ee14a3e9478766a557018c9505289811e011c05147118c962c72387c0bd0e221cd2382c7630ed61c1438787150f824a22954c72f01791c2e05e872b0e5e1c1438587150f7a4a269448076a54f0dac05e83c90e5e4a9641987bca5471dac3f887c0a5430774112529f86de13941e7474180c203a412d80bd0e561cbc382870b0e2a1d0494ec073000604e294dc04b24094a6604d82d10e461e164228784a52f025422780daa52b4a4405e528da51a02f2949c8330e814a463a0928f90661cba946c7312517485409c47898e1e1e22944c0070791495604792548e7b210c39e528780c200ec073928580e6495e05e92570e294a0e40d874ea4cf499c3b15281834604e293fc8430ec549f6422874a8f77210c3dd527b817a1d2c93cc8450e5949de045829b01da49ca93ac063049e088c0df876310861d4a939c1bf24e302f4937d2570ea506060488180a4db1d0c40d8768a4d704e403992698e7a499e42187148e73211439c5265909620aa10cc0930431498e387876aa4c32134407c847101d497e3b580bd0e1e1cca10cc2b9050d0846108801d043149760ee8222a4b70b4492cc0bd0f06495e421872aa4ab013c0515253818603141ae525180d60af4927c1df0479209e03582bd03be08fa389c713104d493635d86f323cb4794373524b803e00c41075249809a47da923c45b085d06160488184a48b148c375524383d207ac35b5241810205aa91fc149063d48f635e86e6a4771aec37a478d908e1e3291cc6c9077a139a91bc6d50dd520be41786a8a46b120c34f52338d9e1bea918c7db0fbf212c3ef522fa4561ada3c7c83b0f1d48b617282dd01b548ae016802f0b8548a615c8282a44f0adc1425225874610ba911c40d085d1246378868f1092212c4104487890e031c248518b803600bc1d64fd79fae0a448c5522183c20a0a90fc09508aa0df420c521d8ec6486e4218782a43301b41eb86dd07a9485e3df921590361d0a2f9c3d70bd217cc35b5213819a034c01941e583c6079435b44fb8dba13ec036845507ad4846036845507a91fb642187eca41f1b3c375520d8c4a482e30f92098da21baa903c06701fa09a4041520580ce09b4041520390861f4a900c2b50d0d140628086ad09f547fe27e84fb0dba47f28f9c09506ee47ca8fec45123f701b41ba83d6a3f3114424751f780ce03fc04151f580ce11441eb51f3884e113c20951f188a20f528f7c2bb050d47b60f38282a3d720dc3fdc8470ff547a635a86ad046a0c7a8f3c60323b9479641a91e3909621228f0c5330dd5477e25184a5006547760f382b70489476e286846723a947668ec8cef0a3234528ecc50f0a2233c28ebc46908da38428eac3bd07e5) (ReplayFast.packedGroup 6 0x5ea0bec08902f90f2e03283ca879301941e4409b810e026a1ffc08d07fd0f1e03283c6879f01941e743cd80ca0f32113c063044d08ae031822a844b018c112422980c608a20a0c061028104ee030813a827b018409e413f80c204fa09cc06102710ff604683fc88030234200409d810e0272140c08b0501100e0468402901b20ec4174809907620223f0c83b0fc11ff641d87fc8ef7211c3bd470990661c223ccc8330f311d7e419875e8e7720cc39d47f790864c42381c8430e051f2642188168f67210c3e447a78f661e9a3c9c7b30f251e063d987808feb1fdc3fa47c78fee1f1a1b9c82906e5202e4148812900b20a440547c590521f123ffc8290ffd1c36425870c8fe7212c40647f1909620123d8c7b1103d1fbe3d887f28fb31ec43ec47eb8fe220723cec7f10f391d863f887608fcf206c3f747b590361f9a3cdc81b0f351d6640d87588e0f2114383475d908a1d72354c8310d511c3641586a88ac31fac2b043738f6a0dca00ac70d00291c2638480148e0f1c1c00a47038e0600522b6c0e700be15b2910c333034a0a941a4521b80c64ce2908c11100c24a028fcc19b24b947c622892e0a3db01ac96c51e78da649128eec093244d460e04992288eef024c910476f80da47c23b3c0ff23f1104e04a84128153023c054476380d6479a11ec06b0479105604a8414882f025420b424580d60912120c06b048108fe035823e848701ac121428381260a0a142c09305090a1e04982868e87024c8f6428981260a221ebc06d07ad053e034814e814b023c05240a7811e029a0bfc09102fd060e048818287b301b41ec43db80da0f6a1eac06d07a91cae1be92108e4703fc94d446180d647721dfc2c1259502f61df80bd08c244e238cc0ed03364cb2230c36722da0774858808923060a740a8903308c23f3c071828d007e06349734461a1620544819916d03ba02248c1829d011e03d40ab8f3d01d24adc38a88430ede09f414592af220d09fe2a7812c817b0efc97787630ece0a7c05e827f214a3c1c7ca90ab21320944043828d03ba09f43a1928884ff069413f806308c23cbc7e090cb01d2094401b81890adb4bd4039446181120a7c19981dd05021184128921a88c30a7c78487771dd509fe044829f22563c948648fbd066603a40c48037051a15b205ec27f21563f040a8902f031a44ac797825101d2018c0d2808900720a7c95b87150e2e1c64421884510661cac3918787017a027416b841b08721a2c230936522ed09fe14f808b04fe42947838f9503ba03a4128828d0f5509fe0458151053e0694199827f03ba0a043b98833264d4d8e77a818d1dd509fe0458fbd204e0a34086818d04fe1d3c0bc4763a5de1d8c3b3d0af2262459c0448333055207743b3525d811204340c381788ec74bbc1df925d1e5e1d8c1b352bf8b220fc495f534d8b7e00ca996c18725ea4ada3b1d12b04a203a4031829f011e03d40a8902f06024adc38a88430ec6088c0ec92af21f11dfe414877ea4bb49741b3476785021dcc4198766a6071d2c0df525d81160a7c97783bf260607740a8932710661dcc14083331e0e4014986926724b94c9e14f87678ece4976031830126ba4972986c0e9256d4c0e07a829f25de0efc79290a500be03a41998151204e096c01c80730e2a210c3b78570a5e703d4051c08f01451ea615487718112077419982810ee221143d481a506024c32977c3bf25cb055c1b3477781c60a340c48776a5174a2c0c481871ef14a2e7d3818d202d1dde045833305021ddc3f887290ed6000c04d5289853e45ca90dc77310661d9c031829f265945ce07682d08f57486c13e478586021eaa3b5c08b034a0ccc9b481788ea303ec944474b81161d643aa881b108a1dd43a593268e871e143b8456da5ca09fa1dfc56d077e44e48c190b122da41b408881a3053a018c182824f24ba4a2c3b443bf877e42bc898916720d202240d2833305520774184936c877f0a7c964875125e642ac8328fc1011206940888309013e0efc87c4733834a49bc97781be877f012c184926f0e86206c3b4934c813f038c031806703b20924148804104461dac3b187f110861ccc38687290e8a1e0c05e8015013e050416a8369077e1184269917323e245da979c29f01160774979930320854bce0ee808b00c60a7c1849363061207740458063053e0ccc9798280a6c73e54146827d25e74bcc3b94751853e44ac85290571f7a022c0d2833302220a3413f87770fe21d440bc8189031a43249acc15d204d4d36031829f049e088c0eb81d921f209b410752f390661d9c979530386660a043b988330ece018c14f935b25e7093c92e526f834a018c18492f28adb15b49b190b0a2af4d342c6926e8e9b008401783d68adb4d64898912b1e4a429482b935b0ad915c6045808f0502076c95790ee8adb04440d280e900be0ccc045829f0e9a05f48ab856d257605042b887450f5e0d3a2b6c56f0ada4c0c1a7474d80be1d329b5d2cd204d4d669ad82a926d63c1c857904301d209449ac536b855202240d2936b066607749b6c2810ee221143d4930ca6d74dac8b343dd80da0f729b5c2a9034a4194797926b84a249aa9b4c74f05014d9e2538548a5db199437f474fa5da1d3a9b2c10309151ebe3f887aea4d703a493547ab8552018c0d2930d0f5649729aec24f26b94d8e89c91831e7a)) (q (ReplayFast.packedGroup 6 0xc1404f826d21f1193e0d180e2878b4c6c391917683170c14071c15720c900560c881dd002a0a34071808b049e1eaa00ac191002a3e540c583c50af3068485e43c581da093c82b90a100a2022c9648f07078a401492a80f921724cb4943807300f642ec01e83e721664c5c85a43c581da0a74031930d0e2a1c6c38e87f70eb21e2405181c505ae03e423290b8831700547ca90990322093c3a88f07078a4a648504015832202f400a8f59049e077407693450336193c77587191ef201540c585788c9f093c9ab81dd01da4d140cd81bb009615e40a9928a8af3093c0ee80ed268a0a740319277037e10e43ab875b25821e2495582d70bb61a2c3278fe3058215e43414f59802a06449648f5904a2023c0cd80ed078a40f4027937724aa030406380f9210a4a1c996915700e601ec01e83e720ee05548e55077a09e41dc83e9317210d42168428113223e05548e3511f84a20f1488f80ed239201cc03d803d07d246d48de85d706ea486498a8033098a07928e4c0ed0e361d640e2858b23914dde12892eea65b03b4045829d00c64cb281ec251078a066c38c902300a2028c07c903b207a455e045829d00c6455a7acc0ed049e415c78a80510116066c14e8063014603e47ab91571eb14dd69b2921aa6e70c1490852db851e4b6a9b8c2ed066d4dbe345861e832342940c8912aa6db03e401a803d22aa461a9a4c7f70e6a1c543e19348a6d30fc403d534980ee001c1e3533d887e465299dc4e502814ce606d82c1232d4c6e21f9178a6231fdc98d52f585821a1a2bcc6430b66170410b40158322093c00a44bb86ea0f7200ac19103ba0a6c00a80e9097615e47d3828d006e4bd2890d2bd00e5437621f8fe08af30d8405e44bb89760054074819103ba0a6c05e83c5218e01442bc92ef209206e40899121018a03e486d815521ba0fc403d87150e3a49fc3c4822325560bf42ed814f06ba1b6416b86eb0d164ce430e5121878a431c02880a28e9f05e43a782808af312ec00a83c5218e0144074819103ba018c14d808b017a405c086930d00721c5438b871d24fe4b143f687030e721e2411192ab050216b417e86cb066a4484096849725de20b416b9049100e06e405180c501f20d7486d86ed0d1a177c2a78555087a0f0c2bc90dea24305c405187f701f23d3686d8f45887e437a25dc015032212ec05e481383ca085a394d2bd00ed147622c91fa89774a641e281b303ba0a6c977904f02b205448909023021a4c3401c87150e2e1c6c93f87390f6a088c17e92f30036014c0a7910d09a612ec1f7812f064a14721e2c0e905360a2c9884205a5461dca00ac191002a038c1028fa71dd6055c9ab404386d60f2200ac19103ba0a6c10280151f4e3c24146827d25f21ca499d8fa725164cf480b401583ba018c14d808b26923bac146881304fa176c3b992f925261ca49b481511dfa068c088813b10a6134c1e284391e9a0f741b48375002a010c7a253699dd64d8c99e8ef4a69305749a453658ed21e6c195534982ae4d5c1469348a6af4bbc7c4534983ba0a6c13e92f90e524bbc7fb8f89007e063404d53458116415c3d5828d1f654cf601f809a840b064410292cd1e124cee0a99326840b08149648f08a64f4bbc8244205a5923bd410292991e294bbe1829281a43649b4908419183224324940932725dd4ce60518135015203e49125327848e0954877804b01da066c14d92e31f7a06240df8755256a4ab4146809b000a09f2971c0f301054a060c890c901da4b8c792928100be03b40cd829b0116415c87780512642409c993803d2286028c07c9153229201ec996c7150e361c743fb87590f12071423282d6a6534af403d532780be03b414d808b00e61c5438d871d0fee1d643c480a3038a0b5c07c846522a54c860cd8187007215b298fc5d70421455621680a4a2930fc41f3915522924c5e26385d7262b0dd41d8531183b600ec97ac27d264201ca971c191219203b496492819f7a0624146829b01164a0400287aaa5b701040ed809b25c609f282bc08b05164bd20c8d2db1f7a0a34071819125de0574813818d021a00fc04d87250e764a4c0ab905724220c8c09541919f7a038c146829b0322409c0c6803f250106467de80e3051a0574792803700e61c5c95a8190a613038c146808b25eb076c3d552ef84b63c92973c37b06f21ada970c07324d2484296dd2c91e4a096c96d929921dd4b6e102936aa5b31b6437c420585360a2c02281db05f209f4102875f0ee54b1e0c68320a587498c38e8072a57f040c24441918322026a95bc17b0aa20272957c24f04454a8e960921aa54303e4051529fa1f24a6602892f2a51f4a3c1404321821a1daa18cc3190d5e0c82948d2a307914a3e3ba87ad0691455e0789156a4eb03b493a528780be4afa3d5c29b0f554a060439298a4bf018c92f525d80c64a3a922c2ab258d17ce03685f2a453039c99d522781164b6a382c0650e09212e0ce928689f713ec27e476b854a1daa13dc08b04f5211e14f82d6908b023498a4843811a4cf241dc44d252120ce154932890630194961482f888a4a7a415c19d26ad20a60369344903f01b49a4481d833a4c5a40dc19d2611205e21e931e90270a8c950407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea0bcc08902f1088e031822284fb022c13e417b8112) (q (ReplayFast.packedGroup 6 0xf1618481a9078a057480243c5854607740458063007e042c09c873f0e8a485438392630e620da411584390782176c1eb90b48137010415181dd002a026c3d482091e4a3cd479e8f0906661dac089874b00061c841e24f3585464b6c79a9207220d3cd60ee92c725f63ef40a98f589e4b025c15181dd03124a2c78490d106660a043b9929324de054c82447a9854607740bc87a91e7a0ccc9638f3505011ea615192db0f52441c02581571e493f2615a869905cd1ea60ee92c725f6055c7e44179812e0a8c0ee818d0f523cf49b18333050205e43ba47a98f5205748194fc982ba3fda792cf2520d93d667ac90169f7b3d648244f358eea3bd40bcc7ad02f13c969778755848e020a393c3012435117603493528137026c0204209834a066c868409b802a0a8c0ee809b1f9e02f619981a506024a3a04dd2df25923c5479e824b0f09010600a90a52256010479280bd1f7a082479a809b21910f1604e82758aae070204dc19b078a0acc06f803700be02242b681bf048e1d5c3aa875904b24af495a927d21de01d404d809d08ba1cc4153827522b247e434c902705ce1c9c082915288bb106c21c845d22a6041434e848a9e6b00541b1820884ff4ad439c827e878b06241b190c88413010479280bd1f7a037c89590a522720a9419982090ae20f14864475f81b21222393c05507da45248a1457186ca0052104c0bd214a3ef400a818906ca43220bcd22102a24d6a079c69d091d02f60208f25017a005496f825921dd02f600a80411e4a429407990c902f2082401d80bc8413066c2b6411386660a943a492c50226003c140417981ee061c92a902682270ccc0d2817881e70054020912b214a3cd479292df21de00ec07b82a5066615c43b992bd00f24dac2b887730ebe00ec0ed810d05f2489c104838b0146014c8a14041802a44ac07981131f7a4294393804121913d66152833307891c9e7de82472256057481387271e6b0d8c89c4727a58e075c0ed90ef0096083a089c0f3048e005407e8047010503ce852912b01e643249648fbd002a010608980e10312066c020828f01361c9c3ac81be8e774d6c91043c583364c0a079c01506c603ca1dfc66701b5044e90390ee81e744ac852801522720ccc9648fbd01e643bc134815706324d6c5ab40f383b64b1c9ac40bda5be43ba00ac015215e459c89880bd01e63cd49ae92ef20d20d84867819b02260bfc7e4411381ce066c08980f923224c84943903102aa464a089c08f01ce066c0dc806901120a8c0318113231a0f143fb871500e601ec9b683e72321044e04780e7033602241518063022646449b6818b00e6465c38a873b0fed044e073819b03720224151806326424cf481888530fee044c9318715243601ec17e83f1029e13cc8c941918226053a0c5c1b900d20efa079c0152262459c15190af0322433c0c582470496440402587232322020c0798fc903124cf4077819b0112018c3fb92a90ea64a4c0e093730b2241a40ad9192831700540c890cf2262459c0ee90af0112018c05e92ef20d2062c06e80e101de3f248c8804702a640c408681871eb246347f1804502561cdc0528703085a0dac8c34f59a15e433c8188187021a459c04484511eb23f8e39191009eb307741518063008a04ac39b927f0e064aac1b487518bb60f5a0c5d131215e4bbc83490cf03360224151806302a6056c8189193030e1d447e492db22023d640c592049eb3056c8c980ff232216440e08753267a1fda3a8c0670546018c04780f30ea21fdc3a981c10b1646523a8c1b90872036c16091970e7711348ca43c58872112c99c4191802a44c407d8191048e092c880838f8096020a0c8c01522ce44c485792ef02ae41a20c5c049009640c4880818d25b504ae02282f9025504be263809fa5ce0ec200ac191002a093c85580bd013e432c0cd812f1e5e062c7e082ff806e06242b6418b80c60a74044824f01da066c0c591770c9e4a820c5d179087e4bfa097d0cb215604bc85590cb01da062c9b99065033606240df87570e761d5495a818902a640bc086803f04ff02742ad812c825f0a740c5937320ca066c076808900c604bc0a9902f030e06fc93a875303b21fdc1e290f8825f3f04079808f053a093c0c5937320ca06e4033819b01da0224031834105fe054c817810d030e06fc3ab87550eb61d4c960927d0f121fdc8fc82d108720cdc06d87a505821dfc8bd8295008a04ba0c5c19b01da1cf43a981bf0312038e9648fc0813f064400a824f21560a7404f80f101d245dc797818b01c648443a292630446076439190f8813f064400a90ab013e0e3c7e0827f034e45e224bc37507a909fe1278f2f006e01cc38b87390e2a1d2414e936120ca0544817810d031a09fa1c7c015032242ac127809f0ea10c1e18a830d0d6d04be17f83070eba1ce403181d905f208241128707025e16941c785dd092e0dce1b986a88ea33cbc32792f28e4b16cc321464f8112018c01a804f00a2014c039902f21f245c438b810d03b20be439c875d0e0e04bc1c7820884ff09fc0bd409f802a42ac3a88fc10e4a193c04f4725806a0124025902f21f204340c6829105f2026c09587198e761c9204fc0150ea23f040c8824f2156022414e815702ba41948178111060a484438c809f0e8a43e4931822303ae083a3d5d26d04511c660868089053a) (ReplayFast.packedGroup 6 0x4b247ca80e10e9502f605e92c91f2a03840ae9098817b401490390a106020be41259374808b00541af8044813709bc0414045806e010402280bd013605d40728eeb01c23c2204dc0450082077401b80af0136013c06e80e50eaa4bbc0a9906c81cb0774057833305021dd43d681530e7502f6022804103ba00dc057815d013702f479e40458082077401b80ab015e037400a809b02f203940b887712066434408680ef2346481c883824b008e0774031804502561cdc052927f0e0610b495583692332176c8fa836b233505c60b8810d0ed605d67e780e121a105c680b80e11ef1039602081dd002a00dc057809b02f24b240ab80e4822707740b840e5822605d4072906d23464bbc1258723220d05e679e83211de905d60ee92fb02e9044e7e792fb1f11026e04d817925164b7c102818702250816125902282f3026c0bc820504ea055c7754275a5be055c1258f14840b077413a92c91f9e08147c4427583ba3cf477e8205866649bc96b8280813708140ee817101350816102817925921e147e7420583ba3cf40b8c33306020814140409ba066061c86840378082005404d90ab02e20dcc129848d078a3f0401b80730e2e1c6c95a8759013a0d8c865819b04e9127633686f8891b42ac1e28fc103120d8c86543c584a642ac07b864f01450dce0b8809b2156010400a916d05520694129830126c241941b982a904a60c041dd90f9034a043401c80730e2a1c5c3a492b525be3f040c692b686e740bc1b98fc1006e01cc38a87170e9249fc95a8223001e4adc0c4815121950dce154825306020eec1b943c1a582088a1ddc1d9261e499c1114171802a0d7c0b843b388b20f5a0b8c01501363cbc020817104960eea0b8c09b002a3cbc02083b3002a026c02090ab22da0f140b890f904d23f0418080fd0782432c0c4873320ca1cfc0a28a3c878b026c7e08041002a42ac15a917b22da0c040d282a90112018c16c83c1219606240df87570eb61d4c96087af0fee08a432c834c8783055c0ae8319205e063451e43b387663cba1ddd20721f10ece8b690ab02e20dce96f90f882e30c0415481d904461da490a879b24de0cac83282f902a640ba04dc041002a026c0b8837307663e541298363213215e401b81950ad90ece129837307660d8c2bc9098876703dc04782b307660a8c045806324fe1fdc90d8439060a0e34821437386e60d8c0d3819b21bd0dce129837306c60eec08283c1078a00dc01c8fa71fba3de494381551fbd0f16151808b00c601cc38a87f71e9a0bfc86e8fdc87770acc0ee82a3077609f41e287150782018c04587f708720e3438d8759091a0bfc1478f4521b6127417388b30d36190224ec26b218d12367d39321038a3de40aa8fdf0b163f821e0c2a326ae0bfc1e043c580e60f1401e80371fa609ac98f43c5a61e01cc01b8fb286e70d8c12982b3011e03dc151806301160dcc38a87f708720e3439e83c108be4c841e2445f81ee49521e0d36120910e3603481b901b50dce12980f706e505c604d8171002a01041c690b104a63e5401b80730e2a49fc39343b38e2a4c3c96f90a0871b42c412980f70602486c931871d06e701cc01a80a284131b6437e417181360104151808b00c600540b880f70202041410483731f9e468c01b825300e61c543fb843f23490dce10482a303ba0ccc1408253077505c604d804104a605c219ac71f0fb211da0bacf89258e3fda0b8c09b00820a8c0ee808b00c600543d48335034a08241b98fcf006e01cc38a8717258a4ad439c828104fa05c40ba828f02a2027438191072066106c1b4812d09660e348cc80590bae0eca1b9c1a504120a8c0ee92cd2066043401c80730e2a1c5c9628739050205c40959299220d0cd600a804101361ea415181dd0116018c1e083bb05020ccc19a8fcf006e01cc38a87170e3649fc3fb92b50e721d6490d92ab08721b2c1b9903302a243440c4809d0382106c2c1845f23461a7424643738e920dca1ddc2a30116018c3b992ad257a4b04396807300f64aac21c803d006e0eec2ed8fd323f63f621e0c0150082026c3d483c1093a434499092552065127604780690546022c03181b1259a40cc01c80730e2a1fdc21c80db056a469c22691a487830a8c0ee808b00c60ccc1408773255a4b7c95e92c10e5a4c3c039807b255610e401e83bb0bb644348fd911486e704340c6870302f6027409685ad078212741c683728f530a8c0ee882b20da0ccc1408773257a4c3c039904f006e1ea2415c2a326c11ea696f8f88813700541af809a8cef19dc37c474f860a04e23a5c36321311cfe033826910b6036c52682e70cce1902390c01901050f169b98ff684ff199432041138496431a04dc041054607740458063002a026c07e80f7020204147838f3d1e123bac1048f57066606243a5874f0502044c0e08003255a1c84396845f0139026e02082a303ba022c0318015013642c478383c52132067c9648f9504fe410c39f8301037e1d5c3ad87530eb24b043d787f704560d3421c85db0dda491485f869924011cfe0c98153200909fe9648f95078a426403183090f52401401f81931056042c13f873e8f530c249648f95078a42640cf82a30116018c02487a92142058485d8723105242e485a8591087a4bf23d4c2a303ba0a3c13e877325821d5490d43c5a5923e541e281572085)))) (q (q (ReplayFast.packedGroup 6 0x436e32383410df53fae1d884348f231ffc3c84f859fd6061c0c68f849e5f148479750d7a01a06247b5503f832640fa869c095011e11fc21950d18b4e1722808c2791f1d3e8604a80910a8d3e3e0498f8f1f4206240c690109f433e3c04780931ede061c7d050cf84f218ba865c0950122432a7f5cfe91eca06247f550cb8942152285fc55313e142ce24f85250995179e2f386b6a127023c04890911ffa064c7c64fff8192009c0a790b321263ffc2a990bea19309e419e862f218f202c3d250bfa1322232849c027019242bc0a74fffa13227c27c7c08f012602447c7909303263ffa85ec9f5068624b285dc5290b3542e604a809304fd42d60e9859a8f3b1e7438e50b3804e03240a790af216624b447bc32511ed42ce859855310cd42ce2a98862a163123c2194863864a218a857c09501224d9a7cbc193030e3e5a855c095011e10ca852c6650d3d428619288e89f5706347d550998da614ac3755087856e079c11f5085a4d204e283ec2b103be097411f5077973e2e2c1c98b7689cf1a8435284e6a0db052424f84fca0d307b40f786b6a0cb022c14d8852a0b7077c130823ea09f111c1b785dd079d41262ee83cca08704443de503d90fe1062819c08d088a1fda818c2a9035a4aa2817c5890afd40ae36186f2a04f0404811c1b301b5405e22c83daa00b1a74228848a9fc30abc3bb4849909220d24cec0691fc125fe2d385cc92e325fc4b88395133925fe1cb839112fd107e20f841d1ee93fde3488fe38e2620f21dcc3b9078d3f8603685009fbf116437c40f5820603d47bd456d887a0f9c2b683cc9fbb0a74150902a9fb30f9c1e64fd38c0609127e7c6290cb93f2e04982b901b5042e08581111ecd1ef603087bc9f7b01640194fb38b763e9e36f86b684fb0a6c0ed828b04f93e5606c80c71e4b08fc515c01d0105289e34682d6943f06d408d814e8b3311542cc4a0f833a4a5409f49fd8562098c17349eb8606416a4ebc5a50b9126f62f089a18fe21fe24c2c5a5256123fe299859a90ff129c2a2453f8c961bca1dac87f0a7e289c2ae855913fa26f429683b491a71284264459986fa0f5a1dac3b50b321ab42648f249057132435686ea876b0ed4469476b8b8e1ff440843b590561dac7928389024e0e8c50788ff010e022c0ff82950efa1e3c3fe82fb0d4e17321d5c3ab003e0ed2052c0f9014920ae4158f2490b71b4c375482b89961ab42ccc53f0dd6289a29fc59910b626f429f85050996127c4c2851113ad1cde25084ca8a7f14fc41b873714561fa635d86e68ee710340c5453f8ee6283c407853f0e76287a29fc82b0fd221fc2af855d134226f420685430e6e28ac044808d0926128424f89eb13ae15bc29f47738b321dcc4d0887f0aa615744f58f5913793e2625084ce9eb312847abc3a3099d3d360a48f458dc2140a79ec6e106393cd624f84cc9e5f127c26545998b323c964de885b8aba21fa3d4c40d0a91166642d87a913d6128439b8a2b0d76166426485050dcd166643f855f134215644fe885b0f5227ac250873714561aec263839d130a1b9c28889d7031613ec21381510b31216e43f855f13421ea44f584a1011a021c04588370ef6203c469829503e6216c2068a1f0e7618cc50785a31e2b0e8c2ec4115822a05fa784c5b30c793c1e20685429dfb0e242644ef58b6e16d40194eeb8942150a526c1b702fd1cde39b887e927b12142ce47378e6e15744de474b8cde036a39bc87f0e9627f439b893d12bf14bc2cb493d88fe157c4d047378e6e1ea44f587490ed71dcc4d04749881a151c3b585428e6f1cdc3a486ad10b7150c415c9eb0f53154c43f4749943e023404586fd0df2191c31888150f4e1d2239bc7370dfa1be422b82c10d051dce2af887e8ee31e0414a476b8d5a1bf43aac1b702e11d2e2ac887e8e93022404583410676257a39fc2ed06791cee046808b0e651ce641c88108e6f1b3c51386db127a0c9447f47338b4e18ca19fc2ef06860cfa38bc2b925a11c2603187c1254a498c954800b0449196604684470fed193e00d820e8bff178440286a88bf3014c052434f86660d3a2d6c171208915e607580df01d23f2a2b8c3c90adb4d0403b448d80c213944179217028110b62dc863c86930a7c42987af06910f1601e83e307920ee69a0807486e70ad434d84530d050c860da811b02fd09d61359300840b0c0c09c409b81fa013404d418b894e150a0bcc11502eb06bc0bf417182fe0604091854281cb0b9c06c848a81c717049a640ab8bf217fc35b404587020dfc35b40418f860f1a01bc08b054a0ccc93c4015802a010401b80af008a02ac79780e701be432c7e092cd253e0d8c12681d9205e45b417c830126ca088a055c045006e15c486580e101c5011601b8015008a039c0558365213102ae01b804501be039c0578041002a02ac0728fa682271f9c2bf410d84a6486a072c0e506c63f3a072c253022502ae01b80dd24aa00dc0228041002a039412982b3011e03ac07381dd015602bc06e806306c6405c86d810d00724c9c0dc818b103e438486b85dd25561d94383836b21a6014c8aa412ba5ce0eb2072c037008a03ac073804103ba02ac0578063002a15c4868901721b60ccc086803905021dcc95e92c10e124b7c1b490c7049a01e495583b90bb6435c05ec45107ad011601b8041002a011478380bd2162) (ReplayFast.packedGroup 6 0x184c3058899126a0ec412983951e8d40fe48e891500da019c01280171e9e094c44c8619126a0ec41ca91b09fff2454036806b00ce009400b914b1e4e0ef41f1893b228a182c1d84ff380d601a437c89211fe3457418290889243034c06089209fdf01ac034835506313fb600e823c9fd71c6c3df83e7078e3fa600380749fab0a7492f4fc38e0a08927dfc6b10d6a07c27dcc36b07c20f1a7d6c1d91f0f0aac11247298e521f5a3dbc7b70f993e1690983d69f0716e43224a338bee416a505c2bd266127d61bb841293db067c93949e38db61bea4ecd2430479273629e817c8223068c0888140937f01840d5885293530e1435b4997854608aa4bcc1a9028125d61d480550bb125be2ae8d0e92a707544a9495d88ae18d41c2841492b70c8427e495792ae153c2a98ae292af38f42ae8afa92ab05bc1fc854692a712042ce493380d608fc01480da8cd719ac496c6d70df1249e24f891b8dc21ada488c39511d3169c2e348df82921b8446848d78db60d5437e48d1894e150c2cc8502919b0e4c2e348c7894216542a281790e6d23160d98fca9123103421a44f98dc213e2441c64b0b4e1dac31648638c9216ac316485d80a602a22d6c2c50d2109de3fe882481bf14c43754015802a037c4b590a11221037e00a88c71222033406580c9017e025404780850056006404980290122246c42e85ad11062584431835d1122185430d90b912ba084c44e895107ae020c4b181fb043e43bc8768fad21ca427c7868443077a09dc0d1811101be1ef2448c88312c2231c06680cb017e025404989651122227417388c5059a087c8988725224a258c3418629226d22464b2895b019a02fc047809312a2123c2368305225a3efc146828f226609ac8784863802a244442e891b0b5a220c4b086cb12b603340658095012622444b288632466191c341872512ba16944a8846d0d1e209440483050bc123164ae8965118e032c05f8019005222741738213059a07ec10f90e69123231c00c80290c2a186c4ae8213113a07ec10f830321d1218e00a896f10ba220c4b080cd01962594343864d10c5220e4ad88c7019a032c05f80190052184c307860b113a25444b282e7091e257410982cd03f611b48814863802a25bc48d885d0b5a256c488886312aa42bc4ab8565060a458a431c567060646ba2d6c91b002a24447ff80cd0196032443186eb0da21b3c4bc896106ba25bc4b186890caa16b2434c7df09d1218e298801510d2244448d88c71ffe009c00c8953026a023c049886311063fb47b28fef06020a347f983631fe1220e09488e890c7023c0488f85124d2176434885d0a5a15744a9485d9ffe032c064802700321bac35686cf06ba074c0b3836702d6026c26481348b5b41cc180905e802b16b400a88631236220c42e86eb12f2224446b485d90ba14b42ae88cc9123189c7ff80cd0196032436886cf11aa1a241ae88df0caa0d0c8398305227d220e48d8fff0196032404988d1132e220c13c85330dd61b3c1ae889106862312468c91b0a4e3ffc06580c9012223440b985330dd61b3c4bc835d125a24cc13c89d90ade28ca499c0930122428c18090a891a324cc468827912ea265e8f08979812a024c86f497593da432c2ae89be92673e841a090bd11ef1b3c37e48d192363ffc06580c9012623141ae86cf1f421bac296855d13592316893830520c1218e43188c50aa62232462cfa113e100564318015140e2314865854d13e123164318015140e21ce2aa89c6802b0054462891b0b5a3ffc46890cb23ce23dc43948d191a221ec2aa886e91a30054462891b0b5a3ffc468909911ef024449989cc91a3246c7ff808f0056006485788cf135225e447b899701320e441d68f87060a3ee200ac0950122151c46285ad1ffe23444fa897521320052493c091011e3e0c8498305207e3fa200ac91b0dd602540488093002a14f4298808f1f0600ac00c88cf13a221cc4ec80990aca1c944cb89e307621be4493843093eb25d44fa9099119d27d648d8093012209e484c887302e6428c182904092eb42644e6494988d21a3a468c6d30d9e27344e8856513c50bfe0cd82fe918b16b47ff80cb019200a404888d1118a1b44367824506ba2524496894f068642f40b98890929f41c4182913c929325244f2856713e925262b1856f141523163758531123623442d68fff0122231443789b5135a158c499c173125b411418290a6924f033405f89218d2e123a48dc0cb005208f4309824491a3432c48d88d10aaa233248dc8f7019a02fc04a808f005600640498489075a231443789b5132a25d404c84671f863f5413c839321c123162aa88c491ef0254047802b00323fac06680bf012a023c30a90b0918b157443d4867858a0a5a2d6c5ad1266219c49690cb0aaa2482433c54d126516b643189491ffe033406480950056024443388f702e6149c49388c50a5a1bac36886cf07ba253c2b785ad2182136c85b48c58a4e219c462891b1f371b3c8f045278a4e216a48dc94f02e6023c0498091124e15bc8568f9b04f202644a09101123523de04a80910a8e24b2431c86310ce23dc2ae892091ef432c2a9892c90c7441c86588630aa623da883c8630aba154c7d089aca20302540498725011e00ac00c8feaa1f3191c37f4f839f060c147c650e1937e1c944dc50df8d56190a86ec6470de5)) (q (ReplayFast.packedGroup 6 0x41ee0ec82a9044541ce13585d703c2084a836c4a10a89418635d91e50de1410e1ba876ea07f0db420e83fca06b17bc1d9502583ce47727ffc2a9060249722a0c1230a820612776cfff04a23bb27f8c0e700e53e962df840b0c793e667cc8fa514aa07f45324fa583f207ec53e4f999472292c0ff8a3a8d0302540348317061e490c35b8385006519fe33f80d90d0126f62d289d70c9a26f27c9c6ab0d62099492182b1047d3e1e02980a29ec7007c1ea4f5d8bba3e1a771c0691dc60f8c1f390789277076449d4f4b833a03b43de4f1fa5e24be48324f05a42e0f3a780c8f3077a23f277fc4b10d6d3bce0c981871f313bc60d58eef89ca04ea776c24d21fd04b6067802102fd038601f80e102593b9635884ce9dc701a40338ef914470f7c77f4a158042005c297813493ff3f8c34949c183b2088a4dbc64d0bbd22d645a83f2932703a4128829d0fee1ef438a800300e526260ee925e93070a8c95543bb849a0eea4b8c6e120d9250e00883ce927709247ea491592e2264c1c989b691971efc95292152552002409d48b58f8e20fa457c6250c4616c42ec489f8b4a171a44cc2a9265504b60c9812c912b225484b818d1f4922560c981871f2521ae39e81388fbb127c7ab47db8d761bc23cec40d0c791e6e18482a9141d1c660d190428dd31ba47778ee103123bb2374c6e91dca063478246e98326061c77144bf83fe173a096c09d0e3204b2197c025002e0ec4036806b00d2270450a8a2313b60e541de9075060a450217cc013000a15c201cc79d0a6200e2079c2531e2500e681f832f0c2a182c01c81270f3a03cc29586e905f226c423689c085f31e7428280f305f211b425f46e981e60fb448a432f8072049c19786e90f36183c2aa89c08f3700e4093832f0dd21e6c2aa89b68f3700e4093832f0dd2227c01c879d0a56049c079832f0dd2009400b83b100da019c01185551376269c4e083bd0c36228c10988cb03f6442c1f68f128dd31e74282897b136227dc500852b072a183c25fc9cf13f6125491c9231097d0cbe079879d0072049c374850500da01ac197897b136227dc2958395139e125425f87dd0fb61ffc3ef89110b8e48e44ff85a309ce27ec30383e70ce222ba197c46d113d00e601c879d01e6009400b903f116a0ec430c860b0c2a14ac197846d05f22702197c06d00d6019c4e788a713f60ef481282531de50be62aa8a00807303cc03480671276059401c894301e601b40358025002e0f9c1f69141076218642eb836521da418417c8894807300e407586e500da01a4012801704a601cc38d879b065e0cb417e830511320ec443583e707da41d2435c973025221aa49dc93b128725cc435812911d524ee034806702ca2454079806b00d2019c0128017115e3fbc49d8ef712863be2457c0d301a201b40358067004a005c7a98f2b1e960ec430c860b0c2a175c3438f1b1ec6092c2ee88ae92773fbc49d494391320ec249dc06b00ce24ec182830306c23c7a49dc865123a04a4470491581e601b403383df1ea522d603688b507ce0fb481a48b580da019c77983df1de1227e2aa8972913318644a18899114d1e763ce80f300da01ac03480671ebe422c8af91c3060a0f9c91b89149133185444f846d11691e76036806911321e744538501114a143444f479d81e61bac034806d0a02034c06886d10daa1b3c30d86871e021e7449d83f11312260c32689909e03248c4bb83e520892266079806d00d601a42808f011fe2453c44c905c9e0301a4036850100ce094c7a9879d07ca25da4a1c60b0c2a3d74780846d1286087c51143c586d60f12830c06d00d6019c7918fffa1da095c8974ff38da63ce27f8c06d00d6019c1f283f11e453d763058ff29e7301b4034849f09fd3c06497821f13f5283649789fb043e229a3cec06d00d2019c7af8f0109b63d4a079c79d00da01ac03480670a0203cc7af8f011e563d4c18284db246e248a079c79d01e61baa49dc06d00d2474c8e284db2119226626d897681e71e74034806d0a02034c06086d10daa1b3c07988990c36123c5068ff112752266452889f113222bc1de904481e7034c060806b04a6096c8ae80f3226924d6115926d02811f8e1ae83668f3b14ac3ce893500da01ac0338a0d0c361f8c8ae8f2b229e1a7489a825b1e711f8e49a879d141a185430d85db0a0a3d74490869d0a621f8a7aec06d00ce3d748e082531e7128362ed80d301a20304036806b091e1a1c8ae91c10bba47423cec6e501a60304036806b00ce009400b853120c228342478f5d22ba47041298fff076246e401e83e3065a1e7403c4a0d804a005c011861b0c1e18544578983137628341d88395042a23f40fe9112a0c3034c060806b00d2009400b8ff1091e183c30a8983137628341d88395228e0c1483d4ff180d601a47f8504580da01ac0349083060a453a7f9c915043e260a49ac6cf0a6214ac37c86fd1fe6248449a50418aaa247279cc8a5077a227a455c39522811f8e01280170762019c82087e3137628344578395049e094c79847e380ce1f8c2ee83bd114a093c1298f388fc7411445288a3115612541ca923907e61f143f1504580da019c12782531e6541060368067113e260c12782531e721774799493586aa24d281fc9730aaa25ea7ffc60b0c3222ba49ac067004a005c48a8923123a3ffc81f83bd1276) (q (ReplayFast.packedGroup 6 0x17829dec03109614eee02283dca773035c24453b785761bfa923c3f9248d4ed616687e91fc61a529d9c2cd0d214ec625486b6a75f159c8cc53ad8fe2208275ec6491d794e9e9c48fe324794c9e99393a6a757192c34753a9803a00c41d653a7a74e155c2a68de8a74f37ac2a88e369f4f16c47d353a59b0e155c6ce53a38b6e082c2ec53a186522df29cec2cd05254b6e1928b5ca3ff0c945b1518d82a247fa89bc5550a9e3a6a289d137190633242898ca2a26f463489b92daa31b31ec28b8c98a163023c04a80bf019a42c2283d3a10a0e46349ce53a1a74a4e8c9d053a59c56392c2888d9ca747142c28b8daca743372c2848e7ca73f0c94497539d9c6614346d3539b8d761b0435e8d3ea733143c63b539788ae4aaa9cac5ab0c9218ba653cca7197e158c6594ca78ace15946535393858a0d9a8e0d1c10869454e04b9152a7230c944a5538f86ee10529c6c64b0fb54e2e3268490a5ab1b7c96a53898c9a1a3a9c3c1e5041d4146825905107da0f7c7895051a0a2139488b504ba21613948255385877a26da9c1c5a513ae1fe43ff91e30fe220f48cc89b709ae48f29c0c5590aae2b3a9bfc377082d4ce62ac9338998b2a042ac8cc49c1b38342af8b049cdf1594737537d8ab22a1a9bdc1ff03fa2cd2353c6a705f516f636f85bd0d6d03de07b869ea6f315bc2b28e7ca6ef4dd474d855316114dd62a6855915f91dae2d3876b250d4d9e35886ad26cd4ae606c92b8a6db4db453d855319694db62a6855914f14dae8f586e6a6cf08ec30347fd8ade39da2e6c78f0ffa0bec9af85cca6cb20449b1c8090bbd4d862ac8888a6bf0e2409384cea6bb33242ac8a84a6b74d6c569855716114d6e2af85591c212b2e9ad85570ab22b2a9adce090abe2c02709d35b1c26157c585535b8aae156456a53598602204440485e0a6af4d5c646855f14f54d5e2ab855914e94d4e250805900aa133a64bc553192d49867218c1722262e72815c655250e49848155155a2aa0a129a6c385082d4d169a2854d0aa62b6a9a2ce370ab22b629a0ce3f0a9a392a39cc739250d4cf6943926126554cb62ae932ca673153457c51558b6e4552998c12705f54cb62a7855515e54cae32a86c30de14c9e2a7855b0aaa380a992c6d30d6d4c862728f7ea63f07f459e531b803a47b298bc5670de14c562aa8a94a60720f440285dea5f70bac365870ca5e316ac32a9156a5df156472552e38ab2326296dc51918e94b5e2ac8e4ca5a3129c27c52c78aaa29ea961c6e1029213f295bc2e10d3d4ac623f859c85b70b8c16d80daa5571b3c37c4ded8abe37b294fc55f190d4a662ad8acaa52b156c53a528f88b6191c34f528b8ffa1722944c051015126a61c189a8870b00c400f8384a50f16ac32a862ca4f3115c06d52778d5a15121c2c38506ee176430b820ea4eb0eb42ec5273a4e649d4561855715b549d62ac855f1bd549ce2ad85550aba2b22937cae50abe37d2935c79105f5493e227859ca48b116c2cb501da2ce1052805d00b203a06247c05167889e459a918c44f082936ce28585171b65489e1be84550829481634b86f8a3f3109c22784c90946128420c51f58a221b9a8f2c1510a01477636c86b6a3a71b4430351d1818e10628e5c73910c547261948a3ca38f0c941948b6a96d30ca45b451c18832113c21b4e6f8ace39ba8dcc1790b3546d61c28418a35f1b6c18d45158a2a145c6e451a78c9a49328d2c1f30bb1468e407919b90461a3a8ccc6c30c9a1bc272cce610c9a39628cbc64b0caa37628cac2a92269464e32586551d71464632586551cb5463628785191b31461e25586b6a2f70c9c62c51798ade39e28bbc4ab029a3d128b8c059076145b623d916788ae1a7a85ed0bd02d52d065a083271899458e3248e5ea2b314449265157877a177a8aac1e10bb1454e22d84369baf375c6ef51498c9649328a3c80b10a21bca8a1c64d2055283e0308a0e8e731ce491e513f83760d9a89ec0d502fd141e28985150a0e36da89cc8390dcd44de2898515190500de0d28036a1df0f8c87749b78d8626da7f5c0eb1fd544d6129935ea26703c4513503180c640c2817c43f205d15b6075856ca26314944b8448d835612321a7c2a5069d44b614e926a939b069c4e6504988964122802c1052009409e1599026a25714a485a4275820a09d2102c1a9040909ee152827a908f03b44234845888e2112421c443108520ee0d6883a90630a9c418482f80ca20ba839c05920e540fe21d903e941706e450549fd81fa27f27e9c2bf1fa520a607e88289f2717ac7c94ff385721dda291c5231fe5011e02392e28e870adc3a1512780a2085a892c61107ad1dc62ee8fc28e771cec0ff8770a23f0224045873e902b07fc14a47718ee2205288ac35513c5444e0fd89d6a21b0ac4121472f8e5e000400683b8a20f077c12050ff860a42a2877c36b007a094c18280790e2a1eec93f83c9017608a2874d2c304514396323909693ff27fc37350e18d6a0c7a86fc25d249d42f60c8816ca16f03e405350af85164a22856c457057618e43414fc385f23f0a854c1d90496088a4cbc1dd132d427602a81349f57153c2ae855b158d3bce7798fab2139429e36486bf0d8a3b62851c6e10dbe0f62850cdd7264a37726ebc64d0c96375a84fc397072a2dd284bc5cf212709dc3485089817602e4111926d027d) (ReplayFast.packedGroup 6 0x176c06980d100da1a2c32691a70d0e136426d91c48aeb0ba42ba8a028a4726842f1405d85d2280c035806900ba23e4192892f06320d541a08a0912b20bb437a85050a460ba450186bf00da01ac3738849249a20d426e86470bba1c344fd85a328b901761748a0300ba15d619288f880bb01b403480671df6148c42c806b00ba24bc18c878b02ca3fd41aa83631412419c84180e9053a4c342ba857724ad1e2e0358069125e0c6437a806d02be411c036806900ce3bec073892f0a46283442c805d06aa282484181a10aea07143ab8753257a4b043fb930f24360a7482690631fc2419a37ac2e9140601b403486f5210214444bd46f580d2019c0b4812702d60ba450188f9273e0ba450186bf141a229c035806900ce0c641aa834106c628244ac827105da07cc17d878b0f26478c42086f509ae1fa2291c06900da01ac82a80671dee283445380d3018225ec1f383bd20b227ec308848e85d3148c78182e900722834453806d00d6139426c914d0a6218644d8897b00da01ac012801713ee0ec445542e980722834453806d00d601a42918ee3125e1b5430d831f1402184c30c86b505d227ec4fb897b1e8a16944e786c9077a137c35488050bbe26dc32392ab14113b8e1828523941a229c06980c100da01a40338025002e186c30c852312f6123c83f8efb07da0fc483a90810a620ec2291ca0d114e186c06980c1091e25ec30989fb0c32009400b8ee3077a0ec429189ce941b417c8a88a0300722834123806d00d601a401280170046185491b86d511f208544fb831f03fa25ec35a8f450a62273c4d883b1072a412a828c6651e11283647c91d3141a091c036806900ce009400b80230652280c01c86d10c16426406f89f7042a273c0fe892112f60ec482851d3941a034c068868711ae417a506ca01141a280c8a8c32911f12836036806b00d228348e986d10d660c7c82fc92f064623e2506c03925562824036806b00d227ec3268a0d20be45442728f03a132273a506c039048e01b4035806900ce283412986d5063e3c0c7aa86b509ca3d144e7545f9dca1762a2ec6df0c0d4d1615d9069050926f636189bc9fd710f47f55133854244ca1a7c1a5069d44b6182912ca65b4cb49a2545b8daa4782983c2ad260d1e6e031879aa51b01849464349833e0d22465c06111955166180907aa52317749488f5ca8af0fb401e8074a8ab1da438d8073000a08921dccfeb07ce485440e801100060ee2680c0890e31250636b867d0df524fea2690b50a5e3434a2a8941127e3404a29545583a6250449f94551a030d641ab84810ab63402a2ac36706e61bfaa29c6d70df95146916869ea89f015c1d6544d83a61672a25c1032595512629784ca8e9719b43a55447880a150aa22c35906ae036aa21c52f2169510616c8366909321243f4543f8c7e1d0c303543d811e025421a543b812202542a45439829a13f2a1bc143063d50d635686af024950ce2a7855b133150c60a2816a9d171aec74553a58c021ada9bcd3a50aaa156c6c64e75a6f239d474d54138b6e504a9d8c6e127613a368538e8ca85f116c2ce50cf8b56433aa11c66928461a7aa16c279052550ae5a185191699506e1d18436a2d30e8425184cea20b198c31f50fda1fa392c2ab8df4a1fb15542ad8e109f9b0254a0d4fc58aaa2e927dbcfb722d23f3414791049f6f3edc14582911f893ede7db828d21f9246e9fe891aa8530abc143491b894e246aa13c385083150961c28414a8470abc15a863ea8430abc141541f84f20cda9dcc0c3277150760f082888c9f00b4327541b86ee00caa0cc37722ce104aa0bc4170b6a0ddc2ec541586522ddaa09c01d006249d266bccd717c53a2e8538e8aa8230b04344540f89ca1c62a06c5b31e12190c0f093fea31f1024217518988223c2279bcf3723120f8c8c7540b970e2f042338b94a8131b7c9fe86b6a80f1fcc317540585124ffc7845403863e500608f86b699af31c413c8cd6a30f1b848c353ff8c8619a414153fd85e24ff29e9c0c5018e1a2291cd3d324714ff61798032a7f70afc11f499380c6264a73ac5671ce94fe650489f30ac6277a9fbc4990ade48e29fac14906314fce35a831aa7e34e6c37353ef8a2e3532397c2f50d6d0466032872e822f045c08c86b6a7db0bcc18d53eb98c60c9c5aa403783ba00da746c6bd1d194fa62568414a0f3192c2484caf995e14446404e2f868214fa6d9cdb30a2e142c5ff4db3982614445fe4da39b66368c2888e2e9df341e477c83e720e94f9e35d86bf1d1d3a2e3618e8aa7cb07fc0fe8b3aa7c70dd41ec53e18b4e18b28cdc64b1fee1fa21cbc39727c1455e3249156a2231fec8cd5097872a425a7ebcfd722214f169e28296a79b169c0ff82eb27994f861ca8d948903120423c80daa7bf049c26553dd9952144463d53db873a133a3f2c7e509d104de09b8318a7b30a7c078925a90d321a441a53d796aa0c945b6523f8dc248fa78fc29b1e3d4f5637391eb21a14f4e3ef8834a63f07fc98f53d1872e0e546c6497f8b4e125438687f90f1625fc25e82faa79f15bc6fd53cd8e1a1fe48685193971e15445d94ebda3263af476353cb8f8e200298fd31f17c939ce2b285671ce5451e8a393c98b4e18ba9e3c1ff052a43449e2c781100538f62aa854d1c794f0e13b8694987b16ac61e53c18b561b2c32493bf843e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e411a8b051c5e0c6a47ec1c911d70d4c1b344eb8c9a171c3fc91e30fe2450c2f0834104360c6a1fac80510a10f061fa8a490dda185c58388eb11e62c243068b0307821ac42d185b30ba22c1433f8a7b064a2a5427588ef274e23d692391ca91df2adc282851125862baa275cab7160e2c2435d8487159211a447c93a7237620941f09362878329243068b03156e2c1c47585d9078213ac564846911ea4e9a275c6bb10f6017478a839f074e2b6c28b91a70dce20f4402854f136e178457983bd06022bac48d8a9487830e24524860d16062adc35d85ab0b5e2c1447a86e7107a1c4c47c880515920f0427588ee91f311a49c444eb9e2a2b6c2a7877315e50f06524860d16062adc35d85e5078213aa47ac87b00ba144428b8aeb15b6127c1d483a10d6e4ff445aca950d4b0c9453d44eb916a1b9a1e0ca490c1a2c0c55b887908c611bc2348ac91e2a2b6c28b91a720c20aa418083c120610fd65248617160e23ac4798b090d761aac2ec8a7b0c1a0e241928ab716062a543708aeb0a220ef48d386e720c220f441a81ad0f8a20143ef83f307ea26dc2f2846f11321a9427548f391e6186458048f391e6186c58348f38c262c0c32688f3058a1a444708a6291e7184c58185a50d8623cc428919922860d041b38aa714c629ec1a182ed03fe2a5435489bd0daa124c29c821b27da2bcc0ba854491e719342d287ff100a1c4c2e389b70d1e0f7c55b48ef877a2baa475c64d0c1a2c0a472c4110a85238641187fb13ae22ae0ff8a7a914f450c95989d6914b1a2c2ed824711471b94311488f969e0c945b3488981e210fc92d4871a34618b242fc0f12685210602f93188fcb490c120478b8bee47ea12fc25f03be08f2086c30502191b4e2248fb88aef10f426d8fb8865f024c15b80da83df110c1b783c682e70a1c14181ef0c79034e0d5933a807316cc31f402580ba00949b081730aee0174192803881a3199431f40399fde1b4a012c05d02e615dc01c920f0a624aac49085552556269c2b189ab004a3fbc48e402592e6269c06980d100da009400b83231146184c30c861b13760cbc1d88683077a11b4911891523611386298920e82f303a403b417389c205e40b9805d0fca242c2b3878b121614142b388488f1701ac034878a8fcb01743f28559111d1f9619286d30ace14144ce44e180ba1564438417982f2277427081730042005c298813489c305e44ee803900ba23cc0b9806b00d2019c29888ab134e0594438812909c22294191892306c20c62270c9a700ba034c0608025002e186c30c89db091e0ec44e9846d072a40da0bcc05d26c205cc02e80390a62159c47e417380d2019c0b487e509c2277c26f805d02e6143c06f8a3482e71f9427084df00d601a4420915f21160c144a5831f025a223c35a817912da43040b989f29083229c47c47e592b213860108017026a229c27089cb0aa621c2270c8a711f200e4067805d0042217c27089ef1112061447787e509b643040b989668fcb01a4470908a89c31b1402e850f00d6457c034908b00da470c27087e51082034406780210046061486092110e8a498c4cb82832301217e01c805d120a143c42f88f5019e00840c290c102e62392470c50d1319229e25088a68aeb112c0ec929089bf25dc49784df128e23ac470857500ba26c44c88325125126464f989912722126436f8a29247248f2494c05d125226764ce8341109126c62a689ca92ef01742ba84df0a1e14644bb499d80d601a418c49478aea017447086ad114e1b6c19289298a9a24a243ac54d0ab221d2475c8e100ba15d426f89470db623ac2b18325125e24a2475c6db11d525ee1768338928f137c4a3495980ba23f62aa89c882f301a4033816902d605e42a248eb864a248a470c4df11e601744708563125e23d2470c95900da01ac470914f09be256436b8f0111d5238636d88e10dae23f4034897b0bba0c1484686f7060241c24bdc6db208a23824acc05d09be23cc48585670aea143c035806910921e2e1a0878b06322382420c5dd20c11f963c5923b060a1f922bac4df00ba15d448288f300721b3c2b3890a8aeb0174420857509be00e4367894791f224be35688a691f301749fc85670aca272a455c9770ace2642420c4df115601744208a3513ba26342b388ef077a289436f80d1019e01ac03489470f160d744a748ef8ace01b4035806900ce41148418f53229e251c1298319065a0d043ca92d312ce1cf493f884d2422486c3d0873e9157017436786d70db627744c68a25128e0ef482286cf0d5a158c4f788a7825a1512420c05d00da01ac03480390daa1b4442088a7145226444ef83bd0a1a14c48a683052101229e35680cf0ace15944e5853110cb1cdc42cc1150a892106491856712951e2e03580690deb0c0c180905c89bf137c292899c8da71564432457780ba156442f44df8da6017426f85758aaa270a26fc4df00ba155447744df80ba1b84192904085d304d40b4405d8aea24bc02e89cf0dc201b40358069063e1ad47a6405d91f201744fd82e9140601b403580690aee24bc36f831909be0d043038fef0c8e28248ac897a8aef0ba41928a0289bf01ac03486b30d560c7a02ec8f912b215d4497806b00d20c641a0805d05d2280c35f8a0d114e0bb47f78a090aee280430b897b13ee14442d2923d109220dc26f882c8aef) (ReplayFast.packedGroup 6 0x115c2a1501b98a60c9c5a35015865245ea809c1d9049a089a807cb4d198207ec5ee4c31a6f630c40fc8bba96bb0ca45ae5009a4ca171a801c0971615400638a80729ffb120c1d5492181e224827fac2ed1fdf09e419e4fd78b7218fa7d1c6cb277d3e462dc86710c7d3e362a583210a053d4e15e89d89e8b3c5c1f491169e07013c0544f018746132277bd3c30b9d278e4b8825712e51f6e47e835513c60d9c0e7874a89f3127c27c47b78aca1f6a1cdc36d07fe1edc1cd49119222145c9b54ee380ae1322717c34305de0cda667c5b922092fb634c90ac969f1934361849094f7198c2164a258602289251ac0930576512a514c193030e3e32512c2a90451283635693f28ee3112c3b84a098dfa19fa501c2bb0509280622883da93f7511437e49f78b2e040c2cd49f393e606340c38fa293e73e440c9909493b7276c7bb49d393a63db24f7c0ff0ede00ac00f80db01060d44a2049df9efa40240c4901a93bb40040c4901293b740540c490029397112c4e549d39ffa062480749cf9eea3db47bb844b03b2272e1b583e1252127260fc81fb199d270e4e18c5b03f22fb24e1c1fd03f62f4a4deca1b11ba07fc48449878c52261a4ddc0db005208f24b8c03b12e126c601d807493570944a2a49a7805a460a4cec4c702d526462f8823e931b1e24168437b86f60eba4bbd069230525ce98582d092e3095c039496d868244fa4b3c0c301ae122a4acc11f029d252e227938e928f0fe42a1492f82fe245600d891492530bbc19c492386220d9a490c2a124b244ca48ecf711ed6415c7b74915805e0eba485c031005e0bd49734905833a4cfc09c48f381160a6c145925a91df49ac25f48e183ce0adc11e48b588aa0df41ee48ab8e120f24444c00d0026497a43ccf9320fa176243bc44d0cc11bc6347903f27c115ae328856b0de11c1e15f82428d4b0b1434a4561829205aa29cc49b0e0d11d621d847489d71af432a86f089731ac42a244258c96444486842778d1e09dc2e34097812e29ea1e0c3950a2e04be9b585ce813f193484989d6812f025c5248aa7013e2c1c097861b161104be0f98325152a1aec30b8b010c222adc58185a5025e20dc37385050a2e144456d897115d504be17687fb0f1a20b42e582fb092612e41c48127099e2b6a04fcaa71492027c5848325152a07cc130812f1606183436f8b01156e0f04323864b160a16e431f842d0c0e0784395918327e90f0635d83c10de61bc41a0831927ea0c6c1908aeb0d6a15bc2a28af28783213442788510ff620e438985cf0dce0fac347412f84da2a9c17681f3025e2134427878d10720bec91e81270a0a05a455b81490a222baa097c26103e621ec02e914323320d0418c93f502860c84575856f27062bcc58085450a8e082c10683830065027e17681f310f2292443b861316061b0c3268a630c322c0455b89d70b4a26f445388e10ff2200c3ff86a905520d14347869123c61e4c078846908c6466417d87f70a7212dc2b0409794920f04580809f025e1a9416282df05b213ac54a8a7b14c62c1c04b88230d22191c326864b16062c1411a86df0c7e10b4a1f828303da48fc395409783fe1fec3bd84bf21a20a5c1c48b05012e10945648437091e101c21a46a587822c0452488f31612027c0978b07111222d41388b010d4a04bc47984d506820d4c5538a7b16122c1c35d887b00ba020455b861d01b622ac3739149249a20dc58286470f4218fc139937091571b7c28285170a222b6c575849f02920f4c27f488996121aec43c8a4910ee086c47782351606169432689bd0bc220144048851104a46648a193890d2206b414f88ab111123be45a8b088d4b23cc58486a5046222d2352c27109d62a541a884d489d723cc3528b08825f29ec17088f316121aec43d805d064a2a543088b0311fa04bc138808109aa0d041a88aa701b6054c5828655228e09e453144d5a5ca0c62097c2e111fa184458185a510f6017410d8231045a099c2758b05025e0d04188815301b6073c0b591830a0a18fc323924c82a7459c333863c825f0d9c0e780db0e86199c31f409f87822c0452488f3161221ec02e86b10d661aac53d8325152a027c097831f063648fc0a2835115d62a9c17684d5160e0b84138808102b6054c55b80db099a14448b38a6325922b6c7eb843527a11356359923f15d61aac18d83410b46135458185b9160a45242888ab689ab1aec8a191a7109a213c416880909aa26da097ca4911e60f045848a7b064a2a5404f85a316021aec43c8877043608d4581812f160e26f432681ff0bc220144048851104a46648a193890d22170e21f81ad27b104be5808235160608b410d8a7b0b461ac435d82e1156e04bc2758b050b7e23bc1eb87e9107a20142f183bd1e9a2baa275c6bb0caa178440387fb21a207fc531412f956e2c0458185a30d76459c09785bf160a19542f088070ff62334564847b085d04be55b8b010b461ac447785c30fd2199c41b869f0ff611ec4668ac8813f1aac35986b116022c2443d805d07120dec2758b0705c2184404f822d0b8604bc118831d06ce050c0a4815902a2132c019850714c60a0c0298fb6825f099c170835106a60c4409781cf01b6459c33387430c8104be0b2816b00ae04ba04fc2e1063e09c40ad8153009a132c04f44eb8d561acc2d186bb0b8e13ac3fc8b0323c6)) (q (ReplayFast.packedGroup 6 0x11047bb8f791f02125c45a8f750bb6180ca2b8f6d0e2a094c93f8228a6334c4477080b1017610e40a4930d21d30bf424b8a0107aa3dd42ed86df008a00f41878f6d04a643a2988c15b262148a61888f6d02920514034815902b63da47708f7f245211242229322a4533dfc0d0825301ce114c99b82fd24524c647bc5337853a0a8c7b893371edd48a604681a101ce018c81988530e2a498c914531988a60b0417e809501b604147b8829d2002176c34b88d70d0d4c460ab931926223dea98cc14926314c8e7bb931b8e563de298cc43d087611047bb8f791f0217bc45a531182da05240a28069087227bc986d0891eed3ef69738fbca5ff01ac4b880731ed600d40ef803d00664b9c7ba525ba4b64b0c7bf525b81de019421d808d24b63dc497292ff21824aa292dd25b1efd4c2e1888f6ca4b7026c20f80ef0876163423987d7254a496a97fd2a503de496692c8f7ea58702341ef8f7501363dc497291251ed203bc21e806503421fdc96152e585320a6c14e82a11ede3db47c081e704ce2642961d1251ed216340d080ef24c945ee14e843d00ca03c422b8f7f1ef202348bd8f6903424bfa932c7530389496e0f7925989ca135c7b2925782b63df28bdc08d087a0194892917b254a4aa40d59158a3d744940328f7101e2095c01d80770e2a1eec93f91eb1eda0a740ec908304463e0417e84571efe3de481981ef0356069c2698f65143e3d9a8f5d1251ee203c412b803b00ee1c7c3ec871d0f121c543dd91eb0bb648747c084571efe3de40f784e5248f135c7b2923982b23df290ecf7104ae03c4150901f0d1a421c16a828b1edd47ae21c80f1263a3de422b8f810d1a15a62b48476a3a7053c7b251c59456031c01885f707ad42262248f7e8aef3ee47ba8267249104f68db8f6d01f6058c7cf8f7d1eea0a74127830521123dac3918f7b0aee1efc3e0921524c604f40078222a1130c140ec90a921121db43e18fb8a36f250c7c083b7057e17c4133908720b6058c7b78f6b1efa055c1458f6504aa136c2808b32928744440ab8f65236e3dc44a18f6d04ce44440ab8f65236e3dc44a18f6d02c63df422580fb1f3e3dd47dc87bf242a471417e83031ee60af47f651c5827e46ee0d58f7e92870a84225908f0bba0c1411487690eda48543e18943027946de888844b01363dd40b18f7d1f721efc3e0921524c646dc7b682ab0bba0c14115800f027946de07d91b705fa44128dbc13f035244b28d1cf6d1eb6273a8c0c26f1ee145ee88881eea2b3055c7b251119efe135c888515181f611748a7d3211ec944fe0758076a25b0d8c7b9512587ce0f94770911182c63df2808c639204915a61f3844b102e0f3480885691efd3fb67f68082a20b098c98d80828a830bf41a983631ed215040ce810b0271435e1b68f9f1ee926260458988a18306847bf503ba26a3d9480083011ee64254044903b1ecd42563fb925f0e2a00147f85093811602347b78f79089e3f2a800c22924ba49fc0009000a11f09241288f6b1dc2422e42f87231ef5217e127868d01e2112c845885f211b177422592a525820f240098f5ca117420c77082ab0bba0f947be815b1eca0c14899921d0451420e07882ab04a242061f387709297109c4a55075884e3dd2833c29d24be24ec0ee8f6b1fe63dba831c1ad1efd40ee08d8a4ca05b44b47b25011801a0a8434680f1087a019439a93110fb24042810c2571ed5217e3eb885ea03f3dc415080f1048e0f9c3b88f6d0d1a10f41308f6b007601dc38f87d910bf217c808c55708ed3d6e9038f4984963daa516c2ad08820f541eb84d309e6176c7bf8f7d0dde06b432f902f0fce2062394c5dd06d6112c1e745ed89a644947bf848f089a1bbc0d69322866b1104075825b0d1a0cd403d45e78bda179a278c49d01b513b62768f4907ce46da276c3df07c63d6a148c4f109da1ada147c28f205a3dbc148901e851f0a3c5168f7101d22472211c4f70d6d107620e903b08423dea20ec423083a3de223ac0eb0e5211d2806c01f07ad402e22687f68fab107423a86290faa1f2c1ff4ffb84a601ea7e7c057026911d620e84749f3f01340414f9d889a212a7c7c2a71f9d253e3de88cb00220f1a37ac6f5129d3bce62c8beb03fe349a6f7c5550ab2291252dc12102fd28865fe855d14b5277e4ef8d8d0abe2ada4efc5590aae2ac24dac3650b3926562ae855f1bdd23660e9836691ab04a480548819102288480888d4910b221446c8f8e90df3bcc4ef486d90da15742af8559132a434c4da486d90de156c2aa886d21a621ea456c8b3209a22b24cdc3a3287926667ce899b0a9a26627cec5510aae27924d6d433135a15444ca428f851e0a348104f83812a024c7c14779a85a09e4a0387789dd3435c7fd4ee79f3a423c0c6900c93b706347cf4895912a276a516ca2d1dce0a2c7744a2d851a0a3c7874965817e1c8244ec4c70761224e459889304f2227246cc8d9145a09e44b24ee5806200bc17a4aa787463b9478a4aa3a0c62a9c2aa8aa2a0c715642ae8d5ca0bf12b42a1505da6d623a282ccae50aaa2c226b6c5590aaa2b72552d0591ada156455250598aa615345534e9d95fe156474e5055886e10cc1c483f91105413604980950e493a5e99c8b050aa63a5a825d0871f2618fa823c6070e5618f2822c305120941062c681a1038940fe8f589d6a06f) (q (ReplayFast.packedGroup 6 0x20c7be8f7502ae007c9cf8f65063240d418481a91f022d641f58f7b21fe1dba078d1b71eda03c4888813c8ebb250c7c089bf1eda2cc41378f710eba114c8bd8f7a966344441b18f71027b04f48ac4a35a1523daa4dfc0fb137e273e1338082937f099c00e82bd047e17dc2f88f7712863e023d5c7ab027d233e4df875c8ca316647bc453b83520a7c0b18ee101d244d412d8f6d253a1ebc3c4834d05ae1bb434587431ede022c3a084390ca23e0415f86030d0d0dc681a8f8085a71ddc7b540f181f64a6c7b5824728b24b043c3876d0f861da43f387ad242a1d94956826f1ee20c0415489431f0203c47b7809305760b4c06b81af036245449f98f6685a70aec04980fb00ce28d47bd917b01b503c64a18f8101f64a6c7b5828b04fa0b4c16886270d1602b405880f1069a44447bd86ed08a6123c33f868f0b063dfc2ed88230af60f3c407853b06e218b23aec0fb25363dac0ec821b00ce06cc4628f6f05461d74123826f1ee241d414582230ed248544e78f7712863e0416080db2222024400a88cf1ece05249f949cf80ce03ec4628f6f25363dac3ae826f1ee20a8c0ec8247043606cc83a82230eca4ab413e862728e23e043148f790e56487c253837d02ae058c27d475d80ce03ec4628f6f054606cc94d8f6b03b2086c0b18f9f0106055c7be8f750032007c01a8f6501b6409c182824b05823dc41118f8105161d944e78b2d0eba0f541038f35072a2cc24dfc9bf1eda099c2fb8f94937f11547bc84511ef610e403380fb036651c47c089bf1ee220a404d826f273e4f424dfc2ab01f64a6c7bc808d1efe3dec12780f11ed6076410d815720ea3d941119263137d51c6160903508b200ac06d50759eda0c148ac5065a0ea122a516cf810d1a110407885db053203642698a2d1eca01840d48fd51eda0adc7b790650fd6197ca37c6ef1efd3f560d48061061224d495492bb2582003c11549358012002c49a4a2d87a228b21c7c08b03ba24ec7ea8f6b048e09441c78ee0822308ac9368110a8db0a2c12b8b2ca8d706740cf94699eca519e1888f72a8030c440a7811d280151960ed82a3049a0892a31c10528c351747bd5267a4ce01daa25c1051ef6517406e80fd1dc204047b4944b1eda067401d808b018e0314a318f7728c208fc122824705fa01cc4258715054a1cf47b9813f06160c4c26993baa8c704047b480fd1dc204147bd80dd26420ee2a30c031018e0f5aa2ec43f1efd512e0ce82a32269510614d828b13c5474e26984e523a550ce0d581a11eca3da40ab91eb1dc145de15e802d024245dc35b91870dba09128bbc02f005a0af42fd8245076645daa03c73d27f20bf4188813f1ec94fe62f88460a7e704447b25203887e480a9ecc62705094f460b18f750862107c7be93c387d62dd287fc4d305564f0c39190ff1ed54f0e3b49215060a04fa9dfc00f04493d2612380ff071e3d229cfc04b1e914e0e123929b01063dac00f8feb04963db27f5c5f71f2a0f5a7eec5db0d321a1a28dc06701fa036a0e0c2fd062248447b241bb8a363dfc0dd84d71efa05647b481a124fe4c6417e805f01ba3f747b983111eda094c03d871b0e3e1d643ec81c10fee002c11141c18342037406380c301824cdc7bd858d0382157c2394fdd83424c640a1805f01ba030c3e493830fee3dc415482ad020a3db47c08f7b202216347bc81c524521d5c9cf93288f9302249b5451b9efe06ec26b8f7d02b249fc1f383bd1ef604147b8825b1fba0d9a0ddcf7f2632017c06e81bb0a360f9c7bd80f5020a3da43e48f7103423de4046903327060a749858f7283773dfc3f687bb0b0607447b481a10af615fc29b86ed03760f1c0f7836b1ef23dd48f9859c837707447b481a100be037406383e307ce3dd47bd810523e612147b88f79011a40cc0dd93830542176c7b992f51f011f263e487ed2632031c28d83e307ce3dd47bd8377020a47cc21384870d2e3dc429b84150d163e04313883b05423dcc32d83110bba3db228dc1492632146c7b481a101ba031c06180c102323fac7bd8105266e248c7b64feb8b1a36b228dc0f503a205641f38f7d0b12135c5758feb0f6a157428d539f848e09647b5939180b24d3a9c7c0dd018201ec4d8807504a63dac01a8f6d03be3f32037c06f0202059498c8149020a3dec06e80c72452125c7bb931d07ce1f0c38f807b136201d412382531ed600d47b6934f8bae4d3a914c1051ef604047b480dd1eea107ca2b83ed0e3e1f642398fb38b1a3dfa0ddc1bb00de05b406e80c701863dc408392291eee13cc50083d5005e0dfc0a78fb321d20c3c14e8f6ca45306ec03781071ee2096c0b6805f011a0374221836f078a3dd499f87150e361eec93f8759079e134c9c18f731fba287c7b3819b1efe161c0e24fdd85fa0c449148f6d1fba08a29c1c19f053e1fda99fcf7104b603747f88971006a00147b590c10bae3f547b681df04c20852808c3111ee60afc18783172632050c0a2806905fa025422b80db01ba4cfc7be81591ed24dc48088f6ea6e3067c04582a50e621eb4910936b82fe3d9a9b1c63905094d8634b8106a687022c15292a8a67f037422b809500de0afc282816d02023dc414f825b25fe1c743c482d70d1617c4856868320b64cee313891ca6733e04991c44d1efd4c669888ee1016202ec21c814905fa4c647bd843d0876) (ReplayFast.packedGroup 6 0x1d14931825300e23db4184819901aa226483d80e91ed646de13a8f70a15f49a403d4651a6c63de2067c4450ca101c606780711ec5421606b80c3091d01c60388eef81da03a4117cf6901e23b82038c0710f0e4af48424071845e033c0388eef1eee09847b585f708c23dbc14d93129ddf42bc8db873d019e3bbc7b982611dc2197c7b54eef833206e40db8f6502163bbc7bf51b78e2a421684290af1dc145ce14d828b22e542be13380cea10b033c13282611ee23dac7f6c0e912e108be0678261019e3dac1178f6384ca3dc2792cf7523fa3dda3aec1b1035e1d72117c22f1dc200ec17e807101d201cc38a873d13c6197c7b949e3837206dc3aed3071ec9197e074829f0a77278c1458fdc845f033c078826311d5052e1ed8f76819f08bc0678ee1028a197a067c0cf045e06c47b480e700be3dfc0dc8f7300e2066406180d500e61c7495e8789029608f447081df1ede3dac85793431ee2113421f82e71f021a6c7bd414b828a08ba067c22f01aa033c064803b007a3dac7ba81df047e08f436f830f02963ef2117c22f0cbe14ec7c08f65018603547b18f770eba176c7924f6381aa471451fc5f7047d26465198f6a8a772644061801d010608be7b2853b045e3d9229dcf6903663dcc7bf81af1ece035451f823d13220bf47c092110a761d1251fcf6903663dcc0d78f6700e2079c7b7833303962dc42ac8a3e845f3b8403880e7045e3e044c881df03ce3dac7b7803b00e61c5438e873d0f123d8ca3b8f729ec706640db91b7021604ea117cee101ce01c40cc9323045e3d8c000800300764a347b582a1054e3dc47f08f6e9ec701c411780e703323d8c039800921093d8e02f80710332039c11792e1250a3d9c15681b71ee5233e01d8f6a8da7035c0618f630105197e06180d51fd901c60cc80c301aa091c32f8f65037206c47b98f7f1ed201c4467824302b63df4a3a858b1f0211343778f9f0bee3dd43698f76919f197c0a28f648cbf091c467865f00e1233e12380d5047a0074061808300e1197e32f85db048e17c42fb8f811eee1d7622580c31f3e3dd417e80f11ed24fcc7bd88cf0eba3dca9f9c44b06d603bc1ef93f307923dcc3df81b7242a042c515c0d31efd197e12380c301aa3c9209fc44b1f0101c606a8ee100e2416c82040719dc2017c0cc80c301aa176c2f885f70bea3e047bb844b00e23d940dc81b503623dcc7b38f7f1ed20ab4377808901ce0f1439688531eea4ab43f5865f0d1604fc11e88e103ae3dbc13d82cd05ce3dc209fc0cf019208ec12c830f02963ef47b540718be23e042fb8f7708963b8409f80711efd04fe77080d5047a077c82040719eee13947c085db03320bf409f87470f8628ac1e78071001a004494682ad06a63dca4c8c0d5132151de85794711ee151d606a81450be2090a369c4d70da615fca39c7e70f7d28ae27283cc840b1c5439e8204845f0bf406180d5047a238412181df1ede3dac04582a728e628ac1178ee0a8e70c0c7b9547181863f229f9c199055a112c99093d19196283c045800d1ede0f3c2ed9086a69701642eb8214a60f48447b3529da30e0f527cec4971ee928ae0d98f691f3a3dfa117c22f14554a060418ee0a36f17c4269803122b24c847bb515988b20f728a8c2a71f020a6c7b885f1289544460dc814e8a771ebc983434d869a14ec7bd434d81363dd40788f6906223dcca3582fd222217dc1a683df1eed444613182b1269608fa1a6c5db0bee17c47bb8f81087a0dac15683c90f7e1eb4a37834ca0eb41f4820c2591ed51176080845ca04f14f41fec17b0abe0ff279ac0eb208115e6123845b04ce099413085f11dc23dc42bc8f6b00763cd47bb83e7227e1c5438d92c50eb2409c8f58f6920823dfa813cf71057e1a0c313827d1fbb1d0c7b74f35807617c422d845923f63cd47ba862707da44fc38a92c50f6609f47b790ad1ef2107421d836d07fd3cd615f84590d053c162c78f73087a1c647b682bd0bb63c141338f249e0b176c38c8f6d01e23da4077819d00ca03f47b888f31ede099c843471981e23da407780671e6a176c2ee8f8124b63de438c80fd1ee20a7478290a88e33115c04a82c101b63dfc0db84e51ece022494087191ede0a745f68f709e6b07641138f059e6a1da24a1c9bf0b1e3dcc0788f69033a3c147b6894303b203fc0338f5d2152486c1138f8105320a747b784531ee23f2c1ac8fdc9e0b099c467c2bd01fe03c47b4819d2492020c4678f74937f163c7b980f11ed20674123824b04aa3db47b8809b057a03f488280831eea422417e88cf803a0dac11f85db1efe1394782813e8a833e4c189830b0d6e026c7ba836b211203c47b4925b07be3de41e487bf242a15022c7c9bf1ef603c47b4819d01de0c0c46792930eae163a467c0f11ed206744674f3581e23da4077819d0eb2163e2c781c496630c0c0ec824b0552088c4fec769258248549548009027126fe18180f11ed206743ae8f6d03b2092c154822312871da490a88cfa64204fa0dfc1c50ab206fa3aec0f106820d9c29dc69d13f9058e1318366827b0c0c7b240f181f604f47bb89430eba3e047b980f11ee209bc7e4413d81f604f47b682671fd6007c041413d81f64a6c7b5813d048e233c7b994590ed248541378f710602055c7b2853b1efa3dcc0d4813f09b23dfa09ec8cf1ee6086c07d81631f3e)))) (q (q (ReplayFast.packedGroup 6 0xbf415f8071021604e490a871b12e23dac2f8905a821704240bf810a93c70a947b7479b83524af403080eb26863dbc38a87bb001200443fb82a9053e3db47b889e31dc21e6c2ed8603102e3dda4f1c2630be2421a4e5c0eb28ae3dd4973807507ce0fc47bb8f7d1f2617dc14883d8928706a403080eb0002001c001803b02723dac3a3929320fa1f0c2ed88171eee180c7c0883388820ab495447ef811603ac129830124364b048188f7e8fa70abc13a417984a205e23cdc265210d1d9e22c8071056a146c00c88288e8b3db40ec8f771eba1db496087c324b2112c15585dd00c61ca41e78f75001a01347bf80f11ed2068495480dd01da4604041411381e23da4082826f1efe0684038806712ca1c647c0844d0106007c04d8f750e463dac34e85db0e8a3db40ec82ab0f363ddc40f84510ece0f549cf82b30b06134c1128f730ed21bbc089479b9efe3d244e58f5d1efa1db40ad87c31eca1394394474580e2019c082826f12ca1c647c08f7f089a020c00f87231ed644147f582fd069a3ddc4a18f648e330ad496546d3a6863dba2c7c0e700e915ee3b6927f0f861c541e4800700f106ce2258065054e022c0d981ad045f06647b941b387ce03ac2258065054e022c3fb8715045e06cc2ee8f6d20fa3dac01d907500ed06ce04582a70896019407587350f861fdc38a83e7036508be03280eb0e6a1f0c3fb871507ce176c0d9cfe9102d06be075806501e2026c7b48f7503420f7c953419981d60d8c7b481a124e23cd2077c0ef028f09547b540efa536031482d824f1ed9033e2fb8f6c816b03c47b48f65033a43fa038cf7f019e3dec05a8ee101e23da42c6843f01d601c47b68063033203bc7b281b9036a3dcc7b382a901124bf2077c0cf1ef610fc05a8ee101e23da407581af1eee01c47b680d701de06dc7b982a9061206cc2ed83db0b32134c7bc808d141d03be0388f6d016a3b84077829d1ee2481c7b581d91ece033c7bd80f11ed2163421f81af1eee066406b830526e6092c3a2874724c61fbc11385db07b616642698f790a7a15ea077cf670112042c0678f7b087e03ac0388f6d03320c1494640b5816a033c7bd80eb035e3ddc0388f6d01ae0fc41f68f7d1eea47ec24b85db0bde134c2798f7f1f023d9477882ab1faa34047b981b71ecd02d60678f7b28ba033c7bd80eb01de3da405a8f7303723d947bf858d036e042c03890451ed902d60678f7b01d6051c05a80ef1ed201c47b6806303320aa43988759043b3dfc2c681c4836701c47b680cf1ef603ac05a8199055206bc7bb83091faa497426982470da502d60678f7b01d606bc7bb80711eda035c0468089016a3de47b3837d036a06dc7b28f731faa134c1ea40ef819e3dec07580711eda066407881b103663b847b291951ee503ae07580ef045d051e2ed821d1dc203c47b481af1eee033c7bd80711eda035c1eb83db0b320dd41bf84d31ef210c4046841f028e3d943cd8f73036e3d9c2a58f7f0a7a362a10ec5db035e3ddc0388f6d0332035c10e83d70b320dd47bc8f75011a00f41298840843b01c47b682a9044208747b990af13c506be0388f6d035e3d940dc8f730552033c7bd81b11ed203bc2c78ee107ce10f43ae85dd0e323e023aec2531f851c660678f7b035e3d940d88f6901de10f40da8f67011206640388f6d00c606e47b982a90fee1f4c7bf858d0b1e3b841f384730836480c34587310fce035c06a85db0d0e1bb447b857d0c4614dc29e82471ef221044fa803d1ee9163e0d78f6502b6033c7bd81af1eca06c47b48f7f0b1a3df42cf83e509ae051c6d641afa642033c7bd81af1ed203bc21e858f1ee606dc7b38d0100e23db414e8f710b1e3dcc0678f7b035e3da421e80ef07723b840388f6d240e3dac12583050e31163e0678f7b035e3da421e80ef07723b84061929b0b1e3daa0d7c0cf1ef610f40388f6d01e206bc0d98ee11ece3dfc7b980eb09ca20ca3a7c2831edd033e0678ee101e23da40388f6d0eba3dc414e80ed0e9d1d7606180d504de4c023a7c0711eda3dfc778875d011200247b381b5036e3d947b9874f061249b451a4ef18892402c7bb4a3580e23db40678ee10e4628d23aec0cf1dc21c8c7b580711eda018c0cc873110a648549318ef10eba3d92778c0711eda06e47b9830121511d760678ee10e463dac0388f6d00c606643a7810b036e2cc47b9474f80e23db40cc874e819f01c47b680cf1ee606e40db8f651ece1d7490a93728ebb033c7b98f7f036e06cc7b480e70eba3ddc8058f67011201c47b6806303321c6c9878f6b1de21cc2805c44d088a211e7c088471ef13bc60388f6d01aa0a748db475d819e3dcc0db8f67011206cc7b480e71efe06e47b2810b00e23db40cc80d5089213947788993242a3dc438d930f04ea3daa067c0711eda066406b80c305521d747b281b503623d9c7bf8f690112039c0678f710d3a402c3a981c50b06123a805c0711eda018c0cc90330fee3de422684491f023ddc423c37d2069033e3ae8f6503623da407381b51ece02247bf80711eda066406b80c304a2033c0e28583091e01c47b682a900c606643458697108e3e048058782819f1d747b281b11ed2039c0da8f6701123dfc0388f6d0552018c0cc87530eb21fdca2a84490bb6033c7bb475d80e23db418482a9033241ec3ae8f6901ce44d283dc0711eda) (ReplayFast.packedGroup 6 0x3b820bdc2e31eda09a40588f6f0872018c08d8f670112047c05787751eee115422c8f7f0a963de47c081a70a7a18a44298735034a498c3e88bb7243605ec30c8cb9064a3a9a3bac2e31eda09a40588f6f0872018c08d8f67011202bc084877507fb3e0422b8f7f1ef2069c29e836f0e621cd494187d107f91dd621c811b1ece02bc7bf85dd034e2622134c0371ee60b8c7b6811b023e03ac0de8f7b1f0211442278f770a9609ec1348ee101d2039c7b8854186c63da2134cf6701d63dec2278f791efe14f47c080f11ed203b47b8811301e23da40768f711eda03ac7bd84511eee17745da82690e8a3daa13dd08f1ee2094c7ad8ee08163046c7b38125087200dc7b982e31eda018c08d8f67011202bc42992a90e6a498c95287d101623e0413d8455089e3ddc7bf8f7b0bba1504009836b1eba3dd48478f7101360664770454188720f2440b83e524ae3b8213dc11b1ece0224057843905c63db403187350fa202c40168285034b3de421c8089015e018c39a87d10c4e3c240bd853d1efd05ee21c802f0036100c200836d08360ebc7ba40b1887200b422c84571eee3dfc7bc853d06de150201bc2e31eda018c08d8f67011202bc084802d034a02c40de827b250600dc21c845908ae1cd47bb8f7f1ef21f4429e89cd06de0ccc0bd8402806f02c408f811d0bce02c40de811b1ece022405781a505c63db4031802f023a047c2b987350fa209ec9418109005a3dfc01b8f790a7a27341998f6f050a18dc31386b708060dbc7bb84f722b100de7b380370e1f151420c403780c6189c31c80371edd15ce7bf8449088a3ddc7bc8423a2b215cc211427b816206f408d8f67034a0b8c7b680630112047c08e80af005e1cc413d8f7e8afb4d8c7b7427b88923ddc05583b2837b0084013807101ba03ac06d84531ef502c608d8f67034a0b8c7b680af02120084013802d00e23e0413d80dd01d6036c7bd8451089e3ddc7bf8f790bba1bbc29e870f09ae3df405888190f9e21dc421817b8c4e0a147b740b181d63dec7bf844f1ef214f405892830fce05ec2be81bd02b23da2387d04f28e620ea13dcf8102363d9c0d282e31eda018c04480af04f64c8c42987312552498c3f392a50e1e134c3ba8f770bba0f3c00993328eeb134c08d8f67034a00bc2798f7f1efa1bbc81780bd1ef51c3e08d8f67011202bc0d282e31eda018c99188530fd6498c0178f7f0e1e17741ec8f768e1f1bbc1718f6d015e00b443b8627050a3dbc4cb82fd0e1d09ee7c082e31eda018c08d802f0bb609ec36e86df0e1e1dd4220844b1ef61dbc7bb47758c4e176c7c08f67034a022405788530fd651bc330470f82363d9c1718f6d015e00b41428f6f06021c3a13dc5db1f02046c7b381a506820b8c7b68063023e0474057801b005a1adc2dc85b1050a3dbc0ee83330eea09ec9918989048e084c7b581fb1efe1c043778d7c8eeb022405781090eea4ab4941872d02fa112c22385371eee487c7bc470f834a018c0448333132e33943b492c10f5a4aa432b834e85c7050c171460590a61ebc91042e3823e0474016824505c63ddc2fec5fd0c0a1ada171c11f023a00b4122823d02363d9c05782671dc21c3c09282e28e1f03a47b14541a7b2100a171c5fb04ce3b847c0844b00ca091c0449285007609847b54125834e3dfa057c299024a3e04016870f015e17c412240af824a3e0438785f105e60bf40928f8105c61c3c0578299005a08fc12382651ee20a6c14f8f6f1ee618dc18883130d6e3d940918f670a82099c7704541a5c20a9601d905b1ed50496171870f053200b432382a11ee20494216826384ca08fa092c2a11ee21c3c14c802d024a099411e412585c60a9c7b7863b05423dc41568f73024a3ddc38780bb016e02bc14c8109005a0bf4179831106261adc7b284af02463d9c13185db054a3b8408985411ef50a961e281391eea48548f990730e363dec7b583e71361098e11f907d048e098c7b58ee100764b82092c2e30e1e04947bc89a7054a3e024d3c02f005a3f4c301863505e6282a152c0270532008403881251ef2115406d870f005a0a847b882a505be08f2152c1251ef2115417182a71ede18ec01782f325390496171870f07f2269c17982a51ee60c440928f8105423dc47c9863c824b00bc3019159095645dc09242a585e60b8c387802f055a0a947c08f6f0c0618dc505d18722b1278e010802701fe4d1a4d3c3f905c61c3c14c802d048a3f4c21642e38e1e0b8c7c082a7204a3dba171c70f0532042401682e308a6116422b8f7b1eee3dfc7bc89a7048a0bf44e789e31eca1394069921703dd278e016870f0532269c122811f062e0c447b9934513c5273e1f392c31dc1269e171867b0bb6115c7bc8f7f08b23ddc3878299021200b403882851ede0a947b9835d14160bf42468f6485c71c3c14c8021004e00b403880db050a3dbc14d8f710be21a0c171823e8bf717ec9d2470f9eda0aa47b982a3134e3dba2b9c4570c6a40f2148d0ad1edd07ae8188f7f03d207ac1488f7d03ce00c400e83d71f023dbc153808b01d6031c22a8f790c8a18a42b989cf1dc115ce2c4844100be0fc496c818b2142378c6df84770ae61c3a818c03107b1402e17893670b79044615584e50bba04427f4c06100c64c2c7b24f498882112c2238f7b1eee3de404a881e946b3da406e8f71033a)) (q (ReplayFast.packedGroup 6 0x3ddc01b8f6502120084013802d00e203740758eef01b63dec7b8844f04ca47b47bf8f7905fa123208dc03702de50d4016811b1dde3dc413291ed05e60c7208dc0371eca3dcc2f88f81016201840678f770896068c057808910a61ebc08d802d0e9e053601b8f650112068c05780610c09046e15b8f6f28de0d3a067c14d0236033a171c4511ef509ee01b83051ec909a615982b91ee23dbc77782511311046e01b8f65060a046a0bec2531ed9053601783d702360bf401b8f65005a03641228141860a3db208dc11b1efe00dc7b28439035611447bd80eb021202bc22a8f79011a4a3208dc0371eca02bc017801b00e20f541eb84d30bb605347bd811b1dc203c44f180ff1ed2020c0ce824704661eac7b6411b82363dc401783d50956134c1eb80371eca04247bf81ab0282485477785db006e3d9405789ab1eda17f430181211f023d9c2268d00823705347bd8021004e01c408d81050e324ce20a6cf7f01d600bc1eb85db07aa12ac26980371eca02bc08481ab087e4aec04489351ece3db409085fc824b049403b413d84a205e4092c0050445046e01b8f65021200bc08d82b105660abc7b68f731ede0f541eb84d30bb625e408fd26d132d046e01b8f65015e04240178021004e01c406d80dd02023da40ce928d01123d9c09081230be502c609e8037815e0424017811b023a047c7b38089006e02c40928f81056a0b0415d82bf1ee23dcc7b78f6d1dde0ccc0318269029a3ddc7bf84231ef22734222927a829b00dc0928f81056a3dc415f8f6d049e0b047b982bb1ede1c9c01b81251f020afc7b6806302363d9c1608f7305763dbc19981dd056a3dc477780b101b202240578109005e1d9496092ad24fa4aa4140817d0886189c0a64269824a3e0408f811d0bcd049601b81251ee20acc15782b11ee63dbc7b682690eca09ec2ed8301132d09ee1348765006e04947b882b11eda0acc7b982af1ede09ec7bb8301106109ee01b80d90e9909a608d8f67006e04947b882b31ee60abc7b7833305623db40ee80b101b202bc084802f255a49f4140817d0c4e18a40a6c53708323de2092c03701b2047c08e802f005a04947b682691eee09ec2fe83dd029a090213dc2691eee04947b6803701b200bc11983d684d3046c7b38037024a3db415e8f73056e3dbc19980b11dde022405782691dc2017c22587310f5a51bc1a54269806e04947b682bd01e24e4a092c037018a006c092824704a24a02092ceef016200dc06c811b1ece0224057802f1efe11340928ee103363ddc3a88eef13123dbc15c8fff1ee5066e77785dd1276422c7b541258162018c08d8f67011202bc4299263024a3ddc7ae817b800a4a12092c03701b2047c08e802f0be502c608d80ab824a3d9a01bc11b1ece0494013802100e202c406d819b1ed203d40558f8108ba3dc4220817b01ba00dc7b982e31eda046c7b3808904d2419a0cdc0ab1f024c8c08d8f67033609a40558f8102f6009c01080710162036c06e82e31eda018c04480af005a214c3f5827b131214f2134c2691eee02c4017875084f7046c7b3819b016209a47bb802f0dda1d441718f6d02363d9c04480af004e008403880b101b603740bd803708063dca134c2691ef202ac7c0817b004e008403880b101b6037401b8f7305c63db4031811b1ece022408f80af005e177422583fd1ed2066c429925d0fd61c3c17e86270cc21bb41ae426981563e040bd8027004201c405880db01ba0b8c7b6806302363d9c04480af005a111c13486ed04f63ddc2ee83fd1ed2066c42989890fd614f67b793d90cc10ff606e80f101ea44943b88ee084f702c401783d504d21bb40558f81088e009c01080710162036c06e82e31eda018c08d8f67011202bc2698f7f034e14f439887e70b0109a603880371ee609a40a6835c84d309a47bb80ab1f02111c0bd8027004201c405880db01ba00dc7b982e31eda046c7b380af005e0f742ed877484d302ac7c082e31eda17743e740ab82f6009c01080710162036c06e80371ee60b8c7b6806302363d9c044811f023a02bc017827b0fa2189c31a8f79015609a42b986b70c6e0d747b782fd029a077490d876525824ab43e592a9050205dc1fe426980e200dc1348f72815701c408e811f006e3dcc3e886351ef209ec2ed80ab0f9e3dda31ac63504d21ada3e8c27b016200dc7b9811f023a179ca0847cf82f6009c01080710162036c06e80371ee60b8c7b6811b1ece02bc22187759efe02240d38403a4ba0bf41ae427b82f6009c01080710162036c06e80371ee60b8c7b6806302363d9c044811f023a02bc017802d0dda1bdc35b8f7f034e09ec7bc8445206614f439887350f061f9c3e8858109a60ff41428f6f1312176c341868b245a0b5c7b843fd8c4e16e4201915906de3dda0bdc0b1023e0474017817b0be63dda0bdc02700e202c41718f6d02f63e048478f710a3606920bdc02f0236047408f80b1004e008403880db05c63db42f3857301ba00dc7b980631ece0224057810904d21adc7bf81a70e621cd494187d102f63de413dc6350e1d09a637b831506b905ee0d3836f204d02c61718f6d00c6046c7b38089015e042421c826902f602c47bb827b07f902c60bd824705c63db413480b11ede10e4063806302363d9c04480af08aa11647bf8f791f02069c29e87350fa2211486b81a584a6) (q (ReplayFast.packedGroup 6 0xf76a208f6e86e751ac0e24371807603742c780771ed2095c0808f7085a70944777932884c70dd477784770d1a0dc20dfc3e907de3c9205ac0b51ed906162d985d8829b0afc2f8893280f301e47b8869708a6116c0a680c501ea03fc77081851eda098c0df8f6f069e0a7477782fd07760b4a1a7cf711ed23b847b6834f1eca0a7412d805f1dde00dc038814f1efe134c279852b1de206847bb903b0232176c1f186230c3a3dd42eb8270837f01e47b8845b029a03d47b480ff1dc2114c34b81851eda0d3c7b28263053a096c02f8eef006e01c404581bf05fa053c7bf852b1de20684479928520763dac01e85db1eea175c30e41bf80f23dc412d8eef24361da43ac90c1037d0d3e182881a84c7053422d80f501fe05b20decef11efd06167b8825b018a3bbc2f8905b0d063dac313891d08c228d432f9468829b3dc434b845300e206147be834f037a036c0498f6f04c63db42f886870d06483c0a64263849e3df41a7869708a6098c4c1921b0bb60c0418286870d063dcc7b2920f029a0e32131c24f053a3bbc131434f9dde0a6416082bb057e3dcc7b78f6d0602093c90d8263a58249fc3c3871505a20a2c7b587231dc201ec1f783e91eea3ddc1ba9034830b1a5c229848f09163dc477780710b2a3dfc7b48ef10342098c7b68063049e06142ed8373069e0b0415d8f731ede0c049519342869f1a0c1a780da86e7019c0348269a05a3b82131cf711dde01c403582bf0be224cc19782610d06091c99d41859dde01c4031829d049e0e3c81d8f6f1dc2024c15d806701b501e634b845300e204140c285db022617c42f78ee11eda3ddc02f848b091e094c03c8f7d0b2a3dfc7b48ef10342039c1e28f75084e3de4131808d1eca4254034933680f3094c1f482691eea109c7bc844306de0f242bd87c313061c7c7b780790fa6233a134c03d06d601c412990ef00f23d9438a80690f7602c405783c8830b01c42298105056a09ec7b683730d2e0614245848f0b2a3dfc7b481a104d23b841318f6500d202c41a7d04d220214b430e427b84ca24ca134c51b04de1c82131c0e704a622641af8f72830b06140dec06700d205a20c2c4530d2e4804907837300e202c40a6d04d0c39048e9828f72823f135c91c4109856204247bb823f0bb601c42f88f811e920f14073854082130ac451f40d3a58a191c03882bd02123dbc31480d31eee17dc5198f6b04fa3dc4132823f005207ac40f8f7a8213111c32383f902123dc41329087085a4092084c08d006e3bbc084846106223fa47b287f7034604465268f6682131eec03885db0bee17ac2fa8f7706de0f3c26994011eca20bc7bf40d386de1ecc22388430c5215441ff40cf830a3d9a058c1050e3102be01b8029003200ac04a8f7908863ddc2f78f84806f033c7bb90891efe00b408f8f6d01620af401b82fd047a02bc7778f62815f04447b380b1006e0bf4016811f1eda0af41228123024217ec0578f6f01160d3a057c92d0e2d00de08f8f6d01620af401b8f650356033c7bb84e502223d9c0918121015e042401680d30e8e1f0c0a692bb011602340068f6f1ef20f3c2ed9025048a18ec18986b6829b00b4777814d04c63dc2058c11f1eda00b47b980b1037a3bbc7b882b1029a098e2ed8262837b3dcc0678f77021200dc7b280b101a61d1c3e19293023e3db40d584e502223d9c0908061015e00b495d9343001a3dbc1e782b70bb60f741228f81063a3cf436d86ef13c1047e13d82691ee2033c7bb81bd1f02177408f80371eca06ac27280af0212053449a92ba823f033c7bb80371eca042415782b31ede3dcc184811f01a506f61348f71056a0f740de43fda25a3da21eec02d011602343288f6e837b09a47b882b5037a0d3e01b8f650356033c7bb84e5015e04243de4269806e3d940d580cf1eee139405781091dde09a47c087bd005a022c0468f6f1ef20d2e31c8a0284d33bbc01b8f650356033c7bb84e5015e07062ee908f0235066e0d5913482371c2444483ce8223066c0888f8102363db401b8f65034602bc0138071056a06f40e0851b226a3b820e0c1111f0200dc7b281a30112033c7bb8061015e10e422b84530e6a3de47bf8f7b0f860dbc27289cf078d066e01b8f6502363db418280cf1eee42247b88eef069d044608d8f6d006e3d940d18089019e3ddc05785dd08960d2c0888f711dde066c0e08ee1061209a47b941118696033c7bb811b1eda00dc7b282af05663dbc7b981dd061204447bf434b819e3ddc08d8f6d0bba00dc7b2834b060a05321a5c0371eca046c7b683050383033c7bb844b069d05360678f77006e3d940848021004e01c406e80eb01b63dec2278f7f091a3de208dc02d023605347778f710562098a0a6c1c1006e3d941a582b7057a3dbc7b9830302990d2e04480371eca068c0578061023607043989215019e3ddc084802d048a0bf451541c1819e4c3208dc0cf1eee00b408d82bd0696070411e82fd21120d3e01b8f65034602240578109251907060e08f7102360af41a580371eca068c04480cf1eee018405785f11f02099c22582611dc21fdc7b5871512e1070601681c104ca47b20e0c089006e3d940d180af02360af41a58061019e3ddc1a78f7b087a1cc490a81c0869f046c15e834b0112033c7bb80371eca02bc010802700e2041406d8f7f0872503a1a5c5db019e) (ReplayFast.packedGroup 6 0x44c06d41258bb601c403c8f810bba3ddc228881f022700ac1eb40f184ca0ac407893011ef503c62ed8265210e3dbc03881131f020ac449980f11eee004477081b31efd044e1328fc881e30ac40088ee101ce0b8a077d0130076499a05ad243047d0196a008f7280c70a2c16a40618f0a3d9a021c9211f0100460788f6900c63d94030819d00ca3dec0758011048e09bc133826d1ee23db47b592e5060a42a43b492c124c648543ac8787027206bc16b800908ca214a008c0651ef603ac0788f6900c63d940ce806100863dc497280b51f0200447bb85ef0b323de47bf90330b1a4992008c0631eca4c840788f6900c63d940328f7b01d6010c7b892e5087a067446580ef129e3d2c50783df00220bf47ba83cf1f3e176c0628243028103be0318f6500ca3dec0788f69033a03ac004813b25261d5c10e40b580ca3dec22080431ee24b9407580f11ed2018c7b2819d00c23dfc2c681af0eb61d4c3c487f72266022c004824f1ede24147b682fd11c1010e0788f6912ca01947bd80eb00c63d940ce806101fa02d47c08441240e020c7b5801f02ce010c7bb8feb1eda0c1415589fd2151010e0328f7b00c63d941db8043137e1d1205ac0651ef603c47b480710ece051c7bb925b1ef1019603180f102ce018c7b28f7f00ca3dc412f8f7709ca09bc03c81130d3a188c9558f810e463dac29589bf17622eac3268bac80cb01e47c080631eca03c47b480ff1efe11343918f6b033a018403380711dde4b9403280b504ce3db418290a916624b047b99093255102d603c8f8100c603fc041801f0ede3fac05a4065a5ca3bbc03c8f8100c63d940788f691efe11340ce8f77024a139400e804d11963dd4394836b1eda0f3c13385db27a20bf41204063a4ae018c7bd80791f0203bc07f8f7f089a01943918f6b09a603c47b4806700e2162c0e2845104be3dc412a81af0eb61d4c3c487ed22e615fc7b786ef1f963dca12fc4510226403441441c581e23da407780631ef63dfc2c580791f02113403284d31eee04940268f751f720f843df87590f6a06bc28f8f710dca09bc089869d0c4506be77781c4824b01e47c087231ed603fc041824704ce1d12032c0f121823da2031c0f11ed2430403280631efd019607780f11ed23de492d8f7709e601947be406380c63dc404d8f7501e209bc4b2812508b603bc03881471f0206bc279882906fa3df42cf8feb07d62df49cf8f6c835f10fc0318f7101363dd409280eb08b603bc26980f11eee0f7c1b583c70f7e4a943f387d70afe11dc3268653035e056c2cf897c828f115c15a851a81df03c40ad8f7d01de051c7bb8f7b024a0f947bf859f09ae36b20a3c0ef1eee00dc038814f2622056c7be80f11ed21c8c03c8f6b1f023dfc0d0858b09ae051c7b88eef04aa07143a28757254a15da0a3c0791f021c8c7b5809b069a468a077c03700e2053c0ad8f7d01e23da4033872b1efe06840328f7b08a227ba032cf7908b6018c7b8826f013603f47ba8431083e4e0c9e14063824a4b9416280f11ed203ac01b807100ca3ddc0e28f7f0ea610fc031872b029e3de48198fe906cd018e0788f69038a1d4c3f68f7f25ca0b14269814909ee13d42bf86ed01de1fdc0318f6d06ce099c7a940ef811602247b78f670e2e0d9a032c06507ca495a032c0f11ed210f4032812525ca03ac077800d25f904960788fb31ed103be0788f6924b63de401b81251eea019c0268fcd03ae10f4972845b00e2051c95292c1078e134c0a782fd02b603bc9578f6c828f03ac3ab81c4824b056c1ef80f11ed2496c7bc843d00ca4b940758f7d0b2204940e28f6d0eae1d6c3a9824f211a1e243fb88ab05ae3e0404585db0d160a42092c0f11ed23df42c8925b1ef20f7c22d80ef81e2099c04a8067006e03bc12a8f6b03be4a6c0258033018a0e0c12f868102cd03be2d08b7c8087099c0788f6924b63de41db815b1eca123495283c91ee2051c7ba80430bb63e540778124828f019c01b804d1f3e3f3406381df028e0492021c43d07be010a1e4c43d013603f490391051eea3dac17e83df06d626fc78283c8891b1d5c0788f6902b63d940ce80eb043904967bb812510be3db2092c0f11ed2496c7bc80950d1a0a843238067087a0194075845b00e2099c899878902b63d940ce885328a222da08fcf771eda047c7b581d9091a3e047ae92c10f0e44ca08fc29d00ca03ac21c80c7006e01c442f8f8108ae3de47bf808d06de273c08f88530fee4aa49318715254a0f1c8e982fd024a4a6c770411f834206ac7b48f6501e2047c77081ef09bb1f0c38f807a891b0a7416284571ef23dfc4e7808d01d610e48bd8ee1007647ac420842383423da2198c2c51f02115c7bc8f7f139e0dbc04681d700ca03ac21c803700e2086c0ef81e71ed63dbc14d828b2866214c9548f1f25f24a9413e83c7079218ac8e984e309ba13942ff8f650662519a13dc1ab035a51a2073c0e708b209940f58a3e81cf100c038827a815f039c17e805f006e01c42118f7126e202bca30445d84b23dac2f8907c815f0414158807108723d2499780af1f01108e162896c82173dc412d946b05fa3bbc01b8071012625b47b9831106260c2c7b292ff0e2a1cf408581388807100c132910c880741f47b5803b02023da40828f7b00be0374a35825900e6099495e908728ba3dbc9a1944b28d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18415b8f6f057e3e040118eef058a18a4069824704c22472069c061056e3dbc15f8f810c52039c0118eef058a034c9c8891c81cf018415b8f6f0532008c0088ee11eea00f41f180e701df3bbc0088ee1048e098403b8f6b0e3a0a2c4c640e780223b847ba83e301ce018415b8f6f004603bc883946d1ed503be0088ee11eea0f8c01e8061057e3e0422582b71ede022c14c802304b63bbc0088ee1108209ec7bf40e780c20afc7c0844b056e03640118eef00223b842ed85eb046608e40738f7901d63dd401e836b07c6034c2b840eb840e333c4a540e79f023dbc0088ee107f218a432280d317060f8c7ba934b1ed60a2c59c40d38022096c770406180d6008c0088ee100e201847bd92971ef2039c7bb825b01a5039e0308f7b00d601c422880db005617dc05e40d39efe01847bd802300223b8406983e900f23df47c080e7034206ac7b481591ec9039e150836f0886023477780111dc2017c01b80712552214c95287af01ce20bc1e78f6523a60c4417e812281cf0a8477780111dc2017c32c87150bb6416c4b88f6a81a7110c04680611ef6008c77780111dc201e47c082a101a61c2c42085db0549034e0088ee1035a3dcc06980638e2a01ea030c023058a004477080611eee018c2ed85f11f02407c073825b00223b840928035007a00ec0cc8f7481cf1a3421e80111dc20f9c77787150e3e1eec3ec856880c701847bb8023058a0044770807120b63dac01d8257024a1c743c4921d00c608fc198893280c701847bb8023058a416c7b580111dc2095c01d81250e3a1e2490e8f811dde15e434580631ede039c23040638536018a073c06b00460b140088ee100e20cbc08591eb1ed101860118eef00223b8402f85f714663dac7bf803b04ae10fc0308f8103d60a84122827b0b323de4046928480c317dc03884590225008e0088ee11ee2008c0308f7b01d63db415885f701cd03ae0088ee104a601847bd8f71004601b40088ee100e203ac7b5814d1ede066c0778f79012a036c15a82b31f023dcc22087ee81df03ac7b5814d1ede3dc4078819b01de01847bd802300da0044770807107f210ec3f78f730566036c45885e90bde19147c086291165066e151808b00c23dec7b880111dc2017c21c87ef045e3dfa0a6c0ef00c23dec7b8802300da00447708071266a069483984550d163dd47bc803d07da11d2075c0611ef63dc4011806d01e20044770807101d503be0308f7b1ee2008c03680f100223b84038824704d609947b58f6d01d703ac38a927f28ca3eb47b78f8108b24cd2075c0111dc203ac98740619ee201c4011845101de01847b640ef84ca0ac42fb893280c31a74011845100f23e04038806d266a3dbc15380f101de018417340ef83ba00447708071048e09ac16c82251ed6207c93f803b01221c547b38ff10f0a0ff2011c0f100223b847bb80ef004601e434e8f81043a3db4155825f00c209d41738f6b048e00ec0ec819b044a053493f8f690e2a3fc2030c2af1ede0acc7b980111dc200dc038817f04a6018212fc36f06d641947bc421d804601e47c080ef002201c40358265056224cc4dd932f266a3e0c04880951ede3d9c7bc862912c60ccc7b9831106c60592103c4270915066e22592910aea07747b587d31edd05360088ee107d2123c2ca8f7c804703bc7bb80f100e23dec0118f79029a3dbc049932f1eda0044770931d0f861c7c1f380eb1ff5053613980231ef23ddc0088ee11ef60f9c077807103363db41328f93029a4cbc32289871f01066e07880111dc24c743e0926304a6260a011cf7b01de01c404a932f1eda3ddc078819b1f020ad406d80230afa10f40088ee107ce03ac151875c83674d0c9608996834b0abc173419b80223b84155825300223b840759080828300440d240ef81e23ddc07780d900223b840a082e704b2094c7b58f6d0422182483e414181e23ddc0088ee102823dec07583e70336115c7bc84dd2639066e21c8f7700223b8407881411ef603ac1f3870505f23e047ae8f6d1efe06cc7ee4199a69e3daa0a0c0f101de036498040ef80223b84123826b04ca3dac7b6803b01de3e047d6876d24fe1f0c38a8ff11ed204947bd844f1efe3de44179247209d04961f3913e81df0044770803b006e01c403c8f7b1efe03ac2b683e723a60bf407740f181e204947bb40f18bb603c47bd900523fa166421a40f180223b840a0826b1ed600ec12380f11eda176c07581990872115422c8f7f1ef23e0415581c51eea0dd41ec818b040e0fc47be84f303363d92103c08d01d60044770803700e221040d3c1a7019d071622d83ed083a11d41b6913f0c921c543d983fe83330044770814104d63dac01d80f11eda091c2ed807123f63dd41f6913f0e2a49fca2c8f730566044a092c0f11eda050416c81251ef60044770826b1ed600ec12383e7227e3dfc38a871b24fe1d64a2c8f3507f9051e314845b088e00f41f6841d06da0e6c3ea85c526dd05060788f6d0bb6050434586990d3a0b747c08f7b055617747bb80eb00e23d240088ee100be16647bc8f7f011a06647b986ef035a1cd43d8865d1f1e189ca148f6e828303c47b685db1f920b9c7c080d905660abc2ee8f6f1eee47ec7ba86230c3e0f5c2cc92330e4a0da47bc81411ef610d48024141888e004477080eb07da42843ea413b840e1d8438e411380da) (ReplayFast.packedGroup 6 0x37406280c1017e0044770803700e2053c98c80231eee01647b880611eda0c4418b830f1ee6018c7b581df1f7a3dd41e285db20b5018e008865f1dc1018602c8f7100463ddc01b8071029e002c06e80111dc2094403180bd1ef60f9c030406380b23dc414e80111dc209440118f77006e01c40a7931905fa002c06e83c51f8608a48008f7507ce49fc05980f50e2a4cfc7b4405980463ddc01b8071029e002c06e80111dc204147bd83e700b23dcc1888f6d04a6018603d81bb0e29016600581011ed204147bd80231eee00dc038814f26320bf406e80111dc2017c0cf80591eda0aa41dd8f6b00c2176c2ee8f810d3209ac0318f752452515c7bc92bd215a1b4a031c5d70c3d018600580dd00223b8415483bb1ed604047b4819f00be0f147ba907303663dba02cc00b02023da40cf80231eee004477081051ef60f9c01b8071029e4c6406e805f0806176c1e2806f1eea3de49c79011257a3e043e48832804700dc038814f2632002c06380111dc2008c0ac849700b2041c914931a80b300dc038814f0016037406380c100223b8408290e91ee21dbc5009337053e16ec36f80651ed9008e0058011004603d40b640238016004402c80231ee10166008845b00160b14021c1cf020d008e080816c80170044770802300c23ddc0318f7b0016010c22c8f7f1f0206840d58f691eca05647be83f10b120cd2021c0611eee004477080591eda002c0218f6503523dcc038806d1f963dbc03c871524fe0432021c04300c63dec0de80611eee01b401180591eda0a740088ee104a200dc038814f05fa01e438a927f2436088c1148f6f000a176c04988b50976036c7bc8f75057607147c040798086018c7bd80611eee0044770802300b23db412880791f39010e0318f7b00c23ddc03680111dc2008c02c8f6d04a23bbc03880431ee63f2c7b780ab0bb6260c93f8715017213cc9b48f7c8173039c00540ab8016039c0318f7b037a01847bb80591eda008c77780111dc213cc7be8f7f07e216242cc82d31ef21f5c2398263083d010e831800b80c63dec0de80611eee01b401180591eda0a740088ee104a23bbc03880431ede02ac7ba803d07da01e44208715011a002c93f8f79044611547e583011ee502ae0308f7706ea010c7b7809300c63dec0308f7700da008c03880ab07ae3f2c06d83d51ee60aec51640ab80223b8402f80231dde01647b6829d00c23ddc22a8f7904a23dfc819878300c63dec22c8a271f01010e0318f7b037a01847bb802300b23db414e80111dc20944777805f0116262495485db257a01e47ba83750766010a03cc03d07da44fa031c07900c23ddc0088ee1004601647b682511dde033c2ed91fd1eea00f403191210f99018e0308f7708a2033c2ed83d706d2018c7bc8f8100e201b405c80ab1f963dbc01b88450a6e069c7bf40cf80c63de47c080611eee1144038806d017202ac7e58f6f0c5201647b681dd037a008c14e80111dc2094401b89830eca1db495687cb0f620a0432d868b0916106c200853702ee033a05cc0631ef2023405c802300b23db414e8eef00c63de404680111dc2017c0de80611eee09442ed91fd1eea00f494240b9837a008c02c8f6d053a004477082511dde017c0bd925e8157418c7b9406380c23ddc2cc85db00b201c40308f7700da4a5c01182c51f02018c1618f7306fa025422881bd1eda0a7477780370e5648642698fd51eca13d48348701006600d40318f7300c23ddc39581bd00463bbc02c8f6d053a3dfc37781ad06fa11440088ee104a2017c9429455117a1f9c2f6406380c23ddc1be8451037a01b40088ee1004601647b682511dde01c47e58f6f0ede16642ed80eb13060e3c7ba927f007a1c540bc83ef1efa13cc0734061806e01c403080b900c602ac2699319029d018602c8f6d00c23dec05e80111dc2008c128829d01a63bbc7e183e91efa43047b4815901cf46ec7b240d380b23db40308f7b017a008c14e80111dc20944777803700e2018c05584d3029e0bf480040bd8bba01da055d08900c23dec01180591eda0a7477781c100ef01e47c04063804601647b6801104d101861db802300b23db414e80111dc2094477780712106047c1f3843d1f0201847b780930576036c0348f6500ee215c0314077835202f47b9406180b23db40088ee1004609448418f81076e047c0308f73058201dc05e8f65071a024405540bd858201c40d18f67012204b406d407780b23db4045843d00223b841f38023053a0944777806380be018a030c0591eda077403040638fee018a030c0111dc20f9c01180591eda0a741288eef00c2088c93f806280c301641808f6c80b3004477080231dde018414c82bf1f020adc7b780591ef6034c7bb83e700ee3dac162901f27223dd401e825b002202f477040d380b23dec03082b71ede0afc7c0829901b2008c77780111dc21e2c2fb8f750b3200f41f68f7901de051a05ec1250e3a1e2489940778076095c145897300ed016603082b71ede022c15e8f73057e3e0414c802300223b8402c8f770bee47c405e859907023de4223862901a6098488382fd27620c3c7b281a90e81034e7b78eef00223b847b5825720ad016603082b71ede022c15e8f73057e3e0414c80231dde0044770805f0896039c0698f7912960ddc213862700720ebc831805910a63dac97c827c81a7)) (q (ReplayFast.packedGroup 6 0x374970803d00763dd48398f6a800b0044770817d0002004477080051ee60a7c1568f7108ba3e02002c00101760044770800d000a4102001c0010176002c0088ee102023dc414e829f1eda3dcc001800d04ae00147b540038002002c0808f71053e3dcc14d8f6f05423e0414e8f6d016e001c7b280031eee002438a9321280d002600580f500223b840808f7100063ddc1f380dd00f5000e000829f1ee60a6c7b782a11f020a747b680b70016037406380bf00223b8401b86030ec60c2c18993bb09a64bfca0387148003002c00080090006517407a400980263dc40088ee104a200247b64003800200440208f791ed242247bb80071eca3b840118f6d00061c5439e927f0e56166426985db277e2072020c4451efd000e7b480231eda001c7b280111dc2004c00581071ee200048448f7701ba01cc02080031eea47f482185db09a626ac90a881c804700048448f77001603144c880111dc2004c7b8800b01ba14ea004c0131ee200040088ee100124082009c00128c6002a004c1df00160314123823f146617c409f8f76800b002c06281df048e08fc36f80c1017e0044770803706163ef412d8f7502123dc2000c00b018202fc0088ee1006e00240008f6d000a091c006830b0626096c12c8f711ed6077c007c01302123dd2006c247000e3d9400580dd018a0044770824324a23dac12b8f71020a04042fb8f7b1ed23ddc8a783b8800b00140038f6503463d9c00480371499001600480011eda00140038f65001603740088ee100be4a14001803b251a3dac17e8058800b00dc044811080030024000800f0e2900060a0800b01ba00447708073001a0004002400f8e7a001c7b2803726e60442006c00701cd00160068f710282001c7b2800b01ba031c0088ee100be1fdc954928513261c54960800509a601ec11283bd0bb6052a006c0071eca002c06e80111dc204047b4819d226900260038f650016037406380111dc2017c7b981a900463dc40828f7b00123db418483bb001a3daa004c0071eca0044770800b00463dc40808f69001e3dcc06e90df1ed600ec021884b00e60024102404380223b8486f8f6b0076002c20180071eca04147bd81a901ba017c12391ed11c207a47b785f526864af44e54023801e0044770802304ae09440218f6b03be3db2011c00b01ba004477080071eca3dcc0d4802311323db2011c00f00223b84011803b1ed601660ef800b018a0182011c0071eca3dcc0d480111dc2017c00580dd00464a12020c0111dc200f40204023801e3dcc0038f65011600040048f6f00463dac0f08043040a0102021c00b018a0044770824704a208f47b640418016037400880731dc1008e7b980111dc200240038f650352002c06e83030045003e0078f72804704e49348970801f003c0448f67006e01c40bf401383be3ef2007c00b01ba0044770805f000e3d940d492a925260bf401b807124224daa006c00d0fee4aa494687152582000c007945700ea08ac7ba83e70bb647ec7bb400d801604147bd80071eca03740088ee1011600247b7813920e648547ba871b28ad001e003800d1ed9001e0088ee10016001c0808f6900260c447b980af1ede100c11d94208027001c011800b00223b840068f6d08061b74020400d8016001c08080230022004c00687bb0016001c0808f69020a3dec01184d301ba004477083e7087a41240f783cd1f023de42ed8bed1ede0a8c8608118808300343dd800b000e04147bd802309a603140088ee10806437c2ed8f6b007601044ec84f51eee518c7ec40418016004477080070806176c0828f7b0202008c26982470ada004e0b684f31eed00360058007020a3dec01180dd00223b8438a800d1eda100c36e80131efa13cc2778f7724860f9c02091ed048e01ea020c00b000e04147bd81011ed23dfc2c6800d1eda1d4c06e83728027008c00580111dc2001c0068f6d08061b7438a81051ef6037406080bf006e0fc41b894571ed63dd486f81df061e3ef2006c71500223b84129800b000e04147bd802301ba004477093691efa13cc7bb83e700f5001e01180071eee13cc7be8f7100b23db414e80111dc2094400580dd00260fc47bd800d037e1d642ed94548027008c0038f771efe13cc7be80111dc23dc402c8f6d0016037416987570fae00347bd843f0b1211cc23b8263083e1a34423400d8046001c7bb8f7f09e63df47b8800b02063da40d0858b035d001e7b880591eda0a740088ee104a2008c26980070e2a1eec93f800d008202f411280130795010600880430015003600387151ee201647b6829d0046134c0088ee107ce3dec05e800c800f00447708f7100b23db4128802300160374003897100e601ec7b5803d07ce0fa47ba8f7b01ea3df41a785d70a4a3ff2003cf7100b23db401184d305fa3dfc14e80111dc20944005844900c606847b480f5224a049409e800700821db2031c00b01ba0044770805f023602f47bd83e726920004092400d801a3dfa02cc023001603140a480591eee13d427b92430bee091202cc02302923dc400580dd018a004477080590e2a25c47b581df00c3098411e4059804605247b884d31efe0164150829b1f024fe47b7405980223b847b8800b01ba031400685db20b611841ee8f6a801b11243dd800b01ba0044770805f079a0f3c1f3800d01ea108c3fb40238016) (q (ReplayFast.packedGroup 6 0x1a63738fe31291019e082932e80bb0f8c8a240258b56455a010c36b0731005e13a801703a601740368024802f01a40338021002e059450a81c7026909d603482a907de09d4012406d89be01b40348503094e21d20e3c0250a4a09d20e1c25904a643d2056c1c7015a070a1f7c06900ce074c0b543eb8ff2275a1eec12703350df61be9070879f16941de85c7134226da1e6c24f1e1d0f2e3ce86b11e0d0f261be906e878f0c9453943c58ff2200c3cf87810f2601021dfcd6d1c86157458043b994aa15645ee418d9862403a0c4c3b91dd1061e0c3818d031240620c3c001030e3ea21ddc32519ed0ee67738193030e3e2a19acca7066a32d21dbc78128590ebe76285151c910e6e2aa854d1c750e3e7ed91bd084246c21c1c329174d0e068ef84ce86fb0df427284d9233d0df68d084db23590dee0d284cc82271afc08943758d6e0dce25784ad00650dc62d982a70295040e37e859b0206165a1b7d09d1f9e17621b6c6d501bd0da62ab855f20050d3e242869e869b3ac474185671da50d2675e8ebe85231d0c10c831a81d30a4456885591c1d017e074805f0542112c9424345820a3f2219bccf11a520ef468a428da1f63ed41469102866b332c2b78ca886671ff475a43318aca158c6dc432fa63e2d540fd81fd17c90c5e2af855b15650c4e25384fc862349bc2ae855b15a50c3e207854686170414247417d833205f2184c4d709b241aa17cc4331f0e10ba174c69900710b8e2a78afc85af169446642d5881a10b2080c1010c0d0b4e78086b11e29067e1de86c90ff220043f887c7033e4a3c8ea42c385e64d4215ec6650df10ade2a98cba856b154c6dd42b3893e42cc2928207034a0dd426442b198ae154c53742af88a2165a156c55316950aae2a98a848553005c010806705d10a9e33a842c854b01c415e81be8547462c7e7429f8aa632fa11ec521047a3cba14dd37d19950a666bb855915590a462ab855f160d0a2696b8ae6850b1574963428194b648bc0bf427f84fe20da13dc27b034509fe3d0892884fb08740a0427b955604a46af4141894e05042a14277894e21fc36c895a84eb137c79c4141894e050443f426992ba150a131c1b714b5097e12b88d084bb21fc0ba859c84af0c8443f42518a0213f41be8455243108f68dc887e8473199496c423398b21464627411d823a4442117c55f15e508ae73a8eaa845311b42348e02834b04c409980328207040c0d2417b8d8605ea112c6c5262d0876204905e840f149427c42058dda3a2a0f3c6e503cd07be36c849c83d70bcca0140ed81da0d220f4c357276d079e35d8e8c83bb0bc42de41d99b56370c2b38dba838b07241b341c180a60ddc21583ae837f1ab4870406380c613b41f483e507c23d1a031c063037e0fbc1f58f4e837f46c41f88f4280c7018c8d941bd857a090a0ddd3cb23b506ce0b785488347068c66241af847607c20d5c52d099506464ac8191099506a643486e6834f16c478a41a3a16a14bc0d141a588a6001a09ec13d0991068e64f855d1501068602992f2833f16942ef406380c646fa0cec3b100a610ca0cdc5c90f2204e20ccc1991dae195476d41998c96193476a417d9db23b7c3248edc824304840ba417b8b5619542f0417982e2151a0bbc6710859058e08e82f4829b16948cc83f5136d052e321863d05761a1a030c64d00c1051e02b889c82830c8427d413f8c9e427209ec597231a166a022cee5008904e617682fa816b0c7418f82bd016904b615e8244824b156452f412385de20b208fc1ff0ff61e3435385c88237168c35090dd0c7d046601186b10f51044e28793d482234ad41a2872c821b128478340138b66008c0c2889103c20144009410ba88a0822084c5f10e0d041e36b867b0df103d636484e70bc503c607880f51721040602283d481eb41dc078839116fd03c684f907681df192c9e440eb889e104a073c279272903760b1831881a7073c92040cf84620d449fa40c18a220ef4981923c817b18bc8638336817739d476440b980620a0c14482bb1f4902de206827e81674f142e440af88d61a3a055c6650df5029633483be80f70e9426740798aba2ad2035c09500d60afc93c40778ac63a3a03ace710ace3a52039ce991ce63aa2038c6ad0d6a0c72037c3bd0bc901967af8f610dde3d02031c4ed07da3d42030c5a504ed0166784837b0c79010e25086bb0e6e133c282838920b9010617681ff1fea09e440a818d05f500f624f8f00806f1924347403584f238ba011c40d0c85004e05180c501f2488c1424011a0b21574977400fa26e4d02006c42f254210d2005c6b30d560c6a004c6490b561de2003c2c12045001621480a5003e48c2001c67f0d0e115c3214001800a0bf40048f6d000e3d94000800b0006437c7b591511ede0b7c47040038022000c000800d0015001600880030002002c002800d9ee2041c1508076800b00247b68001000e3d9400580c1017e00447708037080600347b980051ede45441538f6b1f02437c0ef825d0c020c2c0074005801a3dcc0048f6d000a001c7b280111dc2002c06e803703ce29347b392e1006a00ec7b5825d041d003600581051ef600247b68005000e3d940088ee1000202ec05b80dd055a250c7c080730e2a1e6c4354009800200dc1548f730222001c7b2830500020a8c7b7800b053a3dc400280111dc2) (ReplayFast.packedGroup 6 0x74c0b6475b960e154c74c47598ab21d5654e832515051d4e3a98ae30ab239223a9c5550aba2c1a3a8c6bf0d82345a3a7cdf30abe2b8a199ce6f06651d3636086bd1a651d2e4e98a2913b6424239ac7350e951ca635e872880eb01d42b291788e9737b456e4747932a2b7a3a2c32519a91c6638c870a8e5b2c742ae8e5e8e171cb42ac870a8e831d04573855b15a91d062ae855f1bed1a063408d090ab22a3a39ec5590aae290a39ac55d25311cc60e6859c8e5b2a342ab8a948c5718ac3968731064a29da398c55f064a321a396c55d0ab60c9453a462b8c5633f42af8a8e8c5715742ad8a8c8c5318ac2ae86288d4f1a9c6f78b9c8e531afc3608d188e4f371c2ab8d908e4b15442ab8e9484d31aac13447218ab22b02131c2630df91c7e647855f150500d60d18be118de00d466d471d84f202647e0471b94ea154453c4719864a4d5a38bc49f0a851c2e2af8cfe8e130c949b647058ab228f2380ca970ab2349a36ec32516b11b4e2ae855b15a11a9e2ae855514911a362ae855516151a062ae93148cfb144428b8e2c8cf7342c2ae8a968ccf0ca463e42698d6209a437c4285850a4b8c53b46618d6602d2255c4ab0bd5037606e81648cbf1294328463184f23fd44aa86308cbb28342a1465b8316489c96846599b8e15546d046538aaa396a328c20d041600ca322c4210c0118ee4a392868c730d4418c463588f21672315cb8b0abe2912314c55b1485181606a80c305cd180e5df855517410ebe28c83ae8c030694a2445fd839605922fdc48508fa0e322fac3190be7421c9fd863e8bdb199c4fa457b86a615ea2f5c6e1287117a62aa8b768b7b01340b445bb8b4210da01ec52500791686241847b01b50d6e36d835b0df916562ad8acc8b23156455d433386663a4a2c7ccc106522eea2c6c031050505ce0b986408093059c0b5804923ed162e0b28f9f099d16267c4892f20d9160625086b68aff15cc019457d884211522bdc14506310e961d284cb09920e740d243a5894610840d283a509a115e66d7850b1b3d15de2af855115b115d60e5816a8ae73b8c26542b98a2e0ae22b8c3f91dd514f6250853c8adb0b7c1b345698aba153c57a42f385e650da2a0c67d0cf6036a29ed353102514ee1a080bc8a43050c019451f83e6136e093813887ff0ffc26d8ab489a7140c55f84d328862afc2ae8da68a07140c19284e50a06510c1928c750aba29ca281c4cd1516510c281451b9516140e2ae8cec827b127c7978521027914060ec85650ade36b227ec3430f3e24a40b7906c81df09e407744fb8c964f8227cc55d151513de339867501b513d65be8559148113ce172923483670fe40d944f18ab22ae2277c49706cd13b62ac8abe89cf149413b44e594e6156463d433b86820cea1e3c279279101e603c84e1078d137e1398022878f137c1e384e50ab2372c1928c7a89cb510c03c43c7878e2afa26fc07911ae137a271c2df05b2036a26fd443099913763fc87f32791040e08186f889b7154455844d98ab23722269c5591b951336545855919e112ee13c8732895b01ec019449786aa0054224448d8d061bfa240cb4303fe2cb223bc43f063d11d66e3854d1b7911ce6e3850f1b61040635886b5020107be34d86fe821707bc0854465888e1bfa1c0c54d18f1005e00b838086eb005c1ba4373802e0dca081c01702050dee00b837a8567005c15941a5802e069216dc01705b5029600b80a48217005c085445d802e4a5a058c0170161001e00b800688b3005c2784455802e5022228c0171de9113600b87da8897005c4fd4449802e5112223c0170e95111600b8fcc8887005c48d4441802e120221fc01727f910e600b88c48857005c91640db802e036a019c0170065108600b91de883b203c40342b98a9e156c6c540b78a8a4fa42a3407980f20c5c05b8ab3083e15646ce40b780f20c5c20f84388157199420680b70f3a05cc35582b9015503de85b80f7014d09d636c825e80f301e413a841d087e1084215443f80f2107413a843908433e842104423897a047a20ed3791f3609d613a8079083a0c5c2118da7087e005c46b8cf905de263c4a981071bb651342d28479288a27ec37f86ad180e191c2a28f0702de43246f0443f8aaa372a211c4231b4a0c5c20e827500f210fc00b88d719ee0bbc4c58953020e3764a2685a508f227eca2286ad0dfe30142a28f070c8e05bc8648dde887f15546e44423884610f621c842a8877505463a44398aba155455b442da74231ea215cd9d0ab22aca214c5a30f3905de20681768847005c20e8079062e3e844a9944d08f2108c4fd94451046209435686b90db21bfc40788391e0e150c32386e707f24f846d14423802e254c22d84790d1e511487c431788460c5c6c344238aba156c558441d9b3e157455c4107802e1b5c08389fa84eb09d46a5895100f2156c6a4841d0843005c36788f712a60d644fd939702f1107e0e992b084eb354413a88d719b910762aa8d4e8837157455d440f868225ea201c5b9287d0ede1db90d080f301e46cd8553156501e62a78078876f0edc4014401805a4ef21ffc55f0aa6362a1fec3a912ea133a1f7c0a910ba01440c24399881a1d542a343979b4e0e5c6e9436b802e0dcc472803281c7005c07142a98ce224b213ac32518c9071e2068f070a8e12bc0bf419d833a488a036c39d0991)))) (q (q (ReplayFast.packedGroup 6 0x3b024e6c7630c921ed24e5c6c9134d1d6e3ad85590a9a2bea4dfc4a723b926ee59285591d8926c6535855918710b6e33290b90b420b6a4cbc9970bb126b658985591d651f6e23487da93572c6c2af8e1c90b3150c20a80d710b1269e1de8948872f38cc72e83bd1b4d0e461c883969237251c06c891a906708b411889468cf3190c31e86790eed00064f989dd00010916122812d106508668f782190df526660c081b70df9013e8e0804f2542028c21780c7236915de7d58576932f4b9c77f4995803226324c9c5591c552646052863e931f0c84836498d80560ec4a1e44f789ee18fa47ac8f5006d1a362d285e085131a3414449638b72411a435c86b0aba258a4c5ca590aba2fe24c3c9870aba154c60a49899dfa227a4c3ca5f0a9e29824c1c27302de04624bed3d3069d25e69ca8e6292e739742ae8b1a92e3191c1e549638a9e2bfa4aace010ab638ca28ec5990a3a18f2415c0d904890f5e2cc83d70062258a157c2af07b514b6296882a87c7435486c83e31e1512a62549324929316942ef89a10b911ece2df855506923af44a487b29133398c44c8d628b7f25548c88e5884570fd48a140b98b7e02e41154965818a031c34349638b7e252a031c26d00c5255673491631cc90396072805c872325541c88e5485c70b8c71f855315c92576294814092b710441b985428577190c15d863c87230e441ca8e1892ab0e4c1ca8df4920b475c482433386663a8c2a68eb492a346a47a083e7233d253e2ac8e0287af0f5c1d9859901b205ca4a5d3ff0c79016622293ff00b122264448e549293193475b4947850619022b1c7350da6165445387408457102c32140bb9cea02ec11585631d21250e3c180e926b6466c709459388da164a49dc393072a37aa49ac5d70c411d2e494830a84a724d412c825321e11ba637482530e9524d678b824b1e4d24be1f191169253036406382e6849b093437449219772154c52843fb87f62f3248ec59907663c2248dc9f5029524166f28d9508d6372a331c663080509360c4824d0e9523ce39590171e11233e4708109007103961828ef901ca288c77d48b3817e032c173489d80ba093c4598f331e6e0f7c7984515913a1452114c073045211b49e748cd84963caa320c0030c7d17be39585ef1e110aee15d828281c718fc320809501c5232e78c912307ce4462223c1d5088d23164628f2707ca3c8a462c3e907e2452a45ec8bd060a0c0483748bd93d644ea1c3cf29229a0f9c8ad4331a02e0e1a02ec05d06610d8e1b1876e916f2c842ae8e6284b7096c12c825321cd14067898f1707be3c42198c8b71e4d076628081d90662373245bcf2107be3c8a459c25300bb01741f683e72281017602e914a913b428444e40e587da0f8c83f4077820a0392039c07700e522ae80b92aa87f72e541fd8bb8913b465c6f3489984f23082171c55d05c522262ae8b128e23119c712456f8c921c42039ce7b1d8e15bc03940779ce601dc0394877872a125480445159bae378a1d7c515075d196e37085290627052418943af875e369215cc50b0a2e14142ad82b90cb63622228c451087e249a43acdf90aa62b1207cc0f9154d1c963928e050a9a382a117c5570aa208ba3b3c7e7004a37ea07cc3a322d2470402880a3018e03e420c92248aef15dc3b38ac290d72b9c2a98e408f9f297c2af8c0a8e371c6c2af87ce86b70d6c36d86f902f2115c20a80b7005f00bc0bf429f853e2a1a434c86914f2153c53b48698aba325a42fca870aba329242eca470a9e29122b4c5691c72154c56e4857a19621f42a989e690a7154c2a88ac890972e3c2af8a48908f2c0c2a98e94908b29242a98bb28fe71afc3f9484380f23212420c5a3234920ee0f982949073344c2ae8aa090670afc37d4831952a154c690482f93362a9c78a8131026611423dac7b50aaa157458248298686450a3fbc1270fed207e2d586551f452076865899890373a4c2a98b009033206428b85111929206663b850b18e9205e6a585111ab5204e28c85111cf11ff656b8adf077a2aca33ecbd90aaa2f722bcc67d0af10ade15b8a8285b70b6c34f47f787123e223f9c5ab01811fbe1a191488fdb2bac2a98e6c8fd70e7c8c746f18c961bc22e1c64b233645249c685c30d1d1f9e23680368fb711b470447d980f236a23a3c747158d040e36c810284c71abc13147d78db23f7a3eac0791ba90476186811c8fa7128c9ed47d1837250022d4c26520950096364802487170e2c2d485c68f9f154c64541018d5a04023e6c5170a2234123e4ceeb082a035c3e1c11520d91f06a1d89ac84c71ad41318544898b1adc97384c5289d1efe1ca83931aa90ebe37283ae8f7b11042ce47bb9ca6157458847b59c8e156457047b39d86155473247b19d3a15342a98b0a8f5f15342ac8af48f5b1eb42ae854f15251eb66838553151d1eae61a855914cd1de63bc8eae8f532a5c2a98d228f37295c2ac8bea8f2334ac2ac8a9a8f1739942ae8b228f0f2a6c2ae8d0c8f0b2fa42ae8a568f074e047064771864e1dc23bcc559161d1dd655485591ae11dc68e38c5e8edf42f40dc816a8edb073c0b24769864a1c2a3b3c5531bd11d8e3b185550aba2c0a3b1ce450ab22b7a3a3c54d159116563a389950b291d863b0929514ed1d862ae929e8e9f1d3c570855b159d1d3e2ae855f1be11b4e369874e8ebb) (ReplayFast.packedGroup 6 0x9e463544b985d60bb45ab44898ab229f222acee51351114610385f7247d0ffe40b850b27dd0e366ff8e271c42364c9788e1a86f706947c44379893e14941bd43779ace14646a6431f8b66190c2f68038862b16fc28b851485233bb44f18f12851f1ac43304237893e17ac1d483a108a1016602c805b051e0a442828a03226208dc775873711a60ddc3e4430d874213220e6c1cd11d508a6114850f0a3236e2114c2291b990a8e25089650b010a46939828f80b606be28290b482ab045c1b7405b80b6037646b8a0280b7037402d80590c120b1437289432886016406e860900b60b14074c74f0da6466c3a040dd80b6016450180e900b2016c06e9443058a1b944a1805b01ba510c17080b481bb016c06e8a0306be176443c800a81bb037493940e986aa1b6c88a86991411037606e836500b5037602d80e9114a0a8c501835f01ba0c8402d835f140603a445285770a8a099450640e980b61a742ce405b80b61824372860d115e016c0d7815507520e8450180590b621b7c47e881d087e1604148818101d20694019842126a106bea21815580b61834095c62906521d82074c2f1035d016e50188d700b204ac501805b288644c40f380b50dce091c41e8835100a1c4c8f180e90f06277c70983690c961d9c6fe82251c1504ae02d8617288602d69ab83290e79029626a827080b749cc2bb8a0300b6029402c85d90d661aac2da86b109722164190831f04ce04aa02dca03014a176435986ab0d6202d40a180a50bb21aac3588a030d6602d402c86e50c4616dc2da81d311b20d441aa80a712fa0a3c02d81550b350a3e041815b003217ec96e405b80b621b401940a58aee02941518a030dca188c147804d0257074c095428fa3164ea41d6844506f2150a095c27112460592052ca03014a0d5446c40a580b225f42bb86171f3e0a8c501918b03a623f41b3816502fe0d441868315025600641c691670a8d01de0e985290292059a02cc059140616cc052818507420ea4826843f00ee1414493828f013608dc0c1836528610a3e02c8a030b6602940c283a10752413421f80770a0a249c47e8183046f08bc1ff42298a2239fa0c1c4a110c901de1148a030dca0614052860d0c1216cc1d0904d075210fc49385ef0afa402c338864708aa130411d8077005a1b7c26283ef030628341a08361249a21bc5298329150d08a650188d7140616cc0528185074241341d4843f124e08dc30b805900ee384c11480e90c9a1c92114c1e70dce20f4389906100e607643478069045108de02c80770e360ca44ec4077940641340c285b3014a0ea41d0843f09423e9c03b86170b02128414782650af608da147c6db106623f411bc545064205fc18c802d06a208da03bc185014a0e848268a03075210fc2508fa70dca188c03b835f0d3216a414740778b661b940c280a50742413450183a9087e12847d3862302a6160436d86b9124e01641c488fd00ee15141b3816f09120d0434f8647249a1b9c41b883d0f421f142f8897b1ad6354c6c08d5923b635e22f8cc8519aa32cc64991db19950dd63a18a0c846f0dd436d8946839708dc32040a580b249ca03bd2bf039e029202cd443140601640c2860d0c2e16cc826891a80b31b94501807700b214140c2904d054619cc0e5804d0eb901dea218076880705fc836428f931e0c62094c69d13690296052869e80ef16cc0c2904d140601dc30b860d123501de50188d714061b9402c83ef030a413431382a30c464ea48c586730dbe072c4b3804d0bde100c32386750be20a0c0948077136904a646c834106c20d4c926817f12962cf41478a5316aa04a45d2494b86520934543405987de16cc0c2904d2826462c4a582e900b2459c02688d906a20d848c1835300724d8406d491b91ae4ea4419895b123519ce2d98623275227bc339867513ea0a0c32147b79afe35bc6ba8d850caa1eda143c1e9050d0cf6177833c94572d746294a158ab2330a3b8c771142928a680a91ff1699288e3328038846708cc1948325144508cea1583270465289e1938c5089134ee42d9818502a61cac34b848920da00e4062817f005a0a0a511cb630a322d62156c2ad1475134607e8f9f010614bc26841ef83de167250acb6b064a2d42268c13309a1111e0e684469407280c3154a0f9a5a146467b4a0b998e1464640487598fe146466143ff90ea14441ff4a03a8861c624fec5850d1d27ee9788b1e93e714bc469497786c21bfa4b3c87f04ba259c0bf496594b615124adc94703960b6402682708e8f41a44bb942106cd114e9ee8519273109be137808109dd07463a385510aae2bca0e5d3a912b60eb20d8c1cb03a202920a5c16d02d206c40a740f7881a1e740a5896508a60be202cd3a900b1029e05393d301ed1cae34b91f31e110ba6a1082e88cc71cac33149ef80723c2414180d913e922962ca8629114a1b4a0d4c6bf035127ae22986fe93cf29445ca80991675278e7768f2304923cca26ec4dd21a127861778fee93b327648c945238d96087c291911292830d5c4a047d78ee61b6425392d90dfa0b0434187d708ae3e322f7c5ef0c49277651c85591669212e5dd855914951cf639e884a81f33d6407c49db8a9a291a4ecc54d0aae2e3242ec85d0aa615745cd49d397821564528481b81aa0a0a3d7c7af1035123606a80d706b212324e7cb210ab2)) (q (ReplayFast.packedGroup 6 0xa400c821481a7034c27f83d301b50b46250821d03ba0694256429f873a3e94205833084ef1284a2341418fd220f438987bf0f3a0d0432385ad06cd048e30283668043008416887890f71044e1ac8357089211643558152820740fc91e40358246044c192803502060504a21850508a609dc9b641418782141403685030a2232cc0a0829e8207048c0898325006a1b9418b8513002a14140818818862f17dc652412382260c9436083c102460c5c3738837101e4db4250810d0346150c1fc87330e8615642854317a886048e0898325050a0c5c089832509ce068c27d83c1002a169c36086e720ba20dc077876b101e048c4a98107096a2f640738c9c89f7044c19283c1083e0a12273c3c1062e044c192874910d10c5e0898325006a217a089c3170ce20c5c27d870d0ece1f043c8879b0ee615640ff811309ce2a423e0c5c51a5631646718a951de618ac5f5477394de156462c4767821a0f02386c317006a34c42ac8aa089f71a0418bd4430f5a00d41e084fb062e111e29787cc862f00d427d870d088e0f0418b80e903a63e8485d850312a6041c3948910888f00d422345f194de1574629444789f60f040e980150be2111c2ce895308f2041c224848d05bf0b7c1b345f18be2318a27dc3c1081a1d246318eeb0be100d63b38325006a13ec9b6476789f600d433844fba88613ea334c869065221722fbc5170a0513ee01a84238f5a0c9443441c183460c940e0431794560c9480d41c196d2068a077ca830aba328201ac0ef064a0c9c0e080350ed228a2077c0ef038300d433483c103820c5c192821d0ee22d040d1895d288620643f7431783820f043f194430fed070601a83c1081a1dcc77581c1064a205a0e0c7c50fd220dc3c28423145500d633483c10b8a00d407783250bee068c18b84a10a860fe427d850511a647e450581c120a917de1e0840d0f810c5e192828481df19a418b868101de141477588d30a06283c1fc83890a32220c69540ef8cd21fa441b80ef0f350c5e3b383c0806b19a41e08317064a20c40d18035047a12842a183f909f6141465788d30712220a27dc7e9106e20d440784fb0bed00d601a850504fa206201ac1a30dda1fa441b876b0f421fbc01a4831862e0c941e0840d1dd6205e3b9876b068620643df476b94e215746334317848e19a41e0876b0fc61fa441b883d106a1c4c8f187f701de2fc45f988c31182170a077c80f0ff60c5c62f81a301de31323fbc7e9106e1aec3c3878527aa108c0ff8c528fc7141413e87c50f9b3bac8fc895e8ed70f042068eeb07821dcc3e2876b0f091f163e685028ed70f043f487bf106e0d043bd842318a62a3c0ff811f032e219c46c44238ff615745378423097d19a61e08669083e28a43e28a290ab2472453746698cd21f8c3fb832503460a14250854307f2184439cc7390a0a21d446983890ed51ce639c87ff942a29fa3fbc6690fc61e6c34084a10a860fe430883c1043a1fdc41b87e90a0a05048ec47f78ff6203c3fb81ff21a2275c69d47f798ba4a1c0d147e385c20f04376847f085618444be82f9080a1f3ea0888d88f8b0c9c19287698ab228ea334c3c10cd21714372840d14f61882334c3c10dda0b84334840d0ed21f061928eeb05091efe4b8924c8ed30f0437682e10cd21d9e2068eeb0d0119a600a847f08561cc40d886690fc51d762d292fa8a17142c5ee474394e209e452a444788fe111c215471ba56e1882386c93f1a89111e223859c8d6711fc0cec40d033910ae23f873121a613cc34f82f9080a10aa338c8310ab219c2358c8450ab2276a33ac6750a9a154c5314675985a15645304673986e156453446718a9a2a4a330c559153117de63784fd056d0f061e083250bee1c2a315c3c521a10f069ab862b18a21b0404f81f32886321c1e08c728c57157c3158661064a510c3854661864a156c547462b8c56510c9ab4643845a48fa315c55b14ed15b604080da896f12dc3864563991a0ca45c745618c560ca41928b5a89ef2d245ed9113195903a69eb832927d5027e074809f016907565de8329198503a6074809f03aa235c3b440e9813e01640748aca8957382c2ac8acc81d312ac0748519013e277a074c4f703aa12ac074809f064a363467f8511226237ea27bc09f048e0da2255c09f1c2607540748247013e1fa441b83690673128c3fd83390ab2074418b8a5c86731fec6068e03062f047c3fb84be83ab027c9ab40e9a4e6027e04f9443025501260e981490a52012496e409f8bee235c02c94430e6a510c3b0809f068206bc2fd8741062e07fc35d87e9078204bc41b83930f7e1e8408f8ac305da063c19c409f8bee027c11a857b0dbe12aca2181d311b20754506800b058a1d1c97587c109ee03a204fc0590956510c3b0809f068217ec0ff8562813f12aca21876111b20b142fd85950e821b4c0ff809e8957074c02c861128861d8439a85fb0b2a07fc4eb87ff107a4bac91e41d583aa15b203fc5a5270901de0e9852900ee1584255807f026918ae5138b448c530d0416288d88bf71f3c2ad855d14b90b7e16f82d9002a036a2fbd4430c5517c619288388a47169429145ef89422392251c54d10a501b6251806c8bdb0d548d7436b9f420daa1b8c0d906e1030635f80c08bd7479485945b7839e0d9a2c4d06d022a1622017c02f246115f693b86f88a17) (q (ReplayFast.packedGroup 6 0x8741e983d509c60ee446c8ff306a204641bc86852016449a1e9d24f0a8d0ee62bd84e311b209c41a8856c86ef08d42bd88d728b60c441bb82a78aba17145568a6b150a2ca41718aef05da07fc10e86c512fe0a9c45b43778b8a516c11a857b0622328c6108d6315ca0b8c10e83391cc60a9e0ce840d054e110219cc1ff0c550cc672e8ca318420cc4719432b8ab6255470e8c911aae125485385a505da4022187c041014a0c3c30d8010861f0c3c02080a521320042187c0a506560c3c123855d0aaa235c801433183fe272a187c8d7061e327464c8c751942325411883d2861f0c3c6ce8e491c8a305c7158e4d077a07fc364864d12910c3e2ac87630ea62b5c18781ff13ae1fe48f193af05110cae05280410c260042189cc0903fe321213dc27b0fcd0c3e5fe823118450b0e2b3814c857707cc1ee42a3a566227a13dd3ad004908c62368567169d08be885910f07ce1402052d4430149075e0a28574814b010405281d705c223f41b6811520da4dda113c46d084906062e2861c814b01042e2822703ae0aec035c2e111fa11341b6861100d6060403d83510462029203dc5a100f64f4c38d40a591fa28341b384cb039e0b0a03dc5a101b645b417c406b85c223f41b684a11f1241b4775807b02fe1014213802d0e36085c9e9941100d602920ebc04106da17140eb822f0c39075e46b804106da0c3c24385c50c3a1b7c11a81d705e615ec20142278082089c15d82e111fa071c13d422786da01042e2861d06da0a8c9bb41d7848e0bf4196879524fe176c11a913101764574512921b044e46ac8be81d723050a8e36f82350b7215ec151430f920a3b143888de485770db49ad427b86da4dda117c6df046a0bcc168861326ed084e70083bd1c39074611781d0832f155c60840418082006401486e50b8a065c109827b013e434c312427b832e0c5c0cb804121960ad20cbc1970082171400c8029042e027ca218994832f065c02085c5003200a410b8995013d065e02090cb2262065c13d844513a109ee28789e50aa621ea0cbd0cb11ae4db420787b0831f0d843de40438ed22d32020c0410b8a010c108809f0dca107c3124103821a111a059c21d0d65010e02081af0086010446b944302061fa441b883d130e21a43fd8713097e0e242bb841f12ae050416280b28283074c46c88fd025f0d443de40b38d2a454c059410380860104a21886a81a747a406940438082074c975804111ae14dc2e29443048e0bf402186bb0fd220dc41e880f0e26040c19587610f2e107c10e87cb01de047c0d186f120b9047e3f4883d0e261efc0ce834108b61a9446c41038fd220dc3d087fb03a61aec32d9443048e040c2fd898b083e447c510811f0aba0e544888a6914ce11cc2e3411f8fd220d48f1883d0e2620144648c13183e170c03f8c1d0282306a081c7e9106a478c41b87a10ff61aeca2181ff023e12fc9ea85c913ae0e2425e85a30206046c13d8ae1031e065c4bd86290165046e206922311220aec00e92a08207027c2ca874f0dbe08d42bd82f302fe0c3c27188d906823fcc08d40438082510c42f804314da1574611404383fe196c3a0812f0cb6010c081857b046a397a097c55d15e204bc56040439c6a1afc9ea81c71cc90106020831700820ad42e280410422027c0218505074a00b489888d30e6e0b442298389024e0cc4194889f10061e4c4ee81ff02720ddc2878b70812f0bc436d92430bd9010e02082b5012e1fa441b80410942010c194845113b9025e0208097056b1ac4194936c812f010404b89dd06520ee204bc4a12262235c04b429b8dca1892116ccc70ab22a0a04bc4e7106e114414d4041808208b499685050dca141c3708312808308b415a932d0fd220dc3fd86bb048e01041e88285067207fc09280970aba305a092c55502490ce693993d50b921ed42d1840d0575010612387e9106e1e843c6877b0ff60a149398aa30672025c2ae8c1703fe047c02085c9031e1ed42d184df0e7d0ce693987e9106a478c41b87fb0d7615542ac8ad714be08940ff864727aa172421487b4856b08b446b8288845b44c419c8459045a1bb412384450fda400c28882b4888b15642a6850f15d107460e884a3129d08b62828737026212842b988d303063bac2bd822d0889116689888d704510ce689884fb06724db4207c7e9106e1e843fd86ed048e19d455281ff08a2047c4eb84930d6a11648018847031e103c96a44598fd220d48f185590a9a2ba422c8af6867313ec19c8043a6ae04340d1804302623bac16883f90e710ce63f4883709421144376824706d20ce408684ff11fa151408a80430f5513fe3f4883d0e260b14170867323361a5461a846d180513ee27d88d70f610b0e0af81590fa60c640388231045a01ec161921301b513ee89888d7053613ec5368559187513ee2508451106e139e37386bf15e2156473f44b5820a036c23e82e6825f0e5409744ad87a60ca47e28bc2816707fc14b80b30efa1a8489c41418b720502239c5a30281116611a8136825f1afc09744518ff6047c9af84be87a7332c2aa8ca487a30bc432141a9881a197209bd2d30ace0d0409b81a8878315647cc439d8cc629ea1bcc44122e210da11dc6df087e0c6c18e823b0a410cc64098472840f052429282070c4211441e882f1087e0de40d285bc862f1a9c1948284842b) (ReplayFast.packedGroup 6 0x192c31841a9807e2b2c11a86df05e600fc16887ae81a700fc75a86bf0a221b9c41a87df23c620f438988050d163ab406983bd004a4fdc9c4864d068217947578e930fb6086c0d441a780e2000c01f8eb326ee4d6c0888010834b16cc1d1882f274608342108017053e069204bc6bf0d7a39e2038c071012e44c43534159a6a64e1a04bc03f000601c44e9855902b20ad418b873d043a025c5254159800601c44e985190aaa11b40d384ad17321fa42b3883d02b21c4c35241a7834e000c038855713a6146423686b10942070c02c8b9726a6083c9d381dd1725070e03880030d16274c35881a70ab20e8c457864f14a60b4403a41a7807e01c442541898fba147c0d3415b87464e8c417820d002e069400683f9081610243068af923962bda088c3a3274608741bd407191ae01c204bc4a10746025c1bd407180e2155c2aa860d0006044403a818902b6397c01e8e1e82b7146491e883d02b61c4c3f341898a32156423681e70dce20f4389868f0ade056e236883d0e261a3c32380750ab21ec470983cb164501d628c85570ab2153423687e9274e20f4389868f0d2a0a8432582c502b2159c377807511be0e6c01e872480eb146403a8dfd0f7e3a220acc5190fd220fc3fa884912da164a03ac6bb0a321fa441a91e30ad620fc3fa83b500ea30bc4f488490b260b3c4f641118ab22ca430681110dc2097c9ba41118ab211b4102811127162c6a088c56715dd043e3f4883d0e26469c326834127261a4a070c06d05a6197c780407191ae00fc03880a5a2620efa03dc03f162501c6001803f00e21b7c11a82f3077e08d42bd84030f5d01c623680711d023a1c7428519274d01c62ac846d214e2c542b384910c9a2c32025c5b30f3900260ef85f2800b12842d985810bde0ff421f4003800600fc305807a80070024001861b0c2a0842001c8d7001201c405282110bae174c92592370daa037c84c80e1104e0d443bb80030c82012c413924b013a193c0bf835f213a0014353404b8096056c23b400586820f640b28307096210f444e854707f20014374810f160a2c2c8158b02821f043c3b182890f6a161c99e410f8f660f8a070c071014a08442eb86d501be0382038d2370daa0294327817502b2037c1b08071047d03861b392df0e96043a069ceb51d62450c75640cf8656070c4664009807e002430a807b8daa01ea004c8d7014a033c36a80df00121a9c09282cd0ea500263a986a7050a2a8c09287630f6a07e400440cf8c3e1b5406f9099030a16cc0678351128e07ac17893a901ee265a067d2370c3e16cc36a80d302b2033c2fa40d38daa0d9c49492010b520be45068746814b1b5401f861900f7037c1df4041877e00fe070807b0082171401f80910032009c04788bb121208540fe80a503a622340c48135219642fa052c04101c2029401fc0d3007e038403d85c506aa074c46c81ef0c49034e02080e101a62a1401f94430aba328a069c03f01c201ec020829700924f942e294430c421b7c1ce88b705c60c44215847f0c8e1cc426e82a71131027630288fc807f0384020935d01c201ec020803f002230e45848d7706723b042a980d31d3500fe00888d70b8a081c01f8559165100fe9f2937726b626c44e985590532155c2508f0708a2222c4438aef139e21342d383b704f24f1c26e92d303360b1c165803f013a195c08842d785ae328a14bc0e100f6171431240e1a8b60382127c1fd03f62f5a113c555194104960928121982e1574531411b8ab2293a079c0f30bc5043e21b927281c3235c03d8121061e1b5406f90990236183c0708193021e0a220c9cab70aba3672087c10f072a173c3fc88030f261d8c55182850b4a1b0c17684b70271043e2e2821115b635747228b9d1c56326460b92610b4a1b0c1de83390ff2200c0cd8e470fe21e041eb85e3218a093c0c9829681c3183c91b807b0b8a084436a80df2132141435382890ec6155c5518285265a49cc2ac81250aaa16944eb86c305da08743fe8ad703364a2c3fc898507b2159c3be87df0fe2043c86280f501c2093c14b411b8b8a187c3538227154610f4142932d0ea649cc08d855d14c60b341db90970f6a191c16a411ba4e64cb45518adb182e0b3419c87b50b721e74872838915b636742a9893b023638da113c5c50c3e0a2421e932d0ea649cc2ac81250aaa089c2368ae1059a16e408d83891ded048691b81590daa037c1b0831d00e2048411fc545265907ae36a802d047e07aa195c1c31e35033e17880ce84ab095412dc25b079a3c3212ac2550496096478e430f8b8a0f040c642f986be18fc2d4800a845708ac0bd42d78aba2a120ddd26b13ad0606202817882e7031c203847905f1034e086935a819f056418e40b3872606ec16b407b80f602540478027003200a404880410b8a02cca2d81d3111a26f410b8189026a3bac85f40b380f6033405f8095011e00ac00c85c50166186c36a80df091e0ec42189272816701ec02080a5940e15344f890cb10e501ee187945b014a010446b80cf00ee060417088d911fa0d440b985c501a60b8c059807a82e70b846d38ca31842358c57283390662398c3238173256e0d3c22e41818082029418780cf28b60602069c5c507220caa067c377046a15ec36f81490a52033c069437983a6138c097c12f11b104660e982350af61b7c179817f11ae))))) (q (q (q (ReplayFast.packedGroup 6 0x8c00b80050006018c898819280c718346e38dc911ae373403185050a0e03844ef40638c9a41844ef843d02220762019c023000a00fc6e2402391ae00cc30b8023000a44c421e40238066005c002802280831b9c41e871311e9008e01182291bce15542ac8da90a9a155c0ad8d96804718342a685550aae01040118dab1b3204446c4402383ce143c2b386e720c220dc28a87a10c9a37040118d9280831c9c23a81111b4100ce002803f09e1005e00280031b96001400184ec801f22644bc400b906618e44a34005800a005c0059131062d002e002800b002e018c007803311ae0102031c5110706114a020c03f0b1e18240ea8317007e163c30480970dce20d43ef80410652332c65493f701ea32d2020c03f0b1e182404b86e7106a1f7c5d38bc327ee03d45d94033977e0ca46634017802e185c052800b007e005c1708005089a3ad43088e771d5a14443f488350fbe4fdc7498063077d005e0058005001e00fc75888d70c1a3ae461b8017226235d41d7923d106e203c0358ebf0692433a00bcec70c1a3ae435e8e7b0a2248f441b883d106a1e8440287df25e24fdc75f8e9900460164707820d0416156c0198e488017235c0028041002e002c0698317000a18240ac82b481a700fc8988555173e0ca464d406b87a205242d9894706e20a942cc8f4c802f005c30b8041801e002c8988752802f0104898800b800a005c18b800b00d6182400b800501a603d625080f500b2193c9a98145080503d62508f070359034e0028017056901ae0028017007e212c1948488802f002c30b80410016005c031c2e100c623f42c4406385c223f483681c7022a01aa00bc03f0f5d002e002800f0016005c2aa86030652328200bc03f001e00140058063002e146402d875a80c72f1c1948ccc802f002c001862280170014007800b0c1a08d436f851927ce1b9c41a91e3007e3b4c74192d30aaa04dc2ab83411ca6126470b93ed05a23a82005c00f000a002c28c93e70dce20dc3d08003002e03d429a80d311e6008c02c84870bae018a069c6530aaa1ecc71887f31cc1008e2d98023081a3c1c13985470d5a1ad40b7883301a60c6c19d8d8481eb4f9c373883d100a044402c820d041600cc2ab838c806716cc7758411006620cc4a381430c71005e0078005001614649f386e7106a1f7c8f188370f1a155c07a80171c7901ce9f1842e802f01cc0d280170346336c2758cd281eb03d470d4017874620bc0d293a303e6083400b812702721edc6c140f59bfe389c9fb8e06801714649f386e7106a1f7c8f1883d100a00fc7698ecd1d060d34978923b27ee0ef42ab80f51da20d047508e170436002c069400591ae000c01f80051d66003c76281c303ba065c0d4815900210776001803f0c123aca0e1c0050006003c762803f1d662c240cb81a90386157472541c38c123aec73e83bd1d921b1461c8d7703863b0432a82790b564bc420e862e838712846648c39178207e43048b090b6623cc78383ef07fa38440a280990a8a3ec4327817e8353000c01f86171d65065e0019376800b235c001800526b9056625386e10e2e095c1c2828f07fa110a05ac6c5032d0016001800522620042002c003000a004203dc5a1086500160d4800300f602d40ac8247000a18249ad81ad894220bc07c9353028a1f0a0cbd32b07ea4bc2002c003016a01ec0d481590942091c2d980050bde3c1c1fe86df21460fbc0cb81f9028a41b40bf8321022a00b43278f890be60c64174918304b6492414684671c02084c714856703590516061814506a607240e2857b0106162c4ce8878835b41b40bf864f223506a600780031375069e3bb8990816b000c4e98003001e15644dd8003007e185c589407b8ab2000c03d4075a3de18dc1a5940480df183401e81a4801f000c01f806f048e003c194807519822f7415a81a9035a332c36d8317034e02d20d6c2cd0652091c3f4919b107a068c3898695276611a4323804b0ac506a628284530a2608dc469407580de003c1948247007e156415a80750db60c5c05a8a7d034f030441740758a3211b41948247007e069c03a8329048e19f49da84ac80eb14642ac805b00ea2a1a0d3ccd1276a2f7a038c82f00b1003e0378003007e003c75980110d16000c9bb935b048e20bc03886df0181003e037800308da15540d381a921fa003c6108ca3059a07e434a88230ef64e7413988990b66008a0d4c00300de11b40ac84a1034e26c4166869510461e349ae81f926b60a641d184db099d069e123868b0c4905660019374818312840ac4071848e188a037c003007e01c40378bbb01821a9a090c7e9106e203c3d081c281a71efc783802306820dd2060c6b1018244c45d340c18d162f04288862300b7128436f85b102b23c5402d406f80de029430680c111be4cb2060d13100dd029601f80a480df235c03881a701a6183400182fd0352141c04b86e7106a478c41e8713100a04841448763200619349d391a723321574348846f08c606b44d989af1c560b2495480c100de4b042d782228353034c30681a700e206a40888059041a082c3458e1306d212ac6fd864d0a22493406087f30682168c3c1836b028620cc18c41d18bae01620d4c0d30c1a069c03881d1012e03840d285050dce20f440287ed108e009474b40d391ae069c038803f1cee034c0d483be8387) (ReplayFast.packedGroup 6 0x47cc2cc812b098a131c37185eb0b3a047c08c855f02222a12095c9f501ae04ac260849f12b205a2095c6b721661b8a08fcbc113ce502c5e88bb90aca3f9208ccc910646340a088c323153d04060f1816281c74bb407140f58c2e03d42ec924901361a7a07ac723240e1a7a071d42508ae1bfa069c29d04922702067c24f090101d603a89ee819b000c01a40c981922a7a065c2a3233103262ae80bb1a22043469240c58a0a067a05fc55d153d02ee2a98a9e814b0c8c6974093a10e072c2f9409188020792047c30906f9020e79d83e51e7d012634d92aa807f4434084869e805703143af4029837a1c1c9194023805a006c10b400381c600a43058003014a012489880228007000c05280e30052182401f802b06aa22cc46c402b8006009c00c80a501c600a4304803f011e04d482680cd01961a140e985b10dbe000c06680cb017e00ac00c808307aa059430382e71245023e30480cd017e266c245895e807f038c014860b007e0294011403f8006034c0714029814a000c06680cb019202fc4998029029206fc08040298006038c82680a5011e00640498029007e1854107809121a601644d2896b121228c445d888d11ba026413c81f91f5d024605280e30006033406480bf019624cc00c8029041e024430a80228123185400180bf0032266c865805911ae020c45d80bb019d00fe00180e3209a029406680cb0d06445401f945b03a6510c04880c9012a05e4334403f8006038c82680cb019a1a0c88a80a5017e006401f808301e90296052860d01c7000c01f80e2821f1afc8fa40e390fa157442b89b8814b000c05280e3209a043c06680cb222a0d5434182e111b1043e00180e3209a02940e9810f004e0064a218617026a22140488fa1022222044b04111a5d615dc855886b08b64e9a048c027003204d406680cb0d12023c0488909146e271c0cc88d51119038e0528003021e0064014803f1436085c04f90d30c39029600180a50c2e034c7d090b1264d02960878003007e284450d80a5000600fc4fc89d50a1e48f441a91e301c6235c50e40e3804e006404982250caa191c0718a12821f000c06680bf012a023c0158027003200a401f86d523c2186484c836d0c3627e450889811f0a27541d88a17091e11b41de8431071e267a080c02b004e00640148f851e9903d605f80cd091e032c34180c912660064049802901ea22b445888b9117e22a445088930caa11b48bf40f585ce083c12a40d39336207205ac2c1007101de02891c08003000444a83df030e01dc84d409d8aba2dda03bc1871f2e401a033c54f16f5008e18b8010802f159c05a400f8a5e1914210830c801714bc07040038006002c02480170046002c00780030256257c24280f505ba0512011c003083e005e001800b001e510c09580230006510c00b80030016027400786e5028224a40978669115e004c10e864f25be05fc21b84350162019c080870e8047003c372800b0c45005e0058003001e005c108841f013d005e005829b001d002e001800b07a20acc03b400b802e185c00188d7001e005c306944303a6008c02c928901a614146d983ff001619fca0e83151b4609e41578fc722ea43340ca82b90ff9002e10585b30016251c419814306a20b6426a909d02d9034e0e988d70c1a510c3a08595021e1b4a011c00303a64bac00180170c1a008c46b800f2886034a087d42f021d034e0f386e7106e203c069878b0e5a04442ae8aaf164e039c5364111984635940738e6881a7079c373883d0e26201441b880f0f42050416280d30aba044455e8b1913f62bb2088c6912336193458b40d38b7e1a444ab80ef1ac239843188c1e802f000c46b800f007e510c2bc801705c223641a080f5069e191c9268e570aba2c5200bc03f0006510c39a803f0006510c00b81190ad1005e007803f0006510c3dd803f2886235c2bc81e70dce20f44028837101e15a410e80d3002e15745548b15161a039c08f8b0e802f15e472b811f002d034e60c855d14c9016e53e8553196d003e001800f0092016a056c0fd1f3d016e056805b0006510c188405b8006003c02d80d30c1202742d886df015a0444494812f115e492c96f83d5086e02c40338606825f0e7c1d3835f0475044604e81d3025d034e0698003026e03d4007811105ba05140568310828b257c29784d103ae12d207ac1d3039a23641a880f4826f034c00181d312790446069841f000503d606d847d0b39034e056800f0c4502b6a2d8002812f22d41ec837f0a8501ce45a8a0100e501ae2af8e18801f000c007806b0c1a44c429388df05c501ae001800f0a4e00fc58991310065003e0078617001e186c01f8b130066510c001400f80b618340018619048e160c17e944306220b8c46b821d07b2018c45b817d0cfe074c19687990eae003c2ae8abf16362bbc05683bd21b1003e6d38e671c663974007841d0049018e2d980f680b7000c01f945b28862222019c55d1ca9003e0078e5c8047235c2d98173106615ec1bc40179b3e38b472780251ca100169c485852331000e01180050006005c2168555226210ea001c03f000a008c00b8033085a000c30482b501ea0c5a001c017000a008c031850f0aaa000c21d803f000a008c019805b0569000e00180230c45018e5bc832918ed00ce3338b7e804700cc0118005007e185c6e240338066)) (q (ReplayFast.packedGroup 6 0xc6a14007a09a001c23f804d00360d94026d2b1000f074c2ce81d30252001c34b80391fe60d9a00dc1b10d3d001e094904d000e1a7c0d8859d000f001c2d985d900a6015c02686150252182402c8103003a185c2f9801b00ea054c1ed86970072074c088812f103605fa097c24d03ae2252088ca5103520a42003d04d000e1a5c0d8859c800f185c09485b302a63c2434f80070e56104c92585d8800f00e430b92f7000e16cc8c4852f24e9001e2d9812902a641342cd811113ee10e400380388223185c2cb86971e12166c09780392312231c1d685b325ee176203ac0030b6601d42ec8617027a1a5c01c8f0902ea3fcc088417590fe1ddc327913c827b16cc03a86170bb204f4327825c827b16cca1180750c2e176409e80d7281a492c209413d8b6601d42ec823906ba0444a064075827a05d418f85d7282601d20bac5d7047a21fca09918b02ea05fc17481b706cd075e0818baf077a2e1a0ead32b07ea05ea01fc60f007d07364e18b3f165607fc5b241cb865e2f2c62081f919a1006600c90cb1319070e036857e837f09e417786cb0b5619240739359017903be2ae8a7e8147028c07741ad80061dc2051c71f0146033466640a38746028c00982b68147028c11683a313e5028e11680f9074614bc099806d001b470405191d10019065613c819483571a7c91984f308f611220d4caef077a2afa0d3cb4903f62f6a052ccc9014a2f020b4c6bd02d106964ac86b6824b25c40924197832e34a20ccc2cd03f60eda0cbc64b13fa4e320cac5a7228e1a8c05e41258d8e0d0c379884d0f4238bc4c192ce80230a14008800306461a02008c6a70332000c1df803500220a14309812521320652092c76300061a04365843d032e1d4c939932d024a07fc4d38647079627320ccc6a7050a000c3408619064a00420cbc197077e066430b86a68333000c34083230509065e1428003006a004400186810646186c3534195832a15542ae8aea832b264c56b41879f7e0dca0b9c36f02c9040e58d81030ab23aea081c1031d4a154c58d41039356040c4b9416d8cfe0afc230864082d31b2c3618d46828b2544041c1450105023e04783c882c70ca462a415b86460c9c6584159975e0c945a4414587e20fa48ce40d3918a0e1a057d3e51792272461f40218042019e00184d28043000c0a18021189e019c36886132412182c28288430d8e426406f91e1028231d463d84950ace034c057882510421f848f184e906064b4a069c61316860b345eb40af8d22191c32581450345019e0018021189e050c63f80671686187c84c8141015e31ec7cd81d30a66321432680d327662f5a069c64d043e1b2c41288211012478c9e085e5228646640d184d70682233c1b3859f068a4582057c0210006050c0338b432132050462780af09c2056a057c14318fe321432693af109e214440487131f464f0405785a3034631cc07b838080cf186463e815918fe000c62781630ff2227c1c4806718f629cc2ae852d18e9019e2ac8a728043008484c81408043000c0108613241214c40c38197064613e2010c14301a60bac1918067004205a436681430a6614c45be8d9d0c32125403c8dc502da06520b4c5331b8d00860698583004214c432c4021864600840b9861902d2065e2ae8a4082e714c42aa87d880430c8c010855502d218642988d9e82d314c45bb40678286034c191920f0dd61ab403381690c322e245c093af0c9a214438980af16ea3c042f4416980ce1644033814301a613c4907872100431694366832305d6159c9d7864d02c60b0c0b48b4f109e1fe4410849508d611c4404889f13ae1a4434681ff0406088401040678286034c033832302e61864a218b7c82e71bac356920f0286510c6e68dc71b8a058c3fc898880cf050c069832300ce2ddc30c817280cf106c0a180d305d60c8c366920f092a06542ad86eb0d5a05a42d285ab032e18645ba8b831e0e019a0cbc6eb0d5a363c6e78f070ad106566ee8b890c321f54189898481a7000c489891719ea065c67d864d032a2144069871319e618645ac93b317cd065e270851a832b4ebc678819383a623fa069c64d0b4a1b24426884f10a21fec404871313ae26dc2f0869105ee07dc10183c301a620b429c8764830f000c676832316ed05ce00187d91b3e36846768bfd02c607fc1f5416d8b4a05a20b1c64d0d8e478c3f88163228505a632686c7101a17fc42783012285058e180868c82b7155463a41598c32210a0a1cc810286379400183ba82872af426c81491ba2050c6f38003190233dc17586c70a6642648f0920902821ab46ec8c0503fe26144eb8495100636943c99331035505260018cf719020c8c30c8b848287050c0018cf68287050c5c283231901050e30c8078828331dc0a18daf000605046778b79064a18646db41439a9a171403c8db9028636c4001814119de134c5bc834317fe07fc453861b1b6905167eb88e112c5050e63b814316f2000c67783250c2636da0a1cc770283000c1918cee826f232c7a283f107ca3c4a04ac09508220dea07dc0fb1f3d04d609a811f8006047a09ac32900061b72097c0030223044406383850825044608885d30c2e0254925841708260364095c0d7034d047e67c8b870646320a088d417030a038c30a89f5018e185c7cf831f0b660164304807503da504c4fa80c70bf2) (q (ReplayFast.packedGroup 6 0x17e37586ad0326047c0779209246e017c30d815300be185430d838901de01b4904923701da03bc02f8615246e48240368193071205c4191866082a72fbc1918b3681db2d9c0b18bc480bf064c0779209246e017c0768d2906462ef2076d20900be187c0c986eb0d5a48242ab80110ab23c04566405f8712064c077806d0dd61ae43569209241e216c91b82470c3205c402f8e811d9a3b3c02e856708da155c83c854d1c2a3b2c7838e9e80bf017c25f88e91886155c2a68c0f1e0e30ba02fc3b50ff220043fd91e30f8e208c07681ff040631146128bef188e300428692d3044a11b41fb83470d2a017c1f940ed90061e4c40087f50ff2478c1da82fb02720bac01089391a3234fc69e846d25a6159c2b58ef701da054a0b8cd291d5a30cc0b1c2eb03fe23ba0a9c50d0b2504fe20a854281df04fc07792092886327209fc0092412156453f40efa41203ba036c06d027d05362658010827f064c00841338646033a036c6eb0d5a4f7a006c06d01f20e8c09988d3001902b60d780ad00120c9400191d8815b1464056413d9a7a0ef468d41359486119c52440df81be1ab4780870a804f00b401383a526a904be00181631a39046e9cb8414804b00948a141078c360082074c5b311e612a448e40e781ce290c2a88a4681cf154c2af8b8c819f033c08d8bbe8017266c00540e1800603a2029c6bd00a503664cd80e08147028c66c40cf83a623fc0d68bce819b000c96d409d8d16008203cca41013a01e429880cc80f32d0c03c8b89019a48dc5ac82eb0d8e426490481411702008430a805d09ea033c4c2849528862dda03cc0cd0042185403c40cd826a2d0a056c50f0281013602e804d0006008400384cc809b0084192804c812712cc008405d8042000c6798c7d064a0c8c6e9861b16fd00962d2864d109a213c42887fb10121c4c44f89b707be1a3a004c05d025e039c01280090b66187a004c009169a01760668cc90c3231ec660812f198e039c66180cd1992426465483bd002213842988ccb079e05341c488d30669002663d80250012091c083818d025e039c02e88cf11ae024a02ec025048e0024083818d01ce061428e8bdd025e331c1668cc3019a332402e8259213232a41de912f015a3c8a02ec0090496041a004c12f01ce330c12380250422492c48e8009027a1d2c90380d90bae017209ec0e7004a091c108924b123a2f740978cc7059a330c0668cc90006316410f912f077a42646544107825e039c1238025027a041c30f8003119d04f60018247025e1d2c0738025221a04f405681850c3d04f6123812f01ce330c012861f0bb21474001825318b2087c87683e71e19041e5ee812f198e0b340738cc321ce036610f80d881cf033466486d1020d009601280cd19922f740978cc701ce2d340d180b70332182c66040e7819a3324309802599860334664812f198e068c5ee8c7b016e039c4088809002200948f38ca8825f0334664861b000631640668cc917ba2d343078cc3213232a463d83bd0a461854660412ba226268440f40cd825e2f7409581a3000631640668cc11452330c09e8617198d04f60df80b682574d5c0668cc126da04ac009412f825e000c3068a28825f0334660412b8746004208ec003145103660018c58818f16cca06838508260364063812a81ff0f1c86d941e816f047405b861901fd02de5b88c6b020a48dc05b40ff81fe047608e8d7681ff03fc08381050da204bc90640ff800603fa08ec003023904be6b986190c3635c46ba8d4f020e041484c86ad0d9e359c6bc83cf0712047e2648010823b31ac1928ce281ff31ac67180ff19c631ac30d83251aed041e37581058a62004207fc32316e102de1918ce281631944311401b83a604742cd859d016224b42be86ff06b2125c0bf8953090a00b400d91830072041a058c59d023a0414061895301620aa400d80b681631674082895304d2030c07f80b104c6166c46b8275023e14bc46c86f70d6e12bc4ac8172823f04142ce84850b36041e299861c820b02c408e84ee8163167408e8fa10d3604140588107091a1d24245411d81ae04742ce844f02f1047606b817908ae25da07ac8d70029029e78a805880ff193403f93ad0d1d026603683d9238500be336844a803700bc0b84007800e074c20f812f00361674134835b04c611f434b80f5137e02dc37f8a1f036e04540b2401b8c12185c00d8615027e0474097841f03a6001c04c401b825e107c0e98007003602662ce818b08fa509202bc003179a015c0d1401b803604f4026c6150c2e047a00dc13d0c2a1824081861700360ef40eb8cb10646000c68e401b800e04f430a801b083e38a430b8bd1025e18240818153012e029c62580991f76087c026401b800e107c097813d0c2a18240818153012e185c0ba8e23179a029c62480991f76087c00d41758c1204f430a810300a616ac32a85df100e203c097813f0c75054e0298ad316422afc5948aef25e2201c407855b250e15c4572413f825e128409e8615083e0c4209ec12f083e016430b924b02a604f409f81d30b3a05e42a38723036a17f20a9c41f03a6001c918859c827b04bc250813d0a5e132209ec41f03a104be20f94430aed04a61918cbc823b000c37187e482331bf408e86b682231574689407582322e5202bc3231a85014e36186c91d2101360018d468037) (ReplayFast.packedGroup 6 0x10c032c32511f501863d0911f00860c944874027804e002202ec4a10021010e02e81931116010c2ae89c48087222c46d8065145e018450c8089011a021c045890712d23fd43d2877f1016010c14a88410c6501860328a2f11b601844834065920e222c46d8087011625a488f87a50efe20542ae8a19138a010c41d818480c3021c045873a80bb017402fc105002d017644585591409010e043808b102a28642af83a31345009e2ac8860804b08bc28083ed125d005e02f8025002e185442d80271956169430d8b49246e315410f8141241e32cc37586ab241208445ed81a709ee04ac29187f91006068c3f887811f46191c31f827308c20a4c87982c507c2095407d90ea804f009430d8017004e064c0214027804e009430d801700be1bac35586ad2412483c42d9237032600242b3805d09ca14348af821f007f15645374027804a185400b805f241e48dc6428c6319a20ef42918be4804b00fc00b805f241e48dc0128c630c9a018462d8619167e009c8cc88510e264ecc5e94027802e216c91b8c55241e009c6314061807e005c9079237004a318c02f885b18aa01840048c4f248a01fa030c017241e48dc631805f10b631541188c4e804f005c2b3802680bb086c0848461048206f4121910d0c7e00b406a8367034605fc0e981d50a8a0cd2012c01710b60184634885b00c2050402e8017007e017c37586ad068620a4012885119561c4c47c8c891e02325485a809280c30174010803f00be005c118802680bb005c01f805f0dd61abc904920f10b648dc6598c8500c218645aa821f00ba0ef4286827b034603a4467914c80c3017c00b920f10b632cc64283bd007e1bac356920919a20184004846d0a1a02cc13d8c9303463c1c19a91c314024732030c017241e510c42f405d8326002201fc017007e510c116403f802e089c00b8027a16a002200bc6eb0d5a005c0c9811e802f1bac030885b246e483c30d80fb0c2a009c0a58fcf0326019402e920927c6017c355814f007e1a7434b8367038a05440c1833323e618f400b806d011e0c8c5d440179a2e34e469380171a6901b610886f5043601b4181905280db072c0ea83431af500fe30a861b042200fc09b80d3028a0c040e6406181060194030805f00da4824907885b013218649f1805d1d060ef4013809b207202741a691c2813b510c7e7409b90b63a0c28685091d62510c729409980c204ca041c06500c2482442d92371a6e346c5f986190bae05249f180cf027a07e488c850d032634b2032c06100be01b491b85a500ca020c5f981ff0336339a041c85b24124f8c91b920f0c3603ec032805f0b4a17141c4806d0dd61ae410881cd0b961fe440187f10f2604e466e8b5719c20ef4079406580be16942e2838900da4824907885b246e0bac19180650c3603ec0c9802702963f3c04180790b8a07fc9bd81cb166602cc28683bd0ace0264597406585d6017c2d2838900da0194041d26b0b950196030814305d6017c2d286eb0d72216c0ff8c2710ee307ca21867280c348dc032819300c2037c008406181da019404e80ef0712017c904885b246e186485a80830b4a227c06580610ff21fc44db8585066d020e0268d170462349a032c05f013a193437586b910b61ab40778389016e186401380650136099c04183410de621343fd889f0f4248dc888826d0d561abc00a836102ce3f3ca218acb038607c41398a4d1c5e1514552408391b20d9c0ae814c80cb02dc30c8247013a03bc09182d9246e216c1b18027029642d4904805f0c9a1a2c907845f06ca42f40b5808301ae287c34390e300ca430c17f8fe68247216c91b8123029f0d843b7412390b648dc07780b70c32009c0a58fcf216a0bac04e805f00da1bac3559209241e0d9c0e281a102a2060c09181f304c206ec19986f48247091c326868b04e2086c230816d154a0d0c8848fd122de46141159308816f03bc907923701f60c8c05b40fb813603ec7cf925306cd02de07681930d16048c42d920901de4f8c02f809d0dd61ab41b08079029e05141a180b704622dba0a7c68b090e3c04008412390b648dc3b78123217903b6345920a813b03b40a982eb00be01b4907885b013a0c8c0a7850d1762186474381bb03fe30aa0a7c153216a483c036805f05d60c8c5e1861902e1020e42d920927c648dc3b790bd06ce4214302826502c60084180808281db42d442d920901de4f8c0a9868b246e03b40a7876f217a0d9c842860504ca058c01083010289053e07690b502a603bc907814f06462f0c2ac8a52829f0724904885b246e1864013814b029e3f3c0b9846104c2099496681831f6e19d20b9c3611179058e0698020804f009c48a40ed82a603bc03680ed01f605740ab826720520c147fc40ed81de026c85a885b24124f8c0a982eb0d16017c036920f246e03b41b392b924a6123c7cf861904ce00840b1846d02e330ec75a81ff0375058e8df91cf0bba456a0a9c0ef2412483c42d92371a3e054c2e285d7009a4f8c0b881630a12510c689416380be216c90792371a3e171402683bd0c32058c5b6417180be216c90792371a3e054c2e2804d077a18645b6920901de4f8c2eb8d310a1a058e88c81f917ed054e02f920f246e34e42d2806d02a6066c675415383fe2fda077c6eb0d5a132485a801080630f641ed8031105503b61b392b925e9)))) (q (q (ReplayFast.packedGroup 6 0x7c0078051002205540e9860d04da12340b281010349014605380f901b2082c08b84c30e5d007e02d8007005a0042006c00300b6008c06e800d105e108a006c01d00b60374007801f01f20144261800c803f492c00e805b01ba003c0118091041e0e9c03b401d8006016c00e85b3014e008c211401d80b60074154802b0416228a00ec0dd0172016c01582a9209a1b9400f801d094a02c200ec0dd00b616cc33c8407209a003c00e401f801e016c06e85b30d6e0bd408b8f570cf2101c826801d8896254c008400f80be021c36d86ad00460054007801d003e18042bb400f801e021c02f805b00b2022400386d70dca188c032820b0dee460c01c400f8db60054044805b00be016404380070dae1b643568023091a15dc4af852f001e13240c8820b249205aa044c1d3010d017e04381d30db6021c02d8015000e1b5c35586e50112017c2ec80650c45017e02d83a3010e1b6c00a8089000e1ae4011805f0b3a166c37f845b0a0a191c0e282c513fe255a02fc0870dca1b5c02f86db002a02242ce89eb05bd02261ab83590f79021e36d8023010b1c24338405b800600d401187a9064a016a030c4550831017637d805789e61122011c8d700ae017403086fd0cee0d640e3809f0422008c29e8497213a05fc04081cf0a8a21fc4ac816480c3017437280570d561ab4783809f00c20aa430e406584d60d9a030d2ed1fe6034202ec8d7006a015c00d8acb00c2017403286470dfe1be427986ad288e125a02ec01b00ba1512032c0610cd6235c01a8057003605bc19080650db22342032c0ad0e9a1b9c41b880f0f4201742a187010ef21dd41fc808480c3235c01a8057003601742a2816f0a860fe4032864700c225043eb8729015a1b9c41b87010ef21dd43d0880f010b278461e862c80cb235c01a805700364b6437f8751015a0d04373870104fe1dd2030c01b00ba01841ac8179080a1a0c1ac854514b6179a030d4530dfa1a0c356808480af006c00886e500e2175c7c488d302be015c1ac87c280af175c7c4802d0942006c04283670616117c1358fe12836188c7c88060805b00ac032802d07464dfc30b8615075202a42e88609126a029c143805680cb00b41d183a100563bac80e835f01c500b6015802d2196234c2508f890a860e143e4944706f620bc0af81e5010e10dc92a84f30dee0192043c69d09060156224836680a301549c3402d81120d54028866d000e00ac049915501ea0d6430a8617284e021c04d945f251200b204dc08906aa014433680070056024c8aa80f506b2185430b9427010e3c0c01640878b424892028c0070126185c88a802b22aa005430a805101361a7c95086ff06b21684043409b86be1bfa028c0510d561be2028d1150c2a001c0498617005645542ec897500a203e4043d34d005b00b402bc03f00ad00b601f811d0a9a021c5a5402b8b66288c04d802b20a2288c1d180e3230600b4526835f20da5062015ca230b6600ac04dc5d903d21dda015c007209a185482886171446182449a802b214a0b941749413080e1124013402b884e00ac9d4828281270d5c33786fe80430084381405f8c42001c311403f807e0c9c02f808f26ba510c01f805f064e00440e988ff05ad017e19480b6807f00fc0c9803f0006026ca2185f0807f091c001805f012600fc04dc329013502de047809b80060c8c05b809b1a2102de0018323017d0276298801681370c8c0018a9f048e000ca218559014902662ab85608127000c08e8d2e811f005c2998104811b06dc47b408b8a1a067a044c617004d021e194832516c1021681b86fe80c3492c09f402791ee021401389210006018415583230175021601380838006020c19383290561020e00182ad064a2d842a98a3c80ff000c4474075819a2d1a036c065038a1192030c0030252349202bca51167601841fd80570e3a2dca032c2e50b6d01860018074809b01340ad8158809b000c0978b5e804f013401384e10392073c86580610dae119431140618df600bc2a08622804f006c0138010809b006c0084043804a03940e6402780060d9c10484a10dfe151450f8027008603f40b0858a80870594a388114804f151450f816b25d2059a010c0650006022400180210086185c0414021804e010c001803500da008449580890a9e15442a6891f1232002c498402180060224021832500c20134001803500da1a2c03f820d0416008402180850dce145c28c88f1001e002203fc04300e21b9c476851711e1013602186c1009a000c471404d80861b040268003121d0136001911f0f461e3c02186bd076a1afc3608027006a24ac49289370a9e247c2a881891231009e00180890086000c01a808d009a23ec47188e700fe243400d802680ff010c37280a300fe1e9c42a8829011d01360218003006a0234030804d0036010c043808b064a24dc487911f11861e943bf8295002207cc038404d80860c944a28937121e447c3d28713009a023e30683b4809b253449b8043247a013408788f90a2e249448c803d123d02360018043006a02240468617126d0236021803500c21b0419288fb11da001c00485190dcd02260218089064e0c9444b40899136010c001832911c501960018043006a019449b408392020c944a24061906e000c3d0808901160184471833d11cd01b6036893680ff0224045833e80db) (ReplayFast.packedGroup 6 0x24c2c680ea8017002401990b90cca009c17092b7012613cc23d82db02260712004c66b019a189c2d58021010a021c06582ef0012008c02240098042021c04282ef0c4e032c33580cd0b56002436c8044801300b40028021010e021431380cb01a6002400a802705c219ac066800b013e013c05983bd00a202642508277012e0104a0e91ef256e150c213802a80830bbc33580cd0b5644a418080bd22d6191c02b4021809e0104032802100be0054013800b00d619ac06685ab005a0014170804d071201442508f89057600aa026c02d000a19ac06686cb01a601e417090090b8e124c4018793009a049c09c81f304e20204085808b00b1013685984cb018a0162020c02100be00b4002802705c219ac06681ff009e275c401879305f6049c02080690d964f3424984cb099e42cc2828389033e028a020c005067200f400285ab00a200c60ff82ed094217343d1881113c206cc25d402b8992133c0b0827080430bb41758068801700ac0198027009e098413282670cd6033430b80050b4a118410d8041014e0214043804d01961b2c177800b0db2027c01883bd0bc643dc8b28f2d100e08040fa8fed0ff620b438a838b09360082005c2452486124c0054041804e185c015803304ca0014335821b019a005402080552486124c04d81ff13ae1fe43ae8069015f0ce401e409b89261694035806505da1b2c2ff86470df10156027866b019a169406986ad0d721b6400880af00f2016405983bd013601442f182770a86201c1fc87fb101e227c9f083890c8e132426784f302be0152057c04f0b4a07fc4eb87f90fe2178c1de80cf078a028a020c027002a0994335812d00d900ae335846101a21aac2e08244804f009c015866b0c41009e013803f0081009e019805f005a0014057802680bf034c00840458df21bf4323853a804f19ac06685a50b921fe43cf803f00be12e40138341283e0112069c01b00a1002e354880d10161e8c07f4005800a002a052c0050149033e00281a8815f001405740cd800a040a064c0050191032e0028cd6818f00141cb40c1800a274a05fc00526b902ee0028298817300144d840b7800a0b8a05ac005062102c6002817c815b00149bb40a9800a4d6a053c0051205028e0028d68813f0014658409b800a304204cc005192102560028a50812300145924089800a29aa043c00518e102160028c6081070014688407f800a308203cc005187101de0028ec480eb00146974071800a3b22037c0051cd501ae0028bfa80d300146744067800a358a032c00517e901860028aac80bf00145b9405b800a2ca202cc005185101360028be2808b001459d4041800a2d4a01ec005153d00e60028ba2806b00147334033800a00cc59080510abe22dc2238e228067273c002c0030009003602283b280172c4c0198051162626b44af852f11a63bac213806a800b00e401a8617001600440058059006a00e401e800d0c1a4fc441e88350e26478c02081a3064a34ac6a28d41000a34ea020c00d140600d401c860d27360e8c00580590dca013419280a300821ffa026c00d140600d401c860d0746002c02c804d0eb234b2026d3f1106a478c41e8713273601040cb804c801700d45018039001600f402c800d00be016c03083250f09018637280a317a62f943f78bd480b71b9402d80a310be4524314919a80b70c9402d875515122a8409087ac80bf068c192878680b704442ae87ad1a1e048466f4059806a280c01c8505015a0364008805f04fa1eb2026c7451a7d00f601a80390b66013401e8059001a074c306806500b63fcc05a403d809a00e401a800b001a00f441c832510bd00f601a804d009e00f4288851700be44ac682405f864a44ac40c403d807a017c22d944c807b1b9405183250079017e35d86e7107a1c4c02f83250d1e191c02587ac80bf1aec373883d0e261a3c323804b10d1013601a904d007200440378718807b25bc3aa4039802a00f400680e10d7600fc02780390dce20f441a871323c6070402680cf275614fc8cd846d06820b1446c811c809b070401e800d01c21aec373883d100a00fc01a8007023a182403f865502f649341808704807300e401ec6e5009e1444119912b009900e602f8061007a00e4086805080731b9401a8071001a00e40d686090dc6030406340398ac200d4038800d01c21aec01f804f00d2191c01c8f0903c2175c04a80e6807b017c03080352256047401e809880c300fc03a405f8966004400680e10d761b9c01a803f000e074c067855b0ac2017c04182d50732191c1b382c51fed017e2d980f700a100d60309443006a017c192870080c3017c19280350cf5017e01a8c5b0d82013c02f86e7106a00346688a7d0aba326c02884fd18d9017e28c8511001244ac655405b8eee1902028c00300a2023c02d944326ed0146028805b8846510c0424051811e0b8a027c067007e041c03c4023801a004400d86cf05c5007e1b088f6801b000c006401d8d2e0172006c02300b60374006803d0845003e22b8060801b007402d80dd0046000c006800f0b6a007c2ea8011009e03e200fc82f0021003e02d8003001a16c400a801d01ba001c246800f06ae063a007c00f0df9003602d800d01ba00740078015003e01440aa801100be183424681d30c6a074c13784e304e205943e888d880bf037402d801d001a)) (q (ReplayFast.packedGroup 5 0x405b801b0026192c005855d00ce065400180088017001c0028015002601840ca8343000600f2003c001016a00fc0068007001e183400540178006032200ac0890aba01fa009c001016e006c037855d00b5004606b8180801f00d42ae8090801b02542ae80388017000400580b70036171434580cd001e091c0088063006619fc2d5800d002601cc02985df100e20244078825272a218c01b869107f2116c219842f0bae447400a92c91ea9005601d8fed0516076c09d40138b56006c0c5865b07f205a49b28862801b03342d5804f016e0004006818b094e14a412883f910e2116c1f283e70b3e055c7b0400d801a0332008c647009602c2007c68b0c450036063855d019d002e1d180010a5e234c02840018002003c0064001802a02b405480110746004c01980010c1202ec77580cd07f240ac1a180030015003e00a80ad015200441d18013006612847ab81270002192c41780bf03e6003c34788230f1a0bec00182eb0015003e250804f2196116c23687eb0006003c05240158176001405f80010152004405680030016049401985a7006202e2000c00100e2156402d400b801601d2000c011015a128486580a9017e000c01f80c1017202ec10e800f000a00040bb80330b4e00c4057400180021872007cf57105e04c4328400d8122156403b400b8ab200f2004c06f01060d0c03340018006002404e80090d9e127400486cf002a0004006800b0126185402e8665001e1a640368359089201ec21780a112160ec2006c47b0039000600580090d9e266430d80190c2a007c00b866b01a61be400686970422011c1d5804f02c200047cc803f01e204d488740198042002430a83ab009e007c33586cf0c3600a400b82bd0a564814455801906ce44440dc895924560462010c0090c360b947e4835f2465002e004800b2555006610880428017009c004800b0032008c36786150cd6008425082810a91008600486150cd61b3c00580190046062c30d8211005219bc013849d002a036c1d588ab009e008434b802b004a07340728959143e152a015c02900fa061c2a140278012002c00c8023011a151a011c6cf08aa046a00cc0090c2a0064004802309060124367802f0355008e010800b00121b3c30a866b2156008c34f861b0052084401780c3004e02840c3802a804f008c34f80090d9e42ac01780c3002e19ac13a821d0c2a186c10880290cde008400585bb028e009c015c2810a89009e0618959030e01f43b64023a1560024367849d0d320172010c00b00121b3c10c400b80121b3c15e400981a60024019800b015602a2005c00900661994013800b057a1aac068863d256e) (q (ReplayFast.packedGroup 1 0xc007847f08560b84308819d0f9d000e00980b5016e000c01980090aba00140304009800600cc00980b5016e019c002c125002d000e00a8007000a) (ReplayFast.packedGroup 0 0x23c0009443007e003400080b7003602d4003821d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35680 : (runProg 6 (evenMask 217) (s35680,get4 s35680 0) p35680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h94 h96 h100 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s35680 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z7060,(R u1 Z4 1)⟩,⟨Z883,Z4662,Z883,Z883⟩,⟨Z1895,(R (R Z5253 u86 86) u100 100),Z1895,Z1895⟩,⟨Z2657,Z5723,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z184 76),(R Z4104 u78 78),Z7274,(R u76 Z184 76)⟩,⟨Z1049,(R (R Z4948 u78 78) u90 90),Z1049,Z1049⟩,⟨Z2071,(R (R Z5360 u90 90) u100 100),Z2071,Z2071⟩,⟨Z2873,Z5802,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z368 71),(R Z4303 u90 90),Z7516,(R u71 Z368 71)⟩,⟨(R u28 Z1346 28),(R Z5036 u78 78),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2240 u111 111),Z5460,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6761 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4492 u100 100),(R Z7682 u111 111),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1701 65),(R Z5133 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2427,(R Z5580 u93 93),Z2427,Z2427⟩,⟨Z3534,Z6900,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,Z7084,(R u65 Z25 65)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨Z1931,(R Z5275 u86 86),Z1931,Z1931⟩,⟨(R u116 (R Z2716 u100 100) 116),Z5747,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨Z286,(R Z4144 u100 100),Z7314,Z286⟩,⟨(R u7 Z1139 7),(R Z4965 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z5379 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z5825,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4332,Z7553,(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),(R Z5052 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z5481,Z2269,Z2269⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4535,(R Z7779 u111 111),(R u7 Z714 7)⟩,⟨Z1746,Z5154,Z1746,Z1746⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5667 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3591,Z6934,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7176,(R u1 Z41 1)⟩,⟨Z967,(R (R Z4909 u78 78) u100 100),Z967,Z967⟩,⟨(R u7 Z1987 7),(R Z5302 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5767,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4193 u86 86),(R Z7392 u111 111),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5001 u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z5397 u90 90),Z2164,Z2164⟩,⟨(R u57 Z3022 57),Z5848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4356,Z7605,Z519⟩,⟨Z1553,(R (R Z5074 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2339,Z5503,Z2339,Z2339⟩,⟨Z3425,Z6852,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),Z4578,(R Z7824 u111 111),(R Z780 u12 12)⟩,⟨Z1777,Z5176,Z1777,Z1777⟩,⟨(R u121 Z2551 121),(R Z5684 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z6976,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4059 u78 78) u90 90),Z7229,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1000 116),(R (R Z4929 u78 78) u86 86),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2033,(R Z5325 u90 90),Z2033,Z2033⟩,⟨Z2851,Z5783,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z336 7),(R Z4254 u90 90),Z7478,(R u7 Z336 7)⟩,⟨(R u96 Z1226 96),(R Z5017 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2204,(R Z5422 u93 93),Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z6713,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4404 u93 93),Z7629,(R u76 Z587 76)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5094,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u46 Z2370 46),(R Z5548 u93 93),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3495,Z6880,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z843 65),Z4619,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R (R Z5205 u86 86) u90 90),Z1820,Z1820⟩,⟨(R Z2635 u52 52),(R Z5703 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,(R Z7024 u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,Z7064,(R u1 Z12 1)⟩,⟨Z888,Z4670,Z888,Z888⟩,⟨Z1902,(R (R Z5257 u86 86) u100 100),Z1902,Z1902⟩,⟨(R u116 Z2693 116),Z5732,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4114 u78 78),(R Z7284 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4952 u78 78) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),(R Z5364 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2877,Z5807,Z2877,Z2877⟩⟩,⟨⟨Z387,(R Z4308 u90 90),Z7538,Z387⟩,⟨Z1358,(R Z5040 u78 78),Z1358,Z1358⟩,⟨Z2244,Z5466,Z2244,Z2244⟩,⟨Z3321,Z6787,Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4502 u100 100),Z7707,Z654⟩,⟨Z1712,(R Z5137 u100 100),Z1712,Z1712⟩,⟨Z2459,(R Z5654 u100 100),Z2459,Z2459⟩,⟨Z3550,Z6911,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7103,(R u65 Z29 65)⟩,⟨Z942,Z4706,Z942,Z942⟩,⟨Z1954,(R Z5283 u86 86),Z1954,Z1954⟩,⟨Z2735,Z5752,Z2735,Z2735⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4164,Z7334,(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z4973 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z5383 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5836,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,Z4338,Z7571,Z459⟩,⟨(R u28 Z1409 28),(R Z5056 u78 78),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2275 76),Z5489,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3378,Z6814,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z4556,Z7787,(R u7 Z722 7)⟩,⟨Z1758,Z5159,Z1758,Z1758⟩,⟨(R u57 Z2515 57),(R Z5671 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,Z6941,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7196,(R u65 Z63 65)⟩,⟨Z971,(R Z4914 u78 78),Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z5308 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z5771,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R Z4213 u86 86),Z7417,(R u71 Z324 71)⟩,⟨Z1186,(R Z5005 u78 78),Z1186,Z1186⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5401 u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3032 57),Z5852,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4364,Z7612,(R u76 Z529 76)⟩,⟨(R Z1574 u32 32),(R Z5079 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5521 u93 93) u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,Z6859,Z3441,Z3441⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z4586,(R Z7834 u111 111),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1788,Z5181,Z1788,Z1788⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5690 u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z6986,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4068 u78 78) u93 93),Z7242,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,(R (R Z4934 u78 78) u86 86),Z1008,Z1008⟩,⟨Z2042,(R (R Z5331 u90 90) u93 93),Z2042,Z2042⟩,⟨Z2855,Z5787,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4260 u90 90) u93 93),Z7492,(R u7 Z340 7)⟩,⟨Z1235,(R Z5021 u78 78),Z1235,Z1235⟩,⟨Z2212,(R Z5429 u93 93),Z2212,Z2212⟩,⟨(R u116 Z3105 116),Z6720,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4415 u93 93),Z7639,(R (R u76 Z596 76) u92 92)⟩,⟨Z1659,Z5098,Z1659,Z1659⟩,⟨Z2408,(R Z5557 u93 93),Z2408,Z2408⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),Z4629,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5212 u86 86),Z1827,Z1827⟩,⟨(R u116 Z2642 116),Z5709,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,Z7037,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7070,(R u1 Z16 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z4676,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1914,(R Z5266 u86 86),Z1914,Z1914⟩,⟨(R u116 Z2699 116),Z5736,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4120 u78 78),Z7294,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z4957 u78 78),Z1088,Z1088⟩,⟨(R Z2082 u100 100),(R Z5371 u90 90),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5816,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),Z7542,(R u1 Z398 1)⟩,⟨Z1384,(R Z5044 u78 78),Z1384,Z1384⟩,⟨Z2250,Z5471,Z2250,Z2250⟩,⟨Z3328,Z6798,Z3328,Z3328⟩⟩,⟨⟨(R u46 Z661 46),(R Z4510 u100 100),Z7718,(R u46 Z661 46)⟩,⟨Z1723,Z5142,Z1723,Z1723⟩,⟨Z2472,(R Z5658 u100 100),Z2472,Z2472⟩,⟨Z3568,Z6924,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,Z7122,(R u65 Z33 65)⟩,⟨Z948,Z4716,Z948,Z948⟩,⟨(R Z1973 u118 118),(R Z5292 u86 86),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5758,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4172,Z7364,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z4991 u78 78) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z5388 u90 90),Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z5840,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4343,Z7582,(R u76 Z470 76)⟩,⟨Z1458,(R Z5063 u86 86),Z1458,Z1458⟩,⟨(R u76 Z2284 76),Z5493,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3386,Z6831,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4562,Z7798,(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z5164,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),(R Z5675 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z6952,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7210,(R u65 Z67 65)⟩,⟨Z976,(R Z4919 u78 78),Z976,Z976⟩,⟨(R u71 Z2010 71),(R Z5316 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,Z5775,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z328 71),(R Z4228 u86 86),Z7455,(R u71 Z328 71)⟩,⟨(R Z1203 u32 32),(R Z5009 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5407 u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3046 121),Z5857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4376 u93 93) u100 100),Z7617,(R u76 Z573 76)⟩,⟨(R u96 Z1584 96),(R Z5085 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5530 u93 93) u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3447,Z6865,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z802 76),Z4596,(R Z7847 u111 111),(R u76 Z802 76)⟩,⟨Z1805,Z5192,Z1805,Z1805⟩,⟨(R u116 Z2589 116),(R Z5695 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3670,Z7008,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,(R Z4086 u78 78),(R Z7262 u111 111),Z160⟩,⟨(R Z1017 u92 92),(R (R (R Z4938 u78 78) u90 90) u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2050,(R (R Z5338 u90 90) u93 93),Z2050,Z2050⟩,⟨Z2862,Z5791,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u90 90),Z7496,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5028 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,(R Z5447 u100 100),Z2223,Z2223⟩,⟨(R (R Z3232 u61 61) u64 64),Z6740,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z602,(R Z4470 u100 100),Z7661,Z602⟩,⟨(R u1 Z1675 1),(R Z5108 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2415,(R Z5566 u93 93),Z2415,Z2415⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨Z859,Z4644,Z859,Z859⟩,⟨Z1836,(R Z5218 u86 86),Z1836,Z1836⟩,⟨(R u116 Z2646 116),Z5713,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3756,Z7042,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,Z7077,(R u65 Z20 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4687,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1923,(R Z5271 u86 86),Z1923,Z1923⟩,⟨(R u116 Z2707 116),Z5741,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z267,Z4130,Z7301,Z267⟩,⟨Z1129,(R Z4961 u78 78),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5375 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2911 116),Z5820,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4327,Z7548,(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),(R Z5048 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2259,Z5476,Z2259,Z2259⟩,⟨Z3353,Z6802,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4524,Z7770,Z705⟩,⟨Z1734,Z5148,Z1734,Z1734⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5663 u100 100),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3583,Z6928,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7154,(R u1 Z37 1)⟩,⟨Z956,(R (R Z4904 u78 78) u86 86),Z956,Z956⟩,⟨Z1977,(R Z5296 u86 86),Z1977,Z1977⟩,⟨Z2761,Z5762,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),Z4180,Z7383,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z4996 u78 78) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5393 u90 90),Z2145,Z2145⟩,⟨Z3018,Z5844,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),Z4349,Z7599,(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5069 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2296 46),Z5498,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3413,Z6838,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),Z4568,(R Z7809 u111 111),(R u71 Z748 71)⟩,⟨Z1768,Z5170,Z1768,Z1768⟩,⟨(R u121 Z2544 121),(R Z5679 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3639,Z6963,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,Z7222,(R u65 Z71 65)⟩,⟨(R u28 Z984 28),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),(R Z5320 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2842,Z5779,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z332 71),(R Z4244 u86 86),Z7473,(R u71 Z332 71)⟩,⟨(R u96 Z1213 96),(R Z5013 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2196,(R Z5415 u90 90),Z2196,Z2196⟩,⟨(R u121 Z3056 121),Z5868,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4394 u93 93),Z7622,(R u76 Z579 76)⟩,⟨(R u96 Z1589 96),(R Z5090 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5541 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3472,(R Z6871 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4608,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R (R Z5198 u86 86) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5699 u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3696,Z7016,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4095 u78 78),Z7267,(R Z165 u12 12)⟩,⟨Z1032,(R (R Z4944 u78 78) u90 90),Z1032,Z1032⟩,⟨Z2058,(R (R Z5355 u90 90) u100 100),Z2058,Z2058⟩,⟨Z2866,Z5797,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z364 71),(R Z4286 u90 90),Z7506,(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),(R Z5032 u78 78),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2236 u111 111),(R Z5452 u100 100),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6756,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z620,(R Z4480 u100 100),(R Z7675 u111 111),Z620⟩,⟨(R u65 Z1694 65),(R Z5129 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2422,(R Z5571 u93 93),Z2422,Z2422⟩,⟨Z3527,Z6895,Z3527,Z3527⟩⟩,⟨⟨Z875,Z4652,Z875,Z875⟩,⟨Z1871,(R (R Z5225 u86 86) u93 93),Z1871,Z1871⟩,⟨Z2651,Z5717,Z2651,Z2651⟩,⟨Z3775,Z7049,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z7061,(R u1 Z5 1)⟩,⟨Z884,Z4666,Z884,Z884⟩,⟨Z1897,(R (R Z5254 u86 86) u100 100),Z1897,Z1897⟩,⟨Z2658,Z5725,Z2658,Z2658⟩⟩,⟨⟨(R Z190 u100 100),(R Z4108 u78 78),(R Z7275 u111 111),(R Z190 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4949 u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,(R (R Z5361 u90 90) u100 100),Z2072,Z2072⟩,⟨Z2874,Z5804,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4305 u90 90),Z7517,(R u71 Z369 71)⟩,⟨(R u28 Z1347 28),(R Z5037 u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2241 u111 111),Z5462,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,Z6763,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4494 u100 100),Z7699,(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5134 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z5581 u93 93),Z2454,Z2454⟩,⟨Z3545,Z6901,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,Z7089,(R u65 Z26 65)⟩,⟨Z938,Z4698,Z938,Z938⟩,⟨Z1937,(R Z5276 u86 86),Z1937,Z1937⟩,⟨(R u116 (R Z2717 u100 100) 116),Z5748,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4150,Z7320,(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1141 7),(R (R Z4969 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5380 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z5827,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4334,Z7557,(R u65 Z431 65)⟩,⟨(R u28 Z1396 28),(R Z5053 u78 78),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2271,Z5482,Z2271,Z2271⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4547,Z7782,(R u7 Z716 7)⟩,⟨Z1755,Z5155,Z1755,Z1755⟩,⟨Z2507,(R Z5668 u100 100),Z2507,Z2507⟩,⟨Z3593,Z6938,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7182,(R u1 Z42 1)⟩,⟨Z968,(R Z4910 u78 78),Z968,Z968⟩,⟨(R u7 Z1990 7),(R Z5303 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5768,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4195 u86 86),Z7394,(R u71 Z320 71)⟩,⟨Z1177,(R Z5002 u78 78),Z1177,Z1177⟩,⟨Z2166,(R Z5398 u90 90),Z2166,Z2166⟩,⟨(R u57 Z3029 57),Z5849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4358,Z7606,(R u76 Z522 76)⟩,⟨Z1566,(R (R Z5076 u90 90) u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5504,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z4582,(R Z7827 u111 111),(R (R Z781 u12 12) u32 32)⟩,⟨Z1779,Z5177,Z1779,Z1779⟩,⟨Z2556,(R Z5686 u100 100),Z2556,Z2556⟩,⟨Z3651,Z6977,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4060 u78 78) u90 90),Z7231,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R (R Z4930 u78 78) u86 86),Z1002,Z1002⟩,⟨Z2036,(R Z5326 u90 90),Z2036,Z2036⟩,⟨Z2852,Z5784,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),(R Z4255 u90 90),Z7485,(R u7 Z337 7)⟩,⟨Z1227,(R Z5018 u78 78),Z1227,Z1227⟩,⟨Z2206,(R Z5424 u93 93),Z2206,Z2206⟩,⟨Z3069,Z6715,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z590 76),(R Z4408 u93 93),(R Z7631 u111 111),(R u76 Z590 76)⟩,⟨(R u96 Z1640 96),Z5095,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,(R Z5549 u93 93),Z2402,Z2402⟩,⟨Z3498,(R Z6882 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5206 u86 86) u90 90),Z1822,Z1822⟩,⟨(R Z2637 u52 52),(R Z5704 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3721,Z7026,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7067,(R u1 Z13 1)⟩,⟨Z894,Z4672,Z894,Z894⟩,⟨Z1903,(R Z5258 u86 86),Z1903,Z1903⟩,⟨(R u116 Z2694 116),Z5733,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4115 u78 78),(R Z7287 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4954 u78 78) u100 100),Z1077,Z1077⟩,⟨(R Z2079 u100 100),(R Z5365 u90 90),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2878,Z5809,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),Z7539,(R u1 Z389 1)⟩,⟨Z1378,(R Z5041 u78 78),Z1378,Z1378⟩,⟨Z2245,Z5467,Z2245,Z2245⟩,⟨Z3322,Z6792,Z3322,Z3322⟩⟩,⟨⟨(R u46 Z656 46),(R Z4504 u100 100),Z7708,(R u46 Z656 46)⟩,⟨Z1715,Z5138,Z1715,Z1715⟩,⟨Z2461,(R Z5655 u100 100),Z2461,Z2461⟩,⟨Z3563,Z6918,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7106,(R u65 Z30 65)⟩,⟨Z943,Z4707,Z943,Z943⟩,⟨Z1957,(R Z5284 u86 86),Z1957,Z1957⟩,⟨Z2738,Z5754,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z302 7),Z4166,Z7337,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z4975 u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z5384 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z5837,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4339,Z7572,(R Z461 u12 12)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5058 u86 86),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u76 Z2278 76),Z5490,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3382,(R Z6815 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4558,(R Z7788 u111 111),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z5160,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2518 57),(R Z5672 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z6942,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7207,(R u65 Z64 65)⟩,⟨(R u28 Z972 28),(R Z4915 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),(R Z5312 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2827,Z5772,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z325 71),(R Z4214 u86 86),Z7428,(R u71 Z325 71)⟩,⟨Z1194,(R Z5006 u78 78),Z1194,Z1194⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5402 u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z5853,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,Z4366,Z7613,Z531⟩,⟨(R Z1577 u32 32),(R Z5080 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z5522 u93 93) u100 100),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3443,(R Z6860 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z791 76),Z4590,(R Z7837 u111 111),(R u76 Z791 76)⟩,⟨Z1789,Z5182,Z1789,Z1789⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5691 u100 100),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,Z6987,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4074 u78 78) u100 100),Z7258,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1009 116),(R (R Z4935 u78 78) u86 86),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2044,(R (R Z5333 u90 90) u93 93),Z2044,Z2044⟩,⟨Z2856,Z5788,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4266 u90 90) u100 100),Z7493,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5022 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R Z5430 u93 93),Z2213,Z2213⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6725,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4416 u93 93),Z7653,(R (R u76 Z597 76) u92 92)⟩,⟨(R u1 Z1663 1),Z5099,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,(R Z5558 u93 93),Z2409,Z2409⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),Z4631,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5215 u86 86),Z1829,Z1829⟩,⟨(R u116 Z2643 116),Z5710,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3742,Z7038,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z7074,(R u1 Z17 1)⟩,⟨(R Z913 u86 86),Z4680,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1919,(R Z5268 u86 86),Z1919,Z1919⟩,⟨(R u116 Z2701 116),Z5737,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u86 86),Z7295,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4958 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z5372 u90 90),Z2083,Z2083⟩,⟨(R (R Z2903 u52 52) u64 64),Z5817,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4321 u100 100),(R Z7543 u111 111),(R u65 Z415 65)⟩,⟨Z1385,(R Z5045 u78 78),Z1385,Z1385⟩,⟨Z2253,Z5472,Z2253,Z2253⟩,⟨Z3335,Z6799,Z3335,Z3335⟩⟩,⟨⟨Z663,Z4514,Z7719,Z663⟩,⟨Z1724,Z5143,Z1724,Z1724⟩,⟨(R Z2479 u64 64),(R Z5660 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7139,(R u65 Z34 65)⟩,⟨Z950,Z4720,Z950,Z950⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5293 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5759,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4176,Z7371,(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R (R Z4992 u78 78) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z5389 u90 90),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z5841,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4344,Z7583,(R u76 Z481 76)⟩,⟨Z1461,(R Z5064 u86 86),Z1461,Z1461⟩,⟨(R u76 Z2287 76),Z5494,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,Z6832,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4563,Z7799,(R u71 Z739 71)⟩,⟨Z1763,Z5165,Z1763,Z1763⟩,⟨(R u121 Z2538 121),(R Z5676 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7212 u111 111),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),(R Z4920 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),(R Z5317 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2834,Z5776,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),(R Z4235 u86 86),Z7462,(R u71 Z329 71)⟩,⟨(R Z1204 u32 32),(R Z5010 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2189,(R Z5409 u90 90),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z5861,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4384 u93 93),Z7618,(R u76 Z574 76)⟩,⟨(R u96 Z1585 96),(R Z5086 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5531 u93 93) u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3469,(R Z6866 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z4598,(R Z7850 u111 111),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1808,(R (R Z5193 u86 86) u90 90),Z1808,Z1808⟩,⟨(R u116 Z2590 116),(R Z5696 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7010,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4088 u78 78),Z7264,(R Z162 u12 12)⟩,⟨Z1023,(R (R (R Z4940 u78 78) u90 90) u100 100),Z1023,Z1023⟩,⟨Z2052,(R (R Z5352 u90 90) u100 100),Z2052,Z2052⟩,⟨Z2863,Z5793,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),(R Z4278 u90 90),Z7497,(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5029 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z5448 u100 100),Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),Z6741,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R Z4474 u100 100),Z7667,Z609⟩,⟨Z1680,(R Z5113 u93 93),Z1680,Z1680⟩,⟨Z2417,(R Z5567 u93 93),Z2417,Z2417⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩,⟨⟨Z864,Z4646,Z864,Z864⟩,⟨(R Z1839 u52 52),(R Z5219 u86 86),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2647 116),Z5714,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3757,Z7044,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7078,(R u65 Z21 65)⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨Z1924,(R Z5272 u86 86),Z1924,Z1924⟩,⟨(R u116 Z2710 116),Z5744,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z268,Z4131,Z7302,Z268⟩,⟨(R u7 Z1132 7),(R Z4962 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5376 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2914,Z5821,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R Z7549 u111 111),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),(R Z5049 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2264 u12 12),Z5478,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3355,(R Z6803 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4528,Z7776,(R u7 Z707 7)⟩,⟨Z1735,Z5149,Z1735,Z1735⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z5664 u100 100),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3585,(R Z6929 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7158,(R u1 Z38 1)⟩,⟨Z958,(R (R Z4905 u78 78) u90 90),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5297 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,Z5763,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),Z4184,Z7384,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z4997 u78 78) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z5394 u90 90),Z2151,Z2151⟩,⟨(R u57 Z3019 57),Z5845,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4350,Z7601,(R Z515 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5071 u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),Z5499,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3415,Z6849,Z3415,Z3415⟩⟩,⟨⟨Z758,Z4570,Z7811,Z758⟩,⟨Z1771,Z5172,Z1771,Z1771⟩,⟨(R u121 Z2547 121),(R Z5680 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,(R Z4052 u78 78),Z7223,Z87⟩,⟨(R u28 Z987 28),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2030,(R Z5321 u90 90),Z2030,Z2030⟩,⟨Z2848,Z5780,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R Z4247 u86 86),Z7474,(R u71 Z333 71)⟩,⟨Z1215,(R Z5014 u78 78),Z1215,Z1215⟩,⟨Z2198,(R Z5416 u90 90),Z2198,Z2198⟩,⟨(R u121 Z3057 121),Z5869,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4396 u93 93),Z7623,(R u76 Z581 76)⟩,⟨Z1598,Z5091,Z1598,Z1598⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5542 u93 93),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3473,Z6874,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z817 1),Z4610,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R (R Z5199 u86 86) u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2613,(R Z5700 u100 100),Z2613,Z2613⟩,⟨Z3707,Z7017,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4096 u78 78),(R Z7269 u111 111),(R Z166 u12 12)⟩,⟨Z1044,(R (R Z4945 u78 78) u90 90),Z1044,Z1044⟩,⟨Z2059,(R (R Z5356 u90 90) u100 100),Z2059,Z2059⟩,⟨Z2868,Z5799,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),(R Z4291 u90 90),Z7507,(R u71 Z365 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5033 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2237 u111 111),(R Z5453 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6757,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z621,(R Z4486 u100 100),Z7677,Z621⟩,⟨(R u65 Z1695 65),(R Z5130 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,(R Z5573 u93 93),Z2423,Z2423⟩,⟨Z3528,Z6896,Z3528,Z3528⟩⟩,⟨⟨Z877,Z4654,Z877,Z877⟩,⟨Z1879,(R (R Z5233 u86 86) u93 93),Z1879,Z1879⟩,⟨Z2652,Z5718,Z2652,Z2652⟩,⟨Z3776,Z7054,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z7062,(R u1 Z6 1)⟩,⟨Z885,Z4667,Z885,Z885⟩,⟨Z1899,(R (R Z5255 u86 86) u100 100),Z1899,Z1899⟩,⟨Z2659,Z5727,Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z4112 u78 78),Z7278,Z194⟩,⟨(R Z1072 u86 86),(R (R Z4950 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,(R (R Z5362 u90 90) u100 100),Z2076,Z2076⟩,⟨Z2875,Z5805,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u90 90),Z7518,(R u71 Z370 71)⟩,⟨(R u28 Z1349 28),(R Z5038 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2242,Z5464,Z2242,Z2242⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R Z4495 u100 100),Z7704,(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5135 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u46 Z2456 46),(R Z5585 u93 93),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3546,Z6902,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7100,(R u65 Z27 65)⟩,⟨Z940,Z4702,Z940,Z940⟩,⟨(R u46 Z1942 46),(R Z5280 u86 86),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z5750,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z4154,Z7326,(R Z295 u78 78)⟩,⟨(R u7 Z1143 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z5381 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z5830,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4335,Z7567,Z436⟩,⟨(R u28 Z1398 28),(R Z5054 u78 78),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2272 76),Z5486,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4548,(R Z7784 u111 111),(R u7 Z719 7)⟩,⟨Z1756,Z5156,Z1756,Z1756⟩,⟨(R u57 Z2509 57),(R Z5669 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z6939,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7185 u111 111),(R u1 Z43 1)⟩,⟨Z969,(R Z4911 u78 78),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5304 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),Z5769,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4196 u86 86),Z7404,(R u71 Z321 71)⟩,⟨Z1182,(R Z5003 u78 78),Z1182,Z1182⟩,⟨Z2171,(R Z5399 u90 90),Z2171,Z2171⟩,⟨(R u57 Z3030 57),Z5850,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4359,Z7607,(R u76 Z525 76)⟩,⟨Z1569,(R Z5077 u90 90),Z1569,Z1569⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5505,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4583,(R Z7831 u111 111),(R (R Z783 u12 12) u32 32)⟩,⟨Z1782,Z5178,Z1782,Z1782⟩,⟨Z2560,(R Z5687 u100 100),Z2560,Z2560⟩,⟨Z3656,Z6978,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4062 u78 78),Z7232,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1003 116),(R (R Z4931 u78 78) u86 86),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2038,(R (R (R Z5328 u90 90) u93 93) u100 100),Z2038,Z2038⟩,⟨Z2853,Z5785,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4258 u90 90) u93 93),Z7489,(R u7 Z338 7)⟩,⟨(R u96 Z1228 96),(R Z5019 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,(R Z5427 u93 93),Z2207,Z2207⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4412 u93 93),Z7636,(R (R u76 Z593 76) u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5096,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2404,(R Z5550 u93 93),Z2404,Z2404⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),Z4624,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5207 u86 86) u90 90),Z1823,Z1823⟩,⟨(R Z2638 u52 52),(R Z5705 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3722,(R Z7028 u111 111),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7068,(R u1 Z14 1)⟩,⟨Z906,Z4674,Z906,Z906⟩,⟨Z1905,(R Z5261 u86 86),Z1905,Z1905⟩,⟨(R u116 Z2696 116),Z5734,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4116 u78 78),(R Z7291 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z4955 u78 78),Z1079,Z1079⟩,⟨Z2080,(R Z5366 u90 90),Z2080,Z2080⟩,⟨Z2888,Z5810,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u90 90),Z7540,(R u1 Z392 1)⟩,⟨Z1379,(R Z5042 u78 78),Z1379,Z1379⟩,⟨Z2247,Z5469,Z2247,Z2247⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4506 u100 100),Z7712,Z657⟩,⟨Z1717,Z5140,Z1717,Z1717⟩,⟨Z2463,(R Z5656 u100 100),Z2463,Z2463⟩,⟨Z3564,Z6919,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7107,(R u65 Z31 65)⟩,⟨Z945,Z4712,Z945,Z945⟩,⟨Z1963,(R Z5285 u86 86),Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z5755,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4168,(R Z7340 u111 111),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5385 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z5838,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4340,Z7573,(R Z462 u12 12)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5061 u86 86) u100 100),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2280,Z5491,Z2280,Z2280⟩,⟨Z3384,Z6822,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4560,(R Z7791 u111 111),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z5162,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2521 57),(R Z5673 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z6946,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7208,(R u65 Z65 65)⟩,⟨Z973,(R Z4917 u78 78),Z973,Z973⟩,⟨(R u7 Z1997 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,Z5773,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),(R Z4216 u86 86),Z7433,(R u71 Z326 71)⟩,⟨Z1195,(R Z5007 u78 78),Z1195,Z1195⟩,⟨(R Z2186 u122 122),(R Z5405 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3034 57),Z5854,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4367,Z7614,Z535⟩,⟨(R Z1578 u32 32),(R Z5081 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5523 u93 93) u100 100),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩,⟨⟨(R u96 Z794 96),Z4592,(R Z7843 u111 111),(R u96 Z794 96)⟩,⟨Z1790,Z5188,Z1790,Z1790⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5692 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z6988,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4080 u78 78),Z7259,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1012 116),(R (R Z4936 u78 78) u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2047,(R (R Z5334 u90 90) u93 93),Z2047,Z2047⟩,⟨Z2859,Z5789,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4267 u90 90) u100 100),Z7494,(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5026 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z5444 u100 100),Z2217,Z2217⟩,⟨Z3211,Z6732,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4418 u93 93),Z7654,(R (R u76 Z598 76) u92 92)⟩,⟨(R u1 Z1666 1),Z5101,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,(R Z5559 u93 93),Z2412,Z2412⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),Z4636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5216 u86 86),Z1831,Z1831⟩,⟨(R u116 Z2644 116),Z5711,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3750,Z7040,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,Z7075,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),Z4682,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1920,(R Z5269 u86 86),Z1920,Z1920⟩,⟨(R u116 Z2703 116),Z5738,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4126 u90 90),Z7299,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4959 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5373 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5818,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u100 100),Z7546,(R u65 Z418 65)⟩,⟨Z1386,(R Z5046 u78 78),Z1386,Z1386⟩,⟨Z2254,Z5474,Z2254,Z2254⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩,⟨⟨(R u46 Z667 46),Z4516,(R Z7720 u111 111),(R u46 Z667 46)⟩,⟨Z1726,Z5146,Z1726,Z1726⟩,⟨Z2498,(R Z5661 u100 100),Z2498,Z2498⟩,⟨Z3581,Z6926,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7145,Z35⟩,⟨Z952,Z4730,Z952,Z952⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5294 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2757,Z5760,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),Z4178,Z7377,(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R (R Z4994 u78 78) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2141 46),(R Z5390 u90 90),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2963 121),Z5842,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4346,(R Z7585 u111 111),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,(R Z5066 u86 86),Z1464,Z1464⟩,⟨(R Z2289 u100 100),Z5495,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3390,Z6833,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4564,Z7803,(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),Z5167,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2541 121),(R Z5677 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3627,Z6954,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7220,(R u65 Z69 65)⟩,⟨(R u28 Z981 28),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),(R Z5318 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z5777,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4236 u86 86),Z7467,(R u71 Z330 71)⟩,⟨Z1205,(R Z5011 u78 78),Z1205,Z1205⟩,⟨Z2191,(R Z5411 u90 90),Z2191,Z2191⟩,⟨(R u121 Z3048 121),Z5864,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4388 u93 93),Z7619,(R u76 Z576 76)⟩,⟨(R u96 Z1586 96),(R Z5087 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5532 u93 93),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩,⟨⟨(R u96 Z804 96),Z4600,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1813 u100 100),(R (R (R Z5194 u86 86) u90 90) u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2596,(R Z5697 u100 100),Z2596,Z2596⟩,⟨Z3690,Z7011,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4090 u78 78),Z7265,(R Z163 u12 12)⟩,⟨Z1025,(R (R Z4941 u78 78) u90 90),Z1025,Z1025⟩,⟨Z2053,(R (R Z5353 u90 90) u100 100),Z2053,Z2053⟩,⟨Z2864,Z5794,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R Z4282 u90 90),(R Z7498 u111 111),(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5030 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2230,(R Z5449 u100 100),Z2230,Z2230⟩,⟨(R (R Z3234 u61 61) u64 64),Z6742,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z611,(R Z4476 u100 100),Z7672,Z611⟩,⟨(R u65 Z1689 65),(R Z5127 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,(R Z5569 u93 93),Z2418,Z2418⟩,⟨Z3522,Z6893,Z3522,Z3522⟩⟩,⟨⟨Z871,Z4648,Z871,Z871⟩,⟨(R Z1842 u52 52),(R Z5220 u86 86),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2648 116),Z5715,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3762,Z7046,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,Z7081,(R u65 Z22 65)⟩,⟨Z924,Z4692,Z924,Z924⟩,⟨Z1925,(R Z5273 u86 86),Z1925,Z1925⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5745,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z269,(R Z4136 u93 93),Z7303,Z269⟩,⟨(R u7 Z1135 7),(R Z4963 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R Z5377 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z2923 116),Z5822,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,Z7551,(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R Z5050 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2266 u12 12),Z5479,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4530,Z7777,(R u7 Z710 7)⟩,⟨Z1743,Z5150,Z1743,Z1743⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z5665 u100 100),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3586,Z6932,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7160 u111 111),(R u1 Z39 1)⟩,⟨Z964,(R Z4906 u78 78),Z964,Z964⟩,⟨(R u7 Z1984 7),(R Z5298 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5765,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4187,(R Z7385 u111 111),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z4999 u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2154 46),(R Z5395 u90 90),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3020 57),Z5846,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4351,(R Z7602 u111 111),(R Z517 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5072 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5500,Z2310,Z2310⟩,⟨Z3422,Z6850,Z3422,Z3422⟩⟩,⟨⟨Z773,Z4571,Z7818,Z773⟩,⟨Z1773,Z5173,Z1773,Z1773⟩,⟨(R u121 Z2548 121),(R Z5682 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6965,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4056 u78 78) u86 86),(R Z7224 u111 111),Z88⟩,⟨Z997,(R (R Z4926 u78 78) u86 86),Z997,Z997⟩,⟨Z2031,(R Z5322 u90 90),Z2031,Z2031⟩,⟨Z2849,Z5781,Z2849,Z2849⟩⟩,⟨⟨Z334,(R Z4248 u86 86),Z7475,Z334⟩,⟨(R u96 Z1217 96),(R Z5015 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2200,(R (R Z5419 u93 93) u100 100),Z2200,Z2200⟩,⟨(R u121 Z3058 121),Z5871,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4400 u93 93),(R Z7624 u111 111),(R u76 Z583 76)⟩,⟨(R Z1605 u93 93),Z5092,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5544 u93 93),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3489,(R Z6875 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4614,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R (R Z5201 u86 86) u90 90),Z1817,Z1817⟩,⟨Z2632,(R Z5701 u100 100),Z2632,Z2632⟩,⟨Z3712,Z7022,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4100 u78 78),Z7272,(R u76 Z178 76)⟩,⟨Z1046,(R (R Z4946 u78 78) u90 90),Z1046,Z1046⟩,⟨Z2064,(R (R Z5357 u90 90) u100 100),Z2064,Z2064⟩,⟨Z2869,Z5800,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),(R Z4294 u90 90),Z7508,(R u71 Z366 71)⟩,⟨Z1341,(R Z5034 u78 78),Z1341,Z1341⟩,⟨(R Z2238 u111 111),Z5454,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6758,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4487 u100 100),(R Z7679 u111 111),Z625⟩,⟨(R u65 Z1698 65),(R Z5131 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2425,(R Z5576 u93 93),Z2425,Z2425⟩,⟨Z3530,Z6897,Z3530,Z3530⟩⟩,⟨⟨Z879,Z4655,Z879,Z879⟩,⟨Z1893,(R (R Z5248 u86 86) u100 100),Z1893,Z1893⟩,⟨Z2655,Z5720,Z2655,Z2655⟩,⟨Z3778,Z7055,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,Z7063,(R u1 Z7 1)⟩,⟨Z887,Z4668,Z887,Z887⟩,⟨Z1900,(R (R Z5256 u86 86) u100 100),Z1900,Z1900⟩,⟨Z2665,Z5729,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4113 u78 78),Z7279,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4951 u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R Z5363 u90 90),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2876,Z5806,Z2876,Z2876⟩⟩,⟨⟨Z386,(R Z4307 u90 90),Z7533,Z386⟩,⟨(R u28 Z1350 28),(R Z5039 u78 78),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2243,Z5465,Z2243,Z2243⟩,⟨Z3319,Z6773,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4500 u100 100),Z7706,Z653⟩,⟨Z1706,(R Z5136 u100 100),Z1706,Z1706⟩,⟨(R u46 Z2458 46),(R Z5653 u100 100),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3547,Z6909,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7101,(R u65 Z28 65)⟩,⟨Z941,Z4703,Z941,Z941⟩,⟨Z1951,(R Z5282 u86 86),Z1951,Z1951⟩,⟨Z2719,Z5751,Z2719,Z2719⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4162,(R Z7329 u111 111),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R Z5382 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z5833,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4336,Z7569,Z440⟩,⟨(R u28 Z1403 28),(R Z5055 u78 78),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2274,Z5488,Z2274,Z2274⟩,⟨Z3376,Z6813,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4554,Z7786,(R u7 Z720 7)⟩,⟨Z1757,Z5158,Z1757,Z1757⟩,⟨(R u57 Z2512 57),(R Z5670 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z6940,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7195,(R u65 Z62 65)⟩,⟨Z970,(R Z4913 u78 78),Z970,Z970⟩,⟨(R u7 Z1993 7),(R Z5306 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z5770,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4200 u86 86) u93 93),Z7405,(R u71 Z322 71)⟩,⟨Z1183,(R Z5004 u78 78),Z1183,Z1183⟩,⟨Z2177,(R Z5400 u90 90),Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z5851,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4362,(R Z7609 u111 111),(R u76 Z526 76)⟩,⟨Z1572,(R Z5078 u90 90),Z1572,Z1572⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5508,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4584,Z7833,(R (R Z784 u12 12) u32 32)⟩,⟨Z1787,Z5180,Z1787,Z1787⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5688 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z6981,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4064 u78 78),Z7241,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1006 116),(R (R Z4933 u78 78) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2041,(R (R Z5330 u90 90) u93 93),Z2041,Z2041⟩,⟨Z2854,Z5786,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4259 u90 90) u93 93),Z7490,(R u7 Z339 7)⟩,⟨(R Z1231 u86 86),(R Z5020 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2210,(R Z5428 u93 93),Z2210,Z2210⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6717,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4414 u93 93),Z7637,(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5097,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2407,(R Z5552 u93 93),Z2407,Z2407⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),Z4628,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5210 u86 86) u100 100),Z1825,Z1825⟩,⟨(R u116 Z2640 116),(R Z5706 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,Z7033,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7069,(R u1 Z15 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4675,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1911,(R Z5263 u86 86),Z1911,Z1911⟩,⟨(R u116 Z2697 116),Z5735,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4118 u78 78),Z7293,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4956 u78 78),Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R Z5370 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5815,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4315 u93 93),Z7541,(R u1 Z396 1)⟩,⟨Z1381,(R Z5043 u78 78),Z1381,Z1381⟩,⟨Z2248,Z5470,Z2248,Z2248⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨(R u46 Z659 46),(R Z4508 u100 100),Z7713,(R u46 Z659 46)⟩,⟨Z1720,Z5141,Z1720,Z1720⟩,⟨(R u46 Z2469 46),(R Z5657 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3566,Z6920,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z7112,(R u65 Z32 65)⟩,⟨Z947,Z4715,Z947,Z947⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5287 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5757,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4170,Z7347,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z4978 u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5387 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z5839,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4342,Z7581,(R Z464 u12 12)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R Z5062 u86 86),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R u76 Z2281 76),Z5492,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4561,(R Z7795 u111 111),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),Z5163,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2522 57),(R Z5674 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z6947,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7209,(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R Z4918 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),(R (R Z5315 u90 90) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,Z5774,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z327 71),(R Z4220 u86 86),Z7438,(R u71 Z327 71)⟩,⟨Z1198,(R Z5008 u78 78),Z1198,Z1198⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5406 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3045 121),Z5856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z545,Z4368,(R Z7615 u111 111),Z545⟩,⟨Z1579,(R Z5083 u90 90),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5525 u93 93) u100 100),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3446,Z6864,Z3446,Z3446⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z4594,Z7845,(R u96 (R u76 Z801 76) 96)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5694 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3666,Z7003,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u78 78),Z7261,Z141⟩,⟨(R u116 Z1015 116),(R (R Z4937 u78 78) u90 90),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2049,(R (R Z5337 u90 90) u93 93),Z2049,Z2049⟩,⟨Z2860,Z5790,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u90 90),Z7495,(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z5027 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5445 u100 100),Z2219,Z2219⟩,⟨Z3231,Z6733,Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4420 u93 93),Z7659,Z599⟩,⟨(R u1 Z1672 1),(R Z5106 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,(R Z5563 u93 93),Z2413,Z2413⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5217 u86 86),Z1833,Z1833⟩,⟨(R u116 Z2645 116),Z5712,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3754,Z7041,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,Z7076,(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4684,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1922,(R Z5270 u86 86),Z1922,Z1922⟩,⟨(R u116 Z2705 116),Z5740,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z247,(R Z4127 u90 90),Z7300,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4960 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),(R Z5374 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z2910 116),Z5819,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4323 u100 100),Z7547,(R u65 Z421 65)⟩,⟨Z1387,(R Z5047 u78 78),Z1387,Z1387⟩,⟨Z2256,Z5475,Z2256,Z2256⟩,⟨Z3352,Z6801,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z670 46),Z4520,Z7722,(R u46 Z670 46)⟩,⟨Z1729,Z5147,Z1729,Z1729⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5662 u100 100),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3582,Z6927,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,Z7147,(R u1 Z36 1)⟩,⟨Z954,Z4732,Z954,Z954⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5295 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2758,Z5761,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z4179,(R Z7380 u111 111),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z4995 u78 78) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2143 46),(R Z5391 u90 90),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5843,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4347,Z7587,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5068 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z5496,Z2295,Z2295⟩,⟨Z3412,Z6834,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z4566,Z7808,(R u71 Z745 71)⟩,⟨Z1765,Z5168,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z5678 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z6955,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3927 u100 100),Z7221,(R u65 Z70 65)⟩,⟨Z982,(R (R Z4922 u78 78) u86 86),Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z5319 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z5778,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u86 86),Z7468,(R u71 Z331 71)⟩,⟨(R Z1207 u32 32),(R Z5012 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,(R Z5413 u90 90),Z2194,Z2194⟩,⟨(R u121 Z3055 121),Z5866,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4392 u93 93),(R Z7620 u111 111),(R u76 Z577 76)⟩,⟨(R u96 Z1588 96),(R Z5088 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5540 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3471,Z6869,Z3471,Z3471⟩⟩,⟨⟨Z811,Z4603,Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R (R Z5196 u86 86) u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2602 116),(R Z5698 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,Z7012,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R Z4093 u78 78),Z7266,Z164⟩,⟨Z1027,(R (R Z4942 u78 78) u90 90),Z1027,Z1027⟩,⟨Z2055,(R (R Z5354 u90 90) u100 100),Z2055,Z2055⟩,⟨Z2865,Z5796,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),Z7505,(R u71 Z363 71)⟩,⟨(R u28 Z1290 28),(R Z5031 u78 78),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2235,(R Z5451 u100 100),Z2235,Z2235⟩,⟨Z3255,Z6751,Z3255,Z3255⟩⟩,⟨⟨Z615,(R Z4478 u100 100),Z7673,Z615⟩,⟨(R u65 Z1692 65),(R Z5128 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,(R Z5570 u93 93),Z2420,Z2420⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩,⟨⟨Z873,Z4650,Z873,Z873⟩,⟨(R Z1844 u52 52),(R Z5221 u86 86),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),Z5716,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3763,Z7047,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,Z7083,(R u65 Z23 65)⟩,⟨Z926,Z4695,Z926,Z926⟩,⟨Z1928,(R Z5274 u86 86),Z1928,Z1928⟩,⟨(R u116 (R Z2715 u100 100) 116),Z5746,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨Z270,(R Z4142 u100 100),Z7307,Z270⟩,⟨(R u7 Z1137 7),(R Z4964 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z5378 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z5823,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4331,Z7552,(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),(R Z5051 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2267 u12 12),Z5480,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3359,Z6809,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4532,Z7778,(R u7 Z713 7)⟩,⟨Z1744,Z5151,Z1744,Z1744⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5666 u100 100),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3589,Z6933,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7173,(R u1 Z40 1)⟩,⟨Z966,(R (R Z4907 u78 78) u93 93),Z966,Z966⟩,⟨(R u7 Z1986 7),(R Z5301 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5766,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4188,Z7387,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5000 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u58 58),(R Z5396 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),Z5847,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4354,Z7604,(R Z518 u12 12)⟩,⟨(R Z1473 u61 61),(R Z5073 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2321 u61 61),Z5502,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z6851,Z3424,Z3424⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4576,Z7823,(R (R Z779 u12 12) u32 32)⟩,⟨Z1776,Z5175,Z1776,Z1776⟩,⟨(R u121 Z2550 121),(R Z5683 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z6966,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4058 u78 78) u90 90),Z7226,(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R (R Z4927 u78 78) u86 86),Z999,Z999⟩,⟨Z2032,(R Z5324 u90 90),Z2032,Z2032⟩,⟨Z2850,Z5782,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z335 7),(R Z4252 u86 86),(R Z7476 u111 111),(R u7 Z335 7)⟩,⟨(R u96 Z1225 96),(R Z5016 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2202,(R Z5421 u93 93),Z2202,Z2202⟩,⟨(R u121 Z3059 121),Z5872,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4403 u93 93),(R Z7627 u111 111),(R u76 Z585 76)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5093,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5547 u93 93),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3491,(R Z6878 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),Z4618,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5202 u86 86) u90 90),Z1819,Z1819⟩,⟨(R Z2634 u52 52),(R Z5702 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z7023,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4103 u78 78),Z7273,(R u76 Z181 76)⟩,⟨Z1047,(R (R Z4947 u78 78) u90 90),Z1047,Z1047⟩,⟨Z2070,(R (R Z5358 u90 90) u100 100),Z2070,Z2070⟩,⟨Z2872,Z5801,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z367 71),(R Z4295 u90 90),Z7515,(R u71 Z367 71)⟩,⟨(R u28 Z1343 28),(R Z5035 u78 78),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,Z5457,Z2239,Z2239⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6759,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4490 u100 100),Z7681,(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1700 65),(R Z5132 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2426,(R Z5578 u93 93),Z2426,Z2426⟩,⟨Z3531,(R Z6898 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z882,Z4658,Z882,Z882⟩,⟨Z1894,(R (R Z5249 u86 86) u100 100),Z1894,Z1894⟩,⟨Z2656,Z5722,Z2656,Z2656⟩,⟨Z3780,Z7056,Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35680 ok35680)
