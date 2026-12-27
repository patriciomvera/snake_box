import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s17965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117019159478976556) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 828752497295687716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1531270608053633044) (lf 3178785)) (node (node (lf 1269899) (lf 9150593976835685220424) (lf 1269899) (lf 1269899)) (lf 1107989974287171734) (lf 105785658228184424395685918) (lf 3490133)) (node (node (lf 3557007381) (lf 1053967664647323748) (lf 3557007381) (lf 3557007381)) (lf 125908377247941) (lf 135805189808295) (lf 136348770959412)) (node (node (lf 10671579287) (lf 8191020978444014092300) (lf 10671579287) (lf 10671579287)) (lf 114912724082885) (lf 2023543) (lf 1117021358502264860))) (node (node (node (lf 1335431) (lf 1117010363385823284) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 122609976631495) (lf 3260715)) (node (node (lf 647185) (lf 1117004865827897420) (lf 647185) (lf 647185)) (lf 11732696719070832476190) (lf 53332690018385) (lf 3506533)) (node (node (lf 2214780937) (lf 5682263782215928414216) (lf 2214780937) (lf 2214780937)) (lf 127008023060679) (lf 131407411962059) (lf 1117010364392734806)) (node (node (lf 2885984291) (lf 8781442889593360089100) (lf 2885984291) (lf 2885984291)) (lf 7449862223) (lf 1693419988264353848) (lf 1008916274136809512))) (node (node (node (lf 9463472261) (lf 1117004865827602490) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 66526426882121) (lf 3506485)) (node (node (lf 1140957193) (lf 1144030862041284692) (lf 1140957193) (lf 1140957193)) (lf 1450145) (lf 15369789635) (lf 3482023)) (node (node (lf 10330573028833030733832) (lf 693629115311538184) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 48933166948361) (lf 110621361574202983892762670) (lf 136348770959472)) (node (node (lf 55528894341157) (lf 738671708655091732) (lf 55528894341157) (lf 55528894341157)) (lf 101553901350691461298454544) (lf 991345) (lf 123152819290152))) (node (node (node (lf 1368199) (lf 139646433361978) (lf 1368199) (lf 1368199)) (lf 12819308723) (lf 1558295504352788506) (lf 3293511)) (node (node (lf 11879587985) (lf 1026940569324912730) (lf 11879587985) (lf 11879587985)) (lf 8338874188302428700867) (lf 61029808136231) (lf 9328492572)) (node (node (lf 1279038238836817932) (lf 828737104132898824) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 99740291233317385855918090) (lf 7583965233) (lf 109958679560220)) (node (node (lf 26940786663461) (lf 8781415873493153955862) (lf 26940786663461) (lf 26940786663461)) (lf 6107619411) (lf 3162383) (lf 109958679560236)))) (node (node (node (node (lf 155659) (lf 1144050653250650156) (lf 155659) (lf 155659)) (node (lf 128654337392778) (lf 8781650068370359042084) (lf 128654337392778) (lf 128654337392778)) (lf 14295908500) (lf 3309861)) (node (node (lf 42333143965709) (lf 1053952271484534856) (lf 42333143965709) (lf 42333143965709)) (lf 66524279119913) (lf 140202833862871) (lf 3391835)) (node (node (lf 10000416900) (lf 9150639029324633423974) (lf 10000416900) (lf 10000416900)) (lf 7822338331541218279556) (lf 136354878750920) (lf 136348502523962)) (node (node (lf 14966579351) (lf 6789095450437302304780) (lf 14966579351) (lf 14966579351)) (lf 112713499443340) (lf 8523800679) (lf 123151745122344))) (node (node (node (lf 1597579) (lf 1117015860944044084) (lf 1597579) (lf 1597579)) (lf 7449468971) (lf 122609976533143) (lf 3457325)) (node (node (lf 1187975) (lf 8265105231896812109908) (lf 1187975) (lf 1187975)) (lf 17114325167) (lf 123710025113761) (lf 3359083)) (node (node (lf 5972877321) (lf 6493920521460625080328) (lf 5972877321) (lf 5972877321)) (lf 8486466154191170060422) (lf 130857656139946) (lf 123154362925152)) (node (node (lf 12013838499) (lf 8781650055176219508748) (lf 12013838499) (lf 12013838499)) (lf 16040730831) (lf 69826438225983) (lf 954875276826345512))) (node (node (node (lf 10000375941) (lf 117655261069370) (lf 10000375941) (lf 10000375941)) (lf 11215841098488869093392) (lf 6510288981) (lf 3506491)) (node (node (lf 3288473609) (lf 9150593984532266614870) (lf 3288473609) (lf 3288473609)) (lf 4765294659) (lf 15772442787) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 6493992579054663139336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 110514274869385) (lf 140203773485263) (lf 1144050653854679160)) (node (node (lf 125355399856260) (lf 792714904183635988) (lf 125355399856260) (lf 125355399856260)) (lf 123709085556937) (lf 3187075) (lf 1117021358502264872))) (node (node (node (lf 79791760605864921497911300) (lf 8265096218100487585864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819308695) (lf 122060489244874) (lf 3244363)) (node (node (lf 1204243) (lf 1144034160576168026) (lf 1204243) (lf 1204243)) (lf 97926681115941660810297348) (lf 15504007335) (lf 9329049628)) (node (node (lf 4228128799) (lf 5903624713299868942348) (lf 4228128799) (lf 4228128799)) (lf 129207314784459) (lf 974899) (lf 981901273039798300)) (node (node (lf 26940786663433) (lf 855766398478565398) (lf 26940786663433) (lf 26940786663433)) (lf 14698586323) (lf 3293455) (lf 1008922871206674476)))) (node (node (node (node (lf 548899) (lf 1117002666804314164) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 792726998811541546) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 1144024264971518024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 34638576115755) (lf 140202699612367) (lf 3539291)) (node (node (lf 10256777031044682629126) (lf 1144042956669190250) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1630279) (lf 16644866248) (lf 1117004865827602443)) (node (node (lf 6509830173) (lf 720652912099065868) (lf 6509830173) (lf 6509830173)) (lf 5436465223) (lf 2040055) (lf 7516618792))) (node (node (node (lf 7158066364012550996100) (lf 1117019159478976564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702699) (lf 999917328870719638) (lf 3211569)) (node (node (lf 1302667) (lf 9150548947436481200212) (lf 1302667) (lf 1302667)) (lf 1564857) (lf 123709957996704) (lf 3539307)) (node (node (lf 3825377289) (lf 5903633718300100444168) (lf 3825377289) (lf 3825377289)) (lf 44535120453701) (lf 1957999) (lf 1117015862219309152)) (node (node (lf 15235080355) (lf 6272586620770541846548) (lf 15235080355) (lf 15235080355)) (lf 14966972615) (lf 140204243271902) (lf 1053958868151468072))) (node (node (node (lf 13221666949) (lf 123152819290170) (lf 13221666949) (lf 13221666949)) (lf 1466419) (lf 6510288969) (lf 3350935)) (node (node (lf 5436219409) (lf 9150621006130030886998) (lf 5436219409) (lf 5436219409)) (lf 13624713411) (lf 1603336999258325028) (lf 3506553)) (node (node (lf 981871590588432522) (lf 738665111585325064) (lf 981871590588432522) (lf 981871590588432522)) (lf 114912455598217) (lf 1144045712696983758) (lf 109955994976284)) (node (node (lf 1368103) (lf 891794095985967124) (lf 1368103) (lf 1368103)) (lf 1008921229322191048) (lf 3350935) (lf 116553870114860))) (node (node (node (lf 109960357789828) (lf 8265105225299742343240) (lf 109960357789828) (lf 109960357789828)) (lf 12013854871) (lf 999919527894007962) (lf 3178833)) (node (node (lf 12013707411) (lf 1035951067114553440) (lf 12013707411) (lf 12013707411)) (lf 125907840311491) (lf 16577781959) (lf 136347495235595)) (node (node (lf 6375596059) (lf 6493920523659648335884) (lf 6375596059) (lf 6375596059)) (lf 8634058123378647646346) (lf 1666396739890462770) (lf 117655261069340)) (node (node (lf 10920724719606218129416) (lf 738678305724858400) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14430134467) (lf 3522841) (lf 117655261069356)))) (node (node (node (node (lf 1204357) (lf 116555749425204) (lf 1204357) (lf 1204357)) (lf 1351106279510409228) (lf 52232641470535) (lf 3457321)) (node (node (lf 918813498284261508) (lf 9150548943038434689100) (lf 918813498284261508) (lf 918813498284261508)) (lf 1414162721943142426) (lf 8265145767599913156766) (lf 3514795)) (node (node (lf 2214780949) (lf 6051162634893771505672) (lf 2214780949) (lf 2214780949)) (lf 98531217821732469624815622) (lf 1630363545429098570) (lf 1117009263874179083)) (node (node (lf 15100813457) (lf 8781388846397831544844) (lf 15100813457) (lf 15100813457)) (lf 6375989323) (lf 16577781975) (lf 7516667944))) (node (node (node (lf 4630585349) (lf 139646433361972) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 48934106603593) (lf 3375413)) (node (node (lf 1695903) (lf 9150611997831264501844) (lf 1695903) (lf 1695903)) (lf 12819308705) (lf 7181475939) (lf 3285391)) (node (node (lf 5972959241) (lf 6493929528659879837704) (lf 5972959241) (lf 5972959241)) (lf 44535120453641) (lf 69826572574767) (lf 128652189499498)) (node (node (lf 1351717) (lf 6789122476433113088020) (lf 1351717) (lf 1351717)) (lf 62127843418185) (lf 1148553160883421374) (lf 117655261069352))) (node (node (node (lf 319495) (lf 1144039658134208570) (lf 319495) (lf 319495)) (lf 1387139475112869924) (lf 52232909840411) (lf 3162439)) (node (node (lf 14026940557) (lf 1144031961552912470) (lf 14026940557) (lf 14026940557)) (lf 14161600707) (lf 125909316706469) (lf 3416479)) (node (node (lf 18143888236557) (lf 6789167505832317108232) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 1144045712428351662) (lf 7516618780)) (node (node (lf 10847144907794593103878) (lf 6051252714582900473878) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1008921229187940496) (lf 3293449) (lf 7516667948))) (node (node (node (lf 221195) (lf 981894677446475848) (lf 221195) (lf 221195)) (lf 855785096216887446) (lf 69825364451415) (lf 3375445)) (node (node (lf 14161207443) (lf 1117015860944175200) (lf 14161207443) (lf 14161207443)) (lf 112713432342661) (lf 131407143526567) (lf 7516618763)) (node (node (lf 10805829787) (lf 7305577262904345001996) (lf 10805829787) (lf 10805829787)) (lf 44535388921869) (lf 1859795) (lf 1117015860944044060)) (node (node (lf 58827831894059) (lf 765702102512386084) (lf 58827831894059) (lf 58827831894059)) (lf 8043744303020015894674) (lf 3440925) (lf 123152819290156))))) (node (node (node (node (node (lf 90117) (lf 1117021358502264876) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 8781532974780047196196) (lf 95668988559498) (lf 95668988559498)) (lf 1531272257522401300) (lf 3211553)) (node (node (lf 1400971) (lf 1026930673720262728) (lf 1400971) (lf 1400971)) (lf 1107989973884518550) (lf 105785658223678075989245982) (lf 3539285)) (node (node (lf 5704491029) (lf 1117018059967430756) (lf 5704491029) (lf 5704491029)) (lf 117111747289221) (lf 9076870067985174806694) (lf 128652189450298)) (node (node (lf 12819095707) (lf 8781316788803793485836) (lf 12819095707) (lf 12819095707)) (lf 114362968260804) (lf 8523817079) (lf 136347495825436))) (node (node (node (lf 1597575) (lf 119854284357684) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 122609976631447) (lf 3309867)) (node (node (lf 385055) (lf 1144026463994773580) (lf 385055) (lf 385055)) (lf 1564847) (lf 6510338129) (lf 3539301)) (node (node (lf 3825475607) (lf 5903624711100845686792) (lf 3825475607) (lf 3825475607)) (lf 127008023044291) (lf 131407411962027) (lf 119854284357643)) (node (node (lf 2886000675) (lf 8781532961585907662860) (lf 2886000675) (lf 2886000675)) (lf 14027448523) (lf 16712122552) (lf 109958679560232))) (node (node (node (lf 10000343173) (lf 963886874261880890) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 5973401673) (lf 3522869)) (node (node (lf 2214731789) (lf 9372062998708729348180) (lf 2214731789) (lf 2214731789)) (lf 12416589985) (lf 15772475619) (lf 3391859)) (node (node (lf 1269787) (lf 6051252706886319079432) (lf 1269787) (lf 1269787)) (lf 48933703852041) (lf 140203773485287) (lf 139647037456496)) (node (node (lf 88255274378863047984037892) (lf 6494001592850987663380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912858317001) (lf 991329) (lf 1117015860944044072))) (node (node (node (lf 1630343) (lf 1144050653250650170) (lf 1630343) (lf 1630343)) (lf 12416606375) (lf 122610245066955) (lf 3342663)) (node (node (lf 14027071633) (lf 9150621008329054142554) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 13208400242012121219110) (lf 117657073008668)) (node (node (lf 1279039888305586188) (lf 855758701897170952) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 99740291233317385788735498) (lf 1657386792661942320) (lf 1117002666804314140)) (node (node (lf 31338833174565) (lf 7305703369191469744150) (lf 31338833174565) (lf 31338833174565)) (lf 6107586627) (lf 3211535) (lf 1117002666804314156)))) (node (node (node (node (lf 286731) (lf 7516667956) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 6789194543922755797030) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 3162407)) (node (node (lf 42333143932933) (lf 9150639012831959007304) (lf 42333143932933) (lf 42333143932933)) (lf 8120639541) (lf 140202833862863) (lf 3440987)) (node (node (lf 14228299922) (lf 1117019159479058534) (lf 14228299922) (lf 14228299922)) (lf 8412634141899923931268) (lf 16644882660) (lf 136347495383051)) (node (node (lf 14966841503) (lf 693631314334793740) (lf 14966841503) (lf 14966841503)) (lf 114362968211596) (lf 8523800663) (lf 7516553256))) (node (node (node (lf 1335443) (lf 125351842578484) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 135804653068439) (lf 3506477)) (node (node (lf 1302673) (lf 8486466160781729382484) (lf 1302673) (lf 1302673)) (lf 17114325151) (lf 15101313232) (lf 3441003)) (node (node (lf 5973155863) (lf 6789068426640514777096) (lf 5973155863) (lf 5973155863)) (lf 8486466157489772093574) (lf 130857655943338) (lf 123152819290123)) (node (node (lf 15235063971) (lf 5903633724897170210836) (lf 15235063971) (lf 15235063971)) (lf 13893198023) (lf 140204310388959) (lf 1117004865827602472))) (node (node (node (lf 11074117765) (lf 1117010363385823290) (lf 11074117765) (lf 11074117765)) (lf 91882494582086001678942224) (lf 66526426865737) (lf 3244351)) (node (node (lf 5435957257) (lf 1026938370301657174) (lf 5435957257) (lf 5435957257)) (lf 5033730115) (lf 1876069) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 6789140484234552836104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14027399367) (lf 140203773485231) (lf 7516520476)) (node (node (lf 125355399856260) (lf 828743701202665492) (lf 125355399856260) (lf 125355399856260)) (lf 114912724066449) (lf 3195139) (lf 136347495825448))) (node (node (node (lf 79174032212100) (lf 954873079682203720) (lf 79174032212100) (lf 79174032212100)) (lf 12416508055) (lf 122060489244826) (lf 3260747)) (node (node (lf 1812127763) (lf 9372063002007264231514) (lf 1812127763) (lf 1812127763)) (lf 117111478853827) (lf 16577847527) (lf 136347495137291)) (node (node (lf 6375612447) (lf 6051198665889813790732) (lf 6375612447) (lf 6375612447)) (lf 129207314768067) (lf 811091) (lf 116555749425180)) (node (node (lf 31338833174537) (lf 6272613645666841002010) (lf 31338833174537) (lf 31338833174537)) (lf 14295916739) (lf 3326223) (lf 116555749425196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112157702848564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 828759094365454384) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 52232775721031) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 9372062992111659581512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 34638576050203) (lf 140202699612319) (lf 3277151)) (node (node (lf 14429642899) (lf 9372063010803357253738) (lf 14429642899) (lf 14429642899)) (lf 56630687899719) (lf 1925227) (lf 116557293158484)) (node (node (lf 53328528777233) (lf 6789140486433576091660) (lf 53328528777233) (lf 53328528777233)) (lf 6376005711) (lf 17114783975) (lf 136347495333928))) (node (node (node (lf 1089541) (lf 128650377510964) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1108007568553951382) (lf 3244337)) (node (node (lf 1433739) (lf 1008922872280514644) (lf 1433739) (lf 1433739)) (lf 1564849) (lf 15101198496) (lf 3162479)) (node (node (lf 5972860937) (lf 6051207670890045292552) (lf 5972860937) (lf 5972860937)) (lf 48933166964805) (lf 62129856929895) (lf 125351842578443)) (node (node (lf 12013887651) (lf 6789095454835348815892) (lf 12013887651) (lf 12013887651)) (lf 16040714439) (lf 140204243271870) (lf 116555749425192))) (node (node (node (lf 13221798021) (lf 1117015860944044090) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 8120967257) (lf 3547567)) (node (node (lf 9731940489) (lf 1053959968065929302) (lf 9731940489) (lf 9731940489)) (lf 14161584323) (lf 195719848296484) (lf 3539321)) (node (node (lf 119857371897994) (lf 6789149491433807593480) (lf 119857371897994) (lf 119857371897994)) (lf 13490495625) (lf 1144045712696983726) (lf 116553870049308)) (node (node (lf 10846892702916925472774) (lf 7674755343157132083220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8265082710607389065360) (lf 3482023) (lf 7516618796))) (node (node (node (lf 109960827576454) (lf 963880278936961096) (lf 109960827576454) (lf 109960827576454)) (lf 12819161239) (lf 1826911) (lf 3211601)) (node (node (lf 14161191059) (lf 9150621011627589025888) (lf 14161191059) (lf 14161191059)) (lf 125908377182403) (lf 16577781927) (lf 9329049644)) (node (node (lf 4228112407) (lf 6789068428839538032652) (lf 4228112407) (lf 4228112407)) (lf 8634058124478159274122) (lf 2023651) (lf 1117010363385823260)) (node (node (lf 1400875) (lf 828750298272432160) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3195163) (lf 1117010363385823276)))) (node (node (node (node (lf 1335429) (lf 1117009263874179124) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 65427317907527) (lf 3162411)) (node (node (lf 112159850864778) (lf 9150593979034708475980) (lf 112159850864778) (lf 112159850864778)) (lf 1564735) (lf 9371954918371161129118) (lf 3375461)) (node (node (lf 1543675913) (lf 6272523563778688778248) (lf 1543675913) (lf 1543675913)) (lf 98531217821735768226848774) (lf 1630363545429098538) (lf 1117009265149542484)) (node (node (lf 123156108132496) (lf 7453250294686092181516) (lf 123156108132496) (lf 123156108132496)) (lf 7449731147) (lf 2023655) (lf 136347495383080))) (node (node (node (lf 2483134469) (lf 1144050653250650164) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 66526426882133) (lf 3391797)) (node (node (lf 1695919) (lf 9150621005030519259220) (lf 1695919) (lf 1695919)) (lf 12819243169) (lf 7181492323) (lf 3309935)) (node (node (lf 5973155873) (lf 6789077433839769534472) (lf 5973155873) (lf 5973155873)) (lf 48933166964745) (lf 69826438324327) (lf 1117021358502264843)) (node (node (lf 29140078370853) (lf 720657310145576980) (lf 29140078370853) (lf 29140078370853)) (lf 101553310987325458780586000) (lf 1040505) (lf 1053962166686400552))) (node (node (node (lf 581639) (lf 1117019159478976570) (lf 581639) (lf 581639)) (lf 1387139475112869908) (lf 1558297154224275530) (lf 3211591)) (node (node (lf 10805715081) (lf 9372062999808240975958) (lf 10805715081) (lf 10805715081)) (lf 15235342531) (lf 15369543845) (lf 3383707)) (node (node (lf 15944730714125) (lf 6789194527430081380360) (lf 15944730714125) (lf 15944730714125)) (lf 58829979623499) (lf 9372022478413690945710) (lf 136347495333916)) (node (node (lf 11745419427) (lf 720658409657204758) (lf 11745419427) (lf 11745419427)) (lf 1728595) (lf 3326217) (lf 136347495383084))) (node (node (node (lf 352267) (lf 9150566955237920948296) (lf 352267) (lf 352267)) (lf 1107989974287270054) (lf 69825364451359) (lf 3391829)) (node (node (lf 14161240211) (lf 1144037459111051360) (lf 14161240211) (lf 14161240211)) (lf 125908377215173) (lf 127008828350631) (lf 9329049652)) (node (node (lf 10805829783) (lf 7453151215494289850380) (lf 10805829783) (lf 10805829783)) (lf 42336231399437) (lf 1859763) (lf 125351842578460)) (node (node (lf 58827831861283) (lf 6789194542823244169252) (lf 58827831861283) (lf 58827831861283)) (lf 1744981) (lf 3473693) (lf 1117015860944044076))))) (node (node (node (node (node (lf 286725) (lf 136347495825452) (lf 286725) (lf 286725)) (node (lf 1053937981793255562) (lf 8781541981979301953572) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 117112149942421) (lf 3277089)) (node (node (lf 1663115) (lf 8634112164368642523208) (lf 1663115) (lf 1663115)) (lf 1515577) (lf 123710025195735) (lf 3359063)) (node (node (lf 5704687637) (lf 1144039658134306916) (lf 5704687637) (lf 5704687637)) (lf 125907840311429) (lf 15504023753) (lf 7516667915)) (node (node (lf 14966579355) (lf 8781325796003048243212) (lf 14966579355) (lf 14966579355)) (lf 936861435992506508) (lf 8121147495) (lf 139646433361948))) (node (node (node (lf 1204363) (lf 1117012562409111604) (lf 1204363) (lf 1204363)) (lf 3154468903) (lf 118211661586583) (lf 3375405)) (node (node (lf 81605370723245044590002182) (lf 9372062994310682837068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1564831) (lf 53332689952801) (lf 3408231)) (node (node (lf 5972959255) (lf 6051198663690790535176) (lf 5972959255) (lf 5972959255)) (lf 7896134315035445444742) (lf 131407411765419) (lf 119856096477274)) (node (node (lf 11208532131) (lf 7674737324360576057356) (lf 11208532131) (lf 11208532131)) (lf 14027448519) (lf 2089087) (lf 1117002666804314152))) (node (node (node (lf 11074084997) (lf 116555749425210) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 8120901719) (lf 3359035)) (node (node (lf 3288473613) (lf 981902374027870294) (lf 3288473613) (lf 3288473613)) (lf 104465954111648) (lf 15504007331) (lf 3252619)) (node (node (lf 50031738724379) (lf 720650713075810312) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 131407411994831) (lf 139646433361931)) (node (node (lf 11074289796) (lf 747678907909849108) (lf 11074289796) (lf 11074289796)) (lf 123709085573325) (lf 925793) (lf 1117018059967332392))) (node (node (node (lf 2751602697) (lf 9150503904843137646664) (lf 2751602697) (lf 2751602697)) (lf 12416606359) (lf 122610245066907) (lf 3162443)) (node (node (lf 14027202705) (lf 9150639022727563657306) (lf 14027202705) (lf 14027202705)) (lf 55531042086981) (lf 16040911075) (lf 9060614172)) (node (node (lf 2214846491) (lf 5534689831825006821388) (lf 2214846491) (lf 2214846491)) (lf 129206509478091) (lf 974947) (lf 1117004865827602460)) (node (node (lf 22542605918217) (lf 792716003695263766) (lf 22542605918217) (lf 22542605918217)) (lf 6107586579) (lf 3244303) (lf 1117004865827602476)))) (node (node (node (node (lf 548875) (lf 136347495383092) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 792724799788285990) (lf 26941055131661) (lf 26941055131661)) (lf 117112082825364) (lf 3211559)) (node (node (lf 42334217805837) (lf 9371999941716876279880) (lf 42334217805837) (lf 42334217805837)) (lf 8120639529) (lf 140202833862815) (lf 3473755)) (node (node (lf 116558232961156) (lf 9372063008604333998182) (lf 116558232961156) (lf 116558232961156)) (lf 8412670170696942895236) (lf 15436906696) (lf 1008916277022687304)) (node (node (lf 8191210140627843104918) (lf 6272613637970259607564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1695823) (lf 7986798679) (lf 136347495268392))) (node (node (node (lf 1597587) (lf 1117018059967332404) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 135804116066455) (lf 3522861)) (node (node (lf 1433745) (lf 8634040113371674230868) (lf 1433745) (lf 1433745)) (lf 17114325167) (lf 15101313184) (lf 3457387)) (node (node (lf 2214764553) (lf 666607517547266056) (lf 2214764553) (lf 2214764553)) (lf 8486466157489704943750) (lf 129207784521898) (lf 123154631360608)) (node (node (lf 11476983971) (lf 6789077440436839301140) (lf 11476983971) (lf 11476983971)) (lf 14966972619) (lf 140204310388927) (lf 963886874261880872))) (node (node (node (lf 13221601413) (lf 119854284357690) (lf 13221601413) (lf 13221601413)) (lf 11216124826914795094032) (lf 5973385289) (lf 3277119)) (node (node (lf 3288604689) (lf 9150611998930776129622) (lf 3288604689) (lf 3288604689)) (lf 5033746499) (lf 195719848542276) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 7305649318299359805448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13490512009) (lf 140203773452495) (lf 136347495235612)) (node (node (lf 125355399856260) (lf 855765298966937620) (lf 125355399856260) (lf 125355399856260)) (lf 123709085556881) (lf 3252619) (lf 139646433361960))) (node (node (node (lf 900799099506311300) (lf 9150539933640156676168) (lf 900799099506311300) (lf 900799099506311300)) (lf 16577405079) (lf 122060489179290) (lf 3342667)) (node (node (lf 10134659219) (lf 1026943867859796064) (lf 10134659219) (lf 10134659219)) (lf 125907571876035) (lf 16040911047) (lf 109960491499560)) (node (node (lf 2080595991) (lf 6124985642184786214924) (lf 2080595991) (lf 2080595991)) (lf 8043708269824413548682) (lf 811059) (lf 1117009263874179100)) (node (node (lf 26940786647049) (lf 6789122479731647971354) (lf 26940786647049) (lf 26940786647049)) (lf 14295916691) (lf 3227927) (lf 1117009263874179116)))) (node (node (node (node (lf 1106053) (lf 1117004865827602484) (lf 1106053) (lf 1106053)) (lf 1351106279510458380) (lf 52232775720983) (lf 3326247)) (node (node (lf 112709673787525) (lf 7896161338824648720460) (lf 112709673787525) (lf 112709673787525)) (lf 1414164371814629418) (lf 140202699579599) (lf 3318163)) (node (node (lf 14429708439) (lf 1144050653250650224) (lf 14429708439) (lf 14429708439)) (lf 98530627489893313900199942) (lf 61030076604459) (lf 116555749425163)) (node (node (lf 10625756950164884652048) (lf 7010501415318493364236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7449747535) (lf 17114783959) (lf 139646432870440))) (node (node (node (lf 872488965) (lf 1117021358502264884) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 1108003719927611542) (lf 3309873)) (node (node (lf 1695883) (lf 9150593983432754987092) (lf 1695883) (lf 1695883)) (lf 1564833) (lf 1859683) (lf 3244399)) (node (node (lf 5973155861) (lf 6124994647185017716744) (lf 5973155861) (lf 5973155861)) (lf 40136939708425) (lf 69826572574827) (lf 1117018059967332363)) (node (node (lf 15235113123) (lf 693635712381304852) (lf 15235113123) (lf 15235113123)) (lf 16040845519) (lf 140204243140798) (lf 1144030862041055272))) (node (node (node (lf 73735) (lf 125351842578490) (lf 73735) (lf 73735)) (lf 1466531) (lf 8120901705) (lf 3178821)) (node (node (lf 10805715085) (lf 9150639020528540401750) (lf 10805715085) (lf 10805715085)) (lf 15235326147) (lf 15369789637) (lf 3187075)) (node (node (lf 981871590588432522) (lf 747672310840082440) (lf 981871590588432522) (lf 981871590588432522)) (lf 14027399305) (lf 1076488969238724782) (lf 7516553244)) (node (node (lf 88859811084653856798556166) (lf 936830092259754004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 941365585509941392) (lf 3178761) (lf 136347495333932))) (node (node (node (lf 109960827576452) (lf 9150548940839411433544) (lf 109960827576452) (lf 109960827576452)) (lf 16577454231) (lf 53332690034775) (lf 3244369)) (node (node (lf 10403111059) (lf 1053965465624068192) (lf 10403111059) (lf 10403111059)) (lf 117111747322053) (lf 15503777959) (lf 136347495268359)) (node (node (lf 6375596055) (lf 7010429357724455305228) (lf 6375596055) (lf 6375596055)) (lf 1679437) (lf 2023635) (lf 119854284357660)) (node (node (lf 58826892337187) (lf 6789149506826970382372) (lf 58826892337187) (lf 58826892337187)) (lf 14698569923) (lf 3277083) (lf 119854284357676)))) (node (node (node (node (lf 1597573) (lf 1144030862041055284) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 52232641372183) (lf 3195179)) (node (node (lf 112159649513604) (lf 1026932872743518284) (lf 112159649513604) (lf 112159649513604)) (lf 1432179320012783646) (lf 9371950412022486253726) (lf 3391845)) (node (node (lf 3825393685) (lf 6493884492663606050824) (lf 3825393685) (lf 3825393685)) (lf 98531217821735768159698950) (lf 1630363545428901930) (lf 1008923970718318603)) (node (node (lf 1335331) (lf 765688908372852748) (lf 1335331) (lf 1335331)) (lf 6375989319) (lf 2023639) (lf 954873077803057192))) (node (node (node (lf 4630618117) (lf 109958679560250) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 5973401685) (lf 3424565)) (node (node (lf 7600842271574581133446) (lf 9150639019429028773972) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1515697) (lf 15504023779) (lf 3342703)) (node (node (lf 5973155849) (lf 7010438362724686807048) (lf 5973155849) (lf 5973155849)) (lf 48933703852101) (lf 110620845065368920025317422) (lf 136348502524016)) (node (node (lf 55528357437477) (lf 6125057704176870785044) (lf 55528357437477) (lf 55528357437477)) (lf 101553901283135817486237712) (lf 1040497) (lf 119854284357672))) (node (node (node (lf 1122439) (lf 1117021358502264890) (lf 1122439) (lf 1122439)) (lf 1387137825643986964) (lf 1558297154224275482) (lf 3227975)) (node (node (lf 11879456905) (lf 1008926170815397978) (lf 11879456905) (lf 11879456905)) (lf 14161633475) (lf 125909249589412) (lf 9060024331)) (node (node (lf 18143888187405) (lf 792708307113869320) (lf 18143888187405) (lf 18143888187405)) (lf 99739700883462732043010058) (lf 7584210993) (lf 7516667932)) (node (node (lf 15503515811) (lf 738672808166719510) (lf 15503515811) (lf 15503515811)) (lf 5839167571) (lf 3195149) (lf 954873077803057196))) (node (node (node (lf 614411) (lf 8634085142770878251080) (lf 614411) (lf 614411)) (lf 1107989974287270038) (lf 105784551419033653416149022) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 9372063005305799114848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111478853765) (lf 135805726941383) (lf 136348502523956)) (node (node (lf 12819112095) (lf 7674512144379207122956) (lf 12819112095) (lf 12819112095)) (lf 44535388872717) (lf 1728691) (lf 1117018059967332380)) (node (node (lf 90067113590792198824411146) (lf 792723700276658212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1531272257522516036) (lf 3490077) (lf 125351842578476))))) (node (node (node (node (node (lf 548869) (lf 139646433361964) (lf 548869) (lf 548869)) (node (lf 128654538793098) (lf 1071946878650351652) (lf 128654538793098) (lf 128654538793098)) (lf 14295908548) (lf 3293473)) (node (node (lf 1155085) (lf 9371981927318366765128) (lf 1155085) (lf 1155085)) (lf 3825639465) (lf 140202833862875) (lf 3359067)) (node (node (lf 46732801187861) (lf 9372063007504822370404) (lf 46732801187861) (lf 46732801187861)) (lf 125908377182341) (lf 16711983305) (lf 9329049658)) (node (node (lf 12819095703) (lf 6272586616372495335436) (lf 12819095703) (lf 12819095703)) (lf 114362968260748) (lf 8121147479) (lf 1144050653250650140))) (node (node (node (lf 1335435) (lf 123152819290164) (lf 1335435) (lf 1335435)) (lf 4228243499) (lf 135804653068487) (lf 3440941)) (node (node (lf 1187979) (lf 8043744303011894837332) (lf 1187979) (lf 1187979)) (lf 2089151) (lf 53332287299617) (lf 3424615)) (node (node (lf 3825393673) (lf 6124985639985762959368) (lf 3825393673) (lf 3825393673)) (lf 8486430125394151096454) (lf 130857656139978) (lf 1117012563684425818)) (node (node (lf 11476967587) (lf 8781541968785162420236) (lf 11476967587) (lf 11476967587)) (lf 14966989007) (lf 8523604031) (lf 1144024264971190312))) (node (node (node (lf 13221568645) (lf 1117009263874179130) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 66526963769429) (lf 3473723)) (node (node (lf 2214731785) (lf 1008923971792142422) (lf 2214731785) (lf 2214731785)) (lf 1597507) (lf 15772442819) (lf 3375481)) (node (node (lf 50031738740763) (lf 6272631650169745866760) (lf 50031738740763) (lf 50031738740763)) (lf 13490512069) (lf 131407411994799) (lf 139647305891952)) (node (node (lf 15302172834) (lf 765693306419363860) (lf 15302172834) (lf 15302172834)) (lf 123709085573321) (lf 3162371) (lf 1117019159478976552))) (node (node (node (lf 4899282953) (lf 7896161336625625464904) (lf 4899282953) (lf 4899282953)) (lf 12819308711) (lf 122610245001371) (lf 3195211)) (node (node (lf 7674638256168252833928) (lf 1117012562409291866) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97926681079912863791333380) (lf 15504007367) (lf 7516422155)) (node (node (lf 2214846487) (lf 5682263784414951669772) (lf 2214846487) (lf 2214846487)) (lf 129206375243971) (lf 974931) (lf 963886874261880860)) (node (node (lf 31339370061863) (lf 828744800714293270) (lf 31339370061863) (lf 31339370061863)) (lf 14430150867) (lf 3260687) (lf 963886874261880876)))) (node (node (node (node (lf 286739) (lf 109958679560244) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 828753596807315494) (lf 24741897609229) (lf 24741897609229)) (lf 14295793812) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 1117002666804641864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 2039993) (lf 140202699612375) (lf 3490139)) (node (node (lf 14228299908) (lf 1117021358502314090) (lf 14228299908) (lf 14228299908)) (lf 8412670172895966150788) (lf 16644882632) (lf 112159515082828)) (node (node (lf 1318945) (lf 6789122472035066576908) (lf 1318945) (lf 1318945)) (lf 5436465227) (lf 17114800375) (lf 139646432804904))) (node (node (node (lf 1597603) (lf 126451354222644) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 1108007568553951430) (lf 3178801)) (node (node (lf 1695889) (lf 963886876006727764) (lf 1695889) (lf 1695889)) (lf 17114325151) (lf 123709957996704) (lf 3506539)) (node (node (lf 5972959253) (lf 5682272789415183171592) (lf 5972959253) (lf 5972959253)) (lf 1646665) (lf 1071985919098699946) (lf 1117015861950873696)) (node (node (lf 12013854883) (lf 675621313871790100) (lf 12013854883) (lf 12013854883)) (lf 16040714443) (lf 140203773386943) (lf 981901273039798312))) (node (node (node (lf 11074183301) (lf 1117012562409111610) (lf 11074183301) (lf 11074183301)) (lf 11879694480) (lf 8120901717) (lf 3309887)) (node (node (lf 5436088337) (lf 1035945569556414550) (lf 5436088337) (lf 5436088337)) (lf 13356277955) (lf 195719848542244) (lf 3473785)) (node (node (lf 86871821664394) (lf 7453223270889304653832) (lf 86871821664394) (lf 86871821664394)) (lf 14027399365) (lf 140203773452463) (lf 3490021404)) (node (node (lf 15302172804) (lf 882786896731209748) (lf 15302172804) (lf 15302172804)) (lf 123709085524113) (lf 3318163) (lf 1144050653250650152))) (node (node (node (lf 900799099506311300) (lf 9371900862525073948744) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819259543) (lf 120410617757850) (lf 3457357)) (node (node (lf 10403094675) (lf 9150612004428334268512) (lf 10403094675) (lf 10403094675)) (lf 117111747289283) (lf 16040911015) (lf 128652189450280)) (node (node (lf 4228112411) (lf 6272559594774731063308) (lf 4228112411) (lf 4228112411)) (lf 8634004080183119200394) (lf 679987) (lf 981902372551442460)) (node (node (lf 31339370061833) (lf 720660608680460314) (lf 31339370061833) (lf 31339370061833)) (lf 14698602707) (lf 3277079) (lf 1144030862041055276)))) (node (node (node (node (lf 1138821) (lf 1144026463994478644) (lf 1138821) (lf 1138821)) (lf 1351104630041640972) (lf 48934106488855) (lf 3424553)) (node (node (lf 79174300680324) (lf 9150539935839179931724) (lf 79174300680324) (lf 79174300680324)) (lf 1414164371814629402) (lf 140202699579551) (lf 3342687)) (node (node (lf 963857191810515078) (lf 5460866824533992112136) (lf 963857191810515078) (lf 963857191810515078)) (lf 98531217785703672605851654) (lf 58830516477995) (lf 1117009264881107028)) (node (node (lf 15100813471) (lf 738667310608580620) (lf 15100813471) (lf 15100813471)) (lf 5302214727) (lf 2089207) (lf 128649974464552))) (node (node (node (lf 2483101701) (lf 136347495825460) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 1108007568553853078) (lf 3326257)) (node (node (lf 1433759) (lf 1026937270790029396) (lf 1433759) (lf 1433759)) (lf 12819308721) (lf 6913040483) (lf 3260783)) (node (node (lf 3825475593) (lf 6272568599774962565128) (lf 3825475593) (lf 3825475593)) (lf 48933703852103) (lf 69826572574823) (lf 1117019160754192486)) (node (node (lf 8338730055520019054755) (lf 6272613642368306118676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 140203706269886) (lf 981902372551442472))) (node (node (node (lf 188423) (lf 1117018059967332410) (lf 188423) (lf 188423)) (lf 1466515) (lf 1794139) (lf 3227973)) (node (node (lf 11879456909) (lf 1117010363386036310) (lf 11879456909) (lf 11879456909)) (lf 13624729795) (lf 15369789605) (lf 3219847)) (node (node (lf 18143888236565) (lf 6494019600652427411464) (lf 18143888236565) (lf 18143888236565)) (lf 936859236700815496) (lf 1144045712696787118) (lf 136347495268380)) (node (node (lf 10847144907794660253702) (lf 693636811892932630) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1008921229322158224) (lf 3227913) (lf 139646432870444))) (node (node (node (lf 106507) (lf 8634058121173113978952) (lf 106507) (lf 106507)) (lf 16577257623) (lf 53332690001951) (lf 3342673)) (node (node (lf 12013723795) (lf 9150639026026098540640) (lf 12013723795) (lf 12013723795)) (lf 125907840344261) (lf 131407143526599) (lf 136347495268363)) (node (node (lf 6375858207) (lf 7231790286609372577804) (lf 6375858207) (lf 6375858207)) (lf 44535388921925) (lf 2023603) (lf 123152819290140)) (node (node (lf 58827831877675) (lf 747687704002871332) (lf 58827831877675) (lf 58827831877675)) (lf 14698569875) (lf 3375389) (lf 1117012562409111596)))) (node (node (node (node (lf 1204359) (lf 117655261069364) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 103367511432038939215151174) (lf 3244331)) (node (node (lf 253969) (lf 9150621000632472748108) (lf 253969) (lf 253969)) (lf 11732696719070832476190) (lf 1843297) (lf 3457381)) (node (node (lf 5972877333) (lf 5534689829625983565832) (lf 5972877333) (lf 5972877333)) (lf 118211393167559) (lf 1630361895557480490) (lf 117656804786262)) (node (node (lf 2617548835) (lf 792710506137124876) (lf 2617548835) (lf 2617548835)) (lf 7449731143) (lf 2039929) (lf 963880277192015912))) (node (node (node (lf 4630814725) (lf 1117002666804314170) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 6510288983) (lf 3473717)) (node (node (lf 1187857) (lf 1117009263874408532) (lf 1187857) (lf 1187857)) (lf 1515681) (lf 15772459235) (lf 3457393)) (node (node (lf 10330573028833030750228) (lf 675614716802023432) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 44535120437257) (lf 110621361578709332299202606) (lf 136347495825419)) (node (node (lf 55528894308389) (lf 6493992585651732906004) (lf 55528894308389) (lf 55528894308389)) (lf 101553901350691461298487312) (lf 1040481) (lf 1117012562409111592))) (node (node (node (lf 1237127) (lf 136347495825466) (lf 1237127) (lf 1237127)) (lf 1387139475112755220) (lf 1558297154224209946) (lf 3260743)) (node (node (lf 14026940553) (lf 9150593986731289870426) (lf 14026940553) (lf 14026940553)) (lf 15235375299) (lf 1892455) (lf 9060057116)) (node (node (lf 1279039888305635348) (lf 7010591485112017682440) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 99740291179273090748661770) (lf 62129856716849) (lf 136347495383068)) (node (node (lf 1035923583015338118) (lf 765694405930991638) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107603027) (lf 3260685) (lf 963880277192015916))) (node (node (node (lf 1155211) (lf 1008916275210747976) (lf 1155211) (lf 1155211)) (lf 1107986675349635222) (lf 105785658228184424664121374) (lf 3473749)) (node (node (lf 1220629) (lf 9150621013826612281444) (lf 1220629) (lf 1220629)) (lf 125907571875973) (lf 135805726941351) (lf 136347495333899)) (node (node (lf 14966595743) (lf 666609716570521612) (lf 14966595743) (lf 14966595743)) (lf 1495237412451287052) (lf 135255098540210) (lf 1117019159478976540)) (node (node (lf 90068884478223274941366282) (lf 8781442902787499622436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531272257522515988) (lf 3522845) (lf 1117018059967332396))))))
set_option maxRecDepth 524288 in
private def p17965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a36ac22104991b3603e8a768d8301f456046bd87422af235dc05b15251ae60318acc8d670e4455a409380ee024a356c04f038901a602a8068829301e40a441d380b2074a0ffc07b03fd052e03c814a829b01e40a6431980b60c6218bc05b062d023e03b808e86bf01f41af431580b60c5218ec05b06390c6e02d831a83b301640ec41d580b20752088c05702210d7603e835c86c301f41b0409180ee0242100c07b04010d8e03e83628d4f1b3435346178d9a185a34cc6d50db1004e36a80128ccb1b5435946538daa1992321c6530c8518b6329862c8bff194c2ff45f18ca617c2347c6990d1d1a0634c86808bfb1a642fe46a98d821ab2337c6c10cdd1a7e360869e8d2f1b6c35446518ca21af234ac6510d2d19de32886768d271a5435d46098d2a1822302c6b90d25171e35c86048027171c009429d852605bc113829c8daf016436b4a9d874a2ab2528c08314a1294e0418a52948b013c5224a4981062922513c0e3144d0db6042836c813b01fc04e436f810a0dba1b8c08506e1077e03081de8407020c101420581060812103c083040d28760418a1c8413020c104432780c60c9a039c05d00e5026603f8098812f01fc04b409b80fe026a08bc05f022d01be02e806e82a302040a8414f8102053a194c06306510cae031832a864b018c1924a3985ae28e2514c0df145129d61218a9c8c37186c0ff42e189820b82362c2170c6318fc314c6c10c511876318861c865b018c196464f87de11ba325c6950c9d183e115816f052629d4150860f0d8a192a336c6510cd92b4603b80c5042200ec0474acf84822b260308ac8953305ec05e4a1f953208022f3c083143d034e02e804500dd02962f380a48083010402e80d2945b01145164a47808a291a474c5c111d101ae07283a701790086010801b00d52b361a6806e94db017c08b801914d901d602380749597157c1de4ac989de077a563c6590ba92b1602a807d0ba22aca556c06106962ab2561c37507a91a962b886a495830b3453b41d783ae029236bc22514e9199e36b8666957f020c11880bc8bc3015405285e10daa175403480050d852af62d4848286e702141b94abb80c208cc05e4ab9867e0eea55bc0af0176093a557caaf06e5024e01a809295670e3c02a82cd15652ad602a8ab386720c5a2f2c5e501492ac633883bc955f008c05e45e58bca175c0344aad89ea0caa2f5c5eb01492aae05580b7049d29de28a83628b9b01542e646d98bc20292361ca7703a915c636c86c30ae129f602781088c2712941e041d78c26075a326c6b90c99172e00980a514fa172a311c6950c45195e36286568cc719443314aa994ca2a7a553c1a70389178e2f180a4920b16ec48241fd852607f2552c07b03f92a8e02e804314d9173e2e78676954318fc30cc6c10c311a2636c86889223244448946cb8d9a1b2a2f4c5e9014919ee36c867a947f094c12d429784a60a5a30dc61b147e0922488c5c112212a7e1298258953b0ea405e4a9b828a2a161298a849533029453e861c952f1b5430d4a9580ba037c1aa80729527068c27081d895171b1430745d78d8a175a2f6c057014a17b40884a8584b2298414b46458db619122eec6d70bb92a0e36b861c8c272a14307460b80b22a2a2e8c6630b9f02942e885ea8b93182c30985c90b9e17543308a828cbb179405245cd814a17842f285c90b9a175432e8a83950601a2548c2c9014a0c5c2f28a8f8d8a1972546c6130d2a1982545c1a303a928a60228a289513023c12485dd0c631b5c3184a87810a0e8c05e45ed8bda2a1636285e48c6b173c31a4a83800e0c5a2fac6b90be929ee53d860a95031b5430545f38dae17ca32cc6d50cb129fe05285f314fb1b5c2f141538102054a069c0d300d517be2f786b90c2129ee36a85d4839f020c0e74a37810a28da53cc5cf0c2529de30980a50b9e17a20e7c23b040d071e0e3801b039d0556040815494eb068c0e9415581ea055235fc0a50c5e1b542f0407180ba01c22e9c5d30d7d29ce00e8a71805e0712036c04700d929be40485bd100929b606d806a94d702040aa48078b7617044034a6985ea101a530ca610c8906be0d781b10afd299e0a2815e94cb1b2431dc6d90c75298e2c8828f0b45298636d863894bf0f7c1ff4a5d8bf219f6366867c8d0f1a1c36d85f694b71a3c34c864894b31b6c34346858db61a1252bc5f90c7b1b3431e4a5587c21172529c23b0405294611c8204949f0c041c143d986d20e0a1e8c3d1015e0f62526c3dd07f9292e00c802d061129260d3820281fb10a421080fc948f017406e806a948b03c40844a2385ae288a521c08507560b5c1b94a4189ce15fa51fc6d50c5d28f605780b9033528ee03183270b320c92278c3270357139c278857e835306a40d5857e88631664218806307560c9a51cc06307560c9251bc3ad06e528d61da80bc946715cc2bc8432946305fc24c4a2f81b605ec0cd4a2d81b628ae02e806a945301741aa806e8b1f163c2d14a2789520f5e1d383d6944b01741a9806e944702141d5836c886f10dc2ba8430944302141688a20868b0e940318345059e0c9a1a8c17f09520e9c24d406d80ba037c1a8806c94430e041d1836c943f08f41034a1d835a080a50dc35b0a391a7636c869c94330d6c23043c7878e0f3c05e415181f6054250bc3eb07da00c250ac3e108b5) (ReplayFast.packedGroup 6 0x2f3a5efc23b149105460c28150943b08e450e4bdd89c217225edc07900f62c325ecc3b5047a02f25ebc1c1042d2de60828b788a3b01f403d855d0a392b1e1538b9e93df035404b499186da2b024c5c0d90135172656385c883c7067c0f181d291a7068c4694887931626444f74135826a247a442c885110e14cc44648858a6e14d44424bd587d211aa5e9c18501dd0d76165837706b92f462768ba694a306b4528449b875a119c24d4553898e0d9c29345518aa202ec2a94bcf8ae615e40d7823303bd2f364968127135d10fe21e843f088a22d22e8c07900b6104c0b885d117592f2e0398071015e00741924ba989c22ea24edc12d13b524c6097893097930f7c1fe4baf833e2eba5e3c46714d52a96552862316c92f161fc857e931705740ab898a978715e420643bf8b9e0efa5e0c2bf09592efe0d186c2977b067c0e9460b844a182a5d7c1e1175d250e499894312a11cbe2a185b28e53298c39785c10e512eee2bc857308692ee6288850f097a13725dbc56f0ad2107a563c011000a2b1a266c4b70999250e0928942965707840f2895c8b472cac59b45918b22168a088c1d90bde04425dac105147e19043408b7897672dcc51f49fb83d207944fd4bb180c2017c1538278975f087c36145c98b9207525d6c2c906660c525d5c19f175308b40ea461b8776186c33a4023803a008c014802f0817285c20546578cae19a25d3c3b3064d2e96261852e97470b441b64b9f8b2e16ca5c1c459029903ae0b680eb022127ae16f857e91a708940ec48cf93d614f2424c307009e13723f8c199173d13de1d7852105be0dba137c48914ee2b8c5c184ab04de0f9c2178407068a13dc2bf468d8d521a323b8c6970c7116062c285870b02159c2b285c30b821fc4357868f119e2e845c78473090e231422e8771028a2122467c8c7171e11cc24788dd08ba1ddc0a288508fe31fc447882a70b6614c42a188f50a361fe40fb88508fe32e8446782a70b6614c42a188d30a361fc40fb8848974312245c74b9f879a12ba5cec6430da616825cdc05f022e009405e4b9980c2077c01380bc972f164c2d84b9587ce2e4e2ce857e9723010c0384b778ace15a45bb4b8f8b2e0a9c2da4b31897e2b045988526971b0da41c44b8b85da0bfc018404d809a02725c4c4b9099e2cae59586a294f729ec0344b87810a01fc1c34b85837a134a5c1c3e70912165421949b9879212ca4d9c9b9136605644b94b81899e1a7c31f49eb8d2617a24dbc0850102121c236498d810627ac4c6815902b626da4c6c9eb00fe020c4b7815713191b4634086d10b412dfe1ad845a96fb112452f4b7b86960c9a5bcc3dd087a0ffa5bbc3ff16eb096c5b9c6430d052dc623985b496df13942bf4ae795ce1cc24f5c07f010602044c389eb02ba26c25b6c4b9099d2dae05980a7049d1cb62e185c10e5926460ad899096d308e40d681de96cf06cc0da857e96cb01ec10e85e896c706940ef4ae9859e2ba25b0c4e106352d7e087837296bb01f41cc869896b712842404b5981c22d5e0be80bc96ab03845a9c17f01790cae1d9832a96a308c45244b4f8b8216ec4484b4980be2d225a6c37906ee25da5a5c97f025225925a4c063086d2d1e07180d512f92d16027810c968705b407581489683020c11d80bc967f14a45214b3d80a600c22abc0af015a16bc2ab461d843a092430e8aa483ff08740d0820b03fd2cee05d80af03be006c0374b398abe0932597c3ab165d2cde25b84ce821f0fbc23540ef81de053a085c10f0032042a59ac2f5081d29a61f48a6896670fa42034b31847a2922597c2d7064d2cb606c80989657190c12c4b2987d21022593c67b0d3a13342b583fc964b0fa42064b238b3a09f2590c3e708152c7e17d840e963b0f9c2044b1b8602137258cca61147d2c5e25f8526962b0da42344b138d1619f41ff4b1185c61332587c10702c12c361298298961701f403d84b90a3d2c261ef8460960f01643308a8f14f2197400581d4960b00640e246a58d4a138a150c29305412b1e18b8ac700d12c0e261852688cb060407a814e82a311940a84b018b2a16ca57fc0dd144b011c512430f89b610241874afd87de12142344afb81de05e60bc814e81f7053c0a980fb08d12be612780bb07a92bde06e8af089fb13dc27e857e85b30b6c16c857e95eb198c18a4a1f80f6089c1498a1e94f729ec0ea4af3874a0c9a578c35500e52bbe1f3840695db0f7c22d4aeb87620cb2574c347064d2b9e2e2874095cb017c0c380bc95c7165424485b495c315242d84adf803228aa56ec225034601ec02c8adb8cba2a2c0e94ad9846e093a54cc05f1531062e11a818b00d528d60c58a3495af0f9c5344ad5894e0eea569c411022d2b36328861494eb061c02f8a74958b0b4c1864a8d876a2a3251ac24314692b0625f852c957b0ec41924a8d8b5e2a3255cc25305292ad606f8a2a95630e941924aad8d3217ac2ea866300d2001c18a4a938d322ac2546c2430ab1186e2eb806885ab01ec10581a10c350b4e16a82d30afd29de2ca84890b6115de0218a2a8503087c0f080c5818a00ec1088a7681a70d34069427984f215dc1404a89951a0c5a30dc21d0c3529de03b8a888d87016436141d780b2075a278c06309e11b6e1cb8ac48b93016c2e44431886210ca307c0590c1d07f603d81fc8db3032c55c46138726)) (q (ReplayFast.packedGroup 6 0x278c0908091824a2572000c203041224fc10d823d00022c5c04883750615253e4a781390242277a4f3c067160a24ce4a881251265253e0e68946929b04e409b812113cd00d65828108800301dc00080350d3225341cb894e93c7279449c833b13c5324e2dd8c918b821e12647c34f09652996078810881db04bc0768051021126be5b38202825f32240c789af025e323c25642898882161c14485a114ca3022646c3ad174526be644818f191a12b409083ed027226ba646c18f095a0fb46464c8f87da2512646c92d123f049448f43ed963a062420483ed022d275e0d68ac89283083410e8248839b136c0e64151831e0544256805119122f4c0ac810901da24be4a08139024a24ba4a0c9410242275a0a8c1510811248605580b907a905460c78c8902ba05642568151124204e44da4c0b8746302a645c18f096526960c2814e8d7f0e541cf89a489b313640e6461d84461afc5ad41a18342082c30e41198232048c4b94c89831e3222126c21d0499322603684b2979b03d45e64c8787560b5c1964c85801a00443614ad5866e2b52641c3a10a8132061b4846e98ff121c2354c7d871e0ef20e6c053039927863f684490ff51fa6229844f0fd126164f0820f130931ee15282c4886b0fcc21a4acb81a22b2a2f2c0550bc931e627a8ae898ef0e745d64c758722105c5d64c73810608e405e4c71872e0b3418a41b5840e080c0da852698df03d45e34c6d897e14a24eec12113b92dc614d8b7098d70324034473d8b8a1cf2599c2fb16652d6e1118b5a844f05bc113493f949224fc0e6823d162d31a62708a891751319e5ce8a3e98cb164c2a785b298c70f840a2845c98c3041c51f4c5f891a12ba62eca6714ae28fa52ec3df02060ffc52e8a6696ab08dc5aa42ab85560aa405e4c17823a305a628c529143a140a508cc57049d10ce089843513ea10ca386c45308aa1c3227fc4ff0afd27e623984ac821b014408643f18b3a0fc24cfc1f70425043e242810e8ee31dc428d402385e6008a4cec08518a1265e4cb8a11133e083c4fe4997932e082c108899c932f265c10689f898b7256c5c94c598462081a5c9c3ef1725315e11882370a513156118820298a7011c0384bcd8302045a49fc1a7041104c62dd89da823b2f34098811d127d2c160158b0498a30b4401849db85160a343ca4945928a26ec4968121135d251608d89db127d046e08c811b1289312662487d4941f258450981e9141d27ee121855a93eb0ec419349538b36256c2bf494b92a6252c4fd89f490e3114c4384c4f83762a7a626c27f189703e42bf4c49901a07dc41a495b84aa31224a9c95312b5312612b803087a70e9c1e94c258482077a434c44f08a621a22b3c56707f9306660c8c251169254e0f681e112a5311e2ce83f304ae15fa505c57d04f5256e50589fb12b503c607880f30afd287e12b827a915b068c50f444d889e1132453c3f506dd1f9e40f8441101d1f7e22787de889b111445344438886113421e88748fbf111445647dd8fba112c21d87de8fbb1f9c22087dc888722c4221886c988b16042d045838b06161c46c4c438b3e1442419c5c110653106237849c987f20040e08830987b07040df878c98771b242d04c39820a2dda449c8930b7a223a61bc3df07c222c261ac3cd078a02f2619c5c512051a3628c868d08bd30c624a85b0954b08745524c21984218e23c7c1c10f1d30be052860508f92abe0428aae8f1f1e3c3eb44b98972146a616c63104bd30ae0e08b8893d70ebc4f5837297f30f0c5fc4c298d1a1462613c02f07f1158e1238562984b11444364b01817608f458084990b6d308e2c985b287e30fc42bf4c2194b211725bac10516e9307e1d6836e982b30544144c138b86304a5bec10516f9307600d802f0611306e211857e983311242268880982f279c4b0811b139530562e28836982717044134c11897614cc28d4c0f876a28c2438c44508aa21c2606c0af09312fee5fd838898170b441b74c0983760962603c02d003a0422262c59b098a15fa602c5790aea07742814c038b3215fa600c053009e10325ffc10507fd2c9e1728b268f1f06fc3c74b7596ea2de2217c599064210ba4f5c2dd13d50dfe046837e8adf1a8435186430d0209742b784008d0f1a1c5844bfd8b2a15fa5fdc37307460e2a57dcafb0959296e52d829891fb23f42e285c1116923f645985c3117d230e46185bd0b7622fa461c8c10b82230a47dcbfb11f616f42dd88f891f72fec47d85c111f92fee2df85c50b8624525fcc3cb01790b7e16f837294c3298455c4bf78b2e09ea5fac5930a052fce0c0815497e306e426e4bef8d9218ec33d825b0ade0ffa5f6c0d115252fae31e868a8d0f1a1c5874be9961a298454f4be785ee137217cc3cb05f20e2a488c783020e22fa3a4c9110b7a16ec48747438e8616f42e087488e871d0c2dd873c97cb16ec2e0883897c72f8c2de85c110752f8e41c85bb106d186e065861a861f014c1874a1f82de287a2e8c39d0ba12f8606d807296b7034459c42a187262d6a113c22705411b6e06586da93f707ac4fd4b8382e22e0a5b0c39f16c12d6611a8b5883fb089c0fe4613819e184a36ac0cd0da91b361cd86cc8d830e5c36046bd82ee1af235dc2290d750d761c7835c8937061424d4bc7830a2f1a137c59504dd030606e86b8812703040494bcf89d2) (ReplayFast.packedGroup 6 0x5ac25286990ce218dc1988a2512ed18de1c883bb144a2d3223bc31b08ee18da110c31b12e203440f6803700d21754540822112da087c5de4221863625c406881ed006e01a42ed86770bb218d42ea8659071a194426f824b13060ed41d7898112f601f46388411083a25945e6827312ce25d40b78220849725c40f680d10446157c5b4824b041625ba328c38d01a22acc4bd83af1306157c006c00d078111de3308a7903a500861de898301b60904277802103bd0ef6298847712ca19441de89708ca325fc161812b12e50ef606d8a2b01b628944bb8417073e017400e804512d619444b6807312fe0cbc1aa8bad12fa196c547855f01a22a0c33a83bd07820dd41bb84a1130205fc1d68c1f18e6144c0ff896e8ca307844a084e10cc229e45d5447781b611dc578897c88ef260c06d8a2512ee0b2423b8417073e0c6c18a865f0cc2181453c865112e2291c4bf896b0b3a0aec161897512e608bc0f1896d04e22f3c2bf8423130205dc2d482a08ccb017455d8abf12da1aec4b7465193060e7c20b80db144a25dc164831b062a2a3c33a817b0abe03441e0849f033518de63884178822105c4b2847782f629b220bc41712fd0d26209897e866f032c034431b866e25fa126c98712da034433286710ca218dc35a8a8f0d260e7c02d83390782003426f8b6916c625bc11f8b6512ea05cc4b2824d061f09ac4b9424d83de0932006c339073e1acc559831b001a25ec23b830f130109fe1d6827e80eb0b34165897912ee0d2403a498f80f62efa4c6c1e103d225ac48b8989930e28a44be498789c20e7c068855f12b2245c516897f12d224e419b8675151e0c5c18d82cd001a104c4bd849b1301258e270839f151e2a2c18b80111751257e197807092b3034411681e9067204ba4abc3811815253e10f86c3175e068c4b58bdf12dd25360bb816f1302119c4b349498006002c53d449b82ce05944b28c6f12cd0c3e1c8849b0d6a19945478671062e2b2c163801105920dd418789768937088c2af80d1072214f429f85130b4a253418b8a8f0cea0f0424f849b129125361638a3708ce25264b3816f02da1afe4ba827312c90c3e111855f0722323460f846708c6144c4b3830f02de05b44b5897512ca09cc4b684e103c214f456681d4801b0b344bd82c912ee003416382230abe03441c8805b0bd617a454986770ca2188c1ba83c10d7e14f426f84e112da25244c08c8d08c60c3c4b581ff16d225ba4a4c0d10abe0f04250897e8d7f0dd4166897b058e144c60f84a313011aee387832f15fe25dc1a6835512f21afc27082c915121aea4a3c22f072a0c9419384110852137c4c0897f0b5205dc29f82a10c0a1ada4a0c4e105920e7c18e493f96320a5a275c4eb16dd24f61a38bd090d330643f4c45510d1024604889b2884f108421381ae8fa304a4099813913551d4e3f489e08e9f10b42bf437d86fa1d4c082874e86fb040408187d086f70f8448e437786ee274c1bd897c86ef0df41bb897a844308842f249398722129c19b83c0910f0ddc4438515126f19cc333835e910f0ddc63e474787be2c4c22d470f81ba01ca383c5c10b761d1a379c3dd08760ffa03fc6f30e0e01fc38747038dd21c1c4c6407f810a01fc0418081011a266c4c3835b028a1c0a061c887018524d61e4872c92670bec577491d86b630a422d491b810a020c5d24919989e18c44cf473992361ce448c820b12391ce6106820f12911c1e379873903ee1c1a48dc91b128e08444ab492f86022f0c58d48b588de2694234475195ae21fa370c083010a2b0236fc5bb10711a362e0828d0f21195e2338a308c3b15b412c46078ef2041c45a46038b8a2202300c76d020a1d6a2efc0d10c39171e2cd828289b30d6c346429984a607dc14c4405898614a216ec5430a5109fe16e846306e509ee13d827f030e31345ca8116866711bc5e9846885cf150c56342818602101a0cac3b516a9062e1da83ad16050576165835f0cae0b9a0adcb1d02b30144203415787c22dfa048c1570122056c4f6415782ba02420a8c8d1087a22ea0a4c575141504be1cf8bdc824715442aa83b50b6903b615585b4818725fc4da81591375028e4bb896d12f20e7c0cf82c9066631a2048c98f02ae2622047c7c50f2607043c6403b837606f44164001991203b400080a30189000600080ed031e04bc25684b302a2322424f803b011e083c02882bd021200ac62a894d0245023e06186df0dc2023c0c585df0b8e06540b48167127a04e44f44001800203b40c784b302a2322404880a3018a08441a78750814704bc02880348003063c0618c89025e03b425984ad074e10140a8849f065e18040a48001059e28ec04880a302ce065430184d90bba2b4406240a3893e0cbc1678a3b01461364062828118f224d2051c067014613640624091812204e409089e48123024449c44d9948a06a426c857e8293014406182bd056604245e9802b01d224bc0b281950c0617cc0a4894d18aa048c149895f127a04ac4b1412392b2048c49b4601831e030c644812f01da12b4259805102a2127c510845708ce24bc0b281950212180c07485f30295000649f818f095a127c00040c5926604e44ee40a381862b4406285df0146171c0ca4001865e01440618bd3021224bc015802d02ca065430186070c02177431a8ad113ce00044a0894e927f))) (q (q (ReplayFast.packedGroup 6 0x25ba0ecc22d005a2bac4bc812712da138402c80f512ce01e408c816f0bd229e446981d903ae25bc0cf898d12d62d444b8422d81ee03d41d0839f073626044bc897b01fa321a0fec59b09be260c07a896702de0a6c093896d00b201e407c80f7023203a40168019005615fc26184bd040a25bc0d18293045a07f4100851512f609cc052898f0bea05340e4845712d628dc0de89810b7216a442c427381ee03d4016801f004a04941c683a1072a0e7c1b7898112fa25e45fc80fd156108b603c811901d2188454185f50bc605341cf839b08ae25e4521897a824f03d44b3807901f203dc08c827704e609ac2bf897512e605bc1de897900b6049c11684c3130629441cf896f052612042f4864b05391206528896f0032007c0128125017e033c05e8a2b12fa0e8c48b897b127214543cb43bd81ee03e413b857f005613ec0ef42b789f614042bf422f93c60d8a093c02b03bd046608c82b7130608bc4ba827304ce25944b989d3024e0ef215bc119043600ac564422d89f213fa115c969044b04e44bf411992da08944b7821f12e208ac4ba822d1306086c01582bb040a095c4b482b70a46313413a811888fb0ebc2908b5e88f70cbc2508393019e19dc34a83bb06ea288c22b847d08a305d40bb896512ea109e09e841584d225ca18fc125022d08a602a806309420e4c06786990ce21b642288375010a0b5c1d58a2308ae30bc208832d0452139c00c83f712a508a602a84a1019e049461784150363045c4b241af8902109c4c081b112fe12844c181ad12de00bc00d8229064e31e4197834d12ee245c18f8b3f07de06bc2168b4a863f0e541db897b06ee114428a82cb126d08a64c1896f045201ec06780af07560c7c4bd852f0a2a28ec250839500aa0d0c43e8a7715fa22144468877078211ec2e74481805e0cb4643816706520e341d8897b13062604240896d035a25bc28a834d068e25fc48b8977169a128416589370db112061d88981071a0cbc1a6834712fe245c4bb8b4d09420b2c01c86d90c3619cc0f2866712d60d7c0d3851512dd119e1a58ab087af095460284c4864304e44b4417b83d231aa0aac4df02f5036e252816b12f20e44197815509c225b44bf832101b614dc3094155894a05ac0c7847312f20b241c8832f019e0edc09283170cbe2a3c30286750c2625fc2588413064211f429c845707ae174438e896702aa10da228c0cf076e25ec1bb838f0775105e1358b4a880b008448b813d058625ca1ebc0cf00b6008457f896912ee05ac1988a90830f0aec15b8969026e25ca0bdc4e116d225b2092c17b12d204944ba81870e1e2592092c17b12d21c3c4b28189024a26020bdc02102f5033e06580cf07790f4e5748976877f033406483bd92d2008448b41e381d625920c2c4f503bd04860908964827704ec4bf417b82f6245a0c0c1850b6903ae01080ea824b25fc0bd8917004225a4092813b12ca25cc4af897f02f6245c0108969024a25940c08967015608ac0f14321882631dc24086050cbd078e09c8917144a25dc039834d06aa25e44be80cf0ba105ee4bf8b4b027205ec4b4416d9456245a0b3c3b3065904460708a98814700844b4831106a625fc0518111024a2592088c02112d209ac09d897281b70b24067839100b619d433b8a8f062e137c5b4896f00f608a40b385ea8043036c0b68979077a260c0108ad912e100864bf8021073a0e444c0897d06aa289a010c0db144a25dc010896d0ca2105c5d6866114f204420b6c34d17c10446088819f03a6078c0f08973058625c2088ca2d12d503ae387896880af0a4c0a6400f9306157c1ca80d109be086c05d8411064205b44b2805702e600244b6823909f625bc5b286930a7a14fc28a85a912f626040758b3e801305cc02b80090cba17b4545800f03b10026004800b022105b6191894681d70c8c0f984051306104426f807b043602b4214848508ce25944b3805702da03ac4b883bf07a6307c4be85130abe034446743bf89be119c4b380eb12e225fc03d821b015a0dd41df83d712f903ae10d823312da068c07543bf82da015c2af80d1148a11441df40eb83b217bc0754a458abe2fb2202c983015a0e541cf83a1073625f44bc898112f610141908a43090a0f5a51dc06f122d28c65a5891682cf059c0b486be941709cc4ba49ed81ee312a4f4c965024e25ca4f3c429130127961a5897c93c7144c102470f824a25fa022c04512d60784387897093c30d3403949df869a13d459d832693bb005c04280a712f601bc1aa897d069a155c4bc49d780ba037405e49d384ce09cc08cc11912c926ce19d897e9357053c4b3495f84d625b249cc1ef179e25c235ac2d3167918de09e897e8aaf18dc06782cd00b60e3c03e805d12be25c432886b50cd219d432e816902d6059c0b28975130225944b38557127225fa2abc081071e157c4c18a350aae144c1b1845717e5257e4af898115fe2d344bb80dd019e0e3c515897f00322b5433a8a8f18e231d420889651337062408b495f95fe2d34067838f094a0eec33a8a8f069231c235aca8f18e2104435a816702ca25945e689668d6b194402d807d071e033c34c8671019e0e3c4bf8ad5169a196e1a98c528ca3086c10e821f044625bc4b689d7130518de1988977008e257a23bc1e1033e087c1c8805b01a202bc1da83af130225ec03e847712d2) (ReplayFast.packedGroup 6 0x1ac05e80bf024e25b407a8967023213841cf80c8814301d44c1806f004a007c092806b017a02fc093896d01ea259c08c839b014225e427080c982ce25a40b280c882cf02fc0108b47063604bc48b40a1814201ac07c80f7005a059c19685931481059e05085a500ea260c1cd8025003e049403580bd017e049c4b6805901ea259c03c80f70232104407e898102e21164052860509050286089816712f201d44c1839b06b201bc012801f024a01ac05e80bf024e25b407a896701f20464016832d09be0284620898082cf01d44c1812712da13840b3407580ea01ac2ac80f701f2015c4ba8187032625ec26f84fd02ce25e20c9c52104ea15fa0c3c07500d6015c4ba80f901ee13ac4fd416780de009400f812500d602f405f812712da03d44b38119072e03240b2896900422d1c18d85c9122d032603c81d6814301e40b881d680eb01bc012801f024a01ac05e80bf00ae25d4093896d00b203d44b3807901f203dc08c802d005616942d685af0afe26040b8807512f60e6422c80a50bd61814336848308220284102896f131e137c2aa40a18a26130c1b18167059a25e2037c025003e01ac02b8975024e25b407c80f7005a01bc4bc84f1069a245c4bf81e912e22d64190406f804a0494035805712ea049c4b6806f130626344b889d7014101be01680f501ee03e40358025003e049405e812712da13ac0fe80bf00ae25d402c896700f2046413a857f0ab216bc4c081710bd619b4037897b00eb1484150406f859a11641b185130aa901ae02b8975024e25b402c80f512ce01e408c8025015e0e34064806b00de01d44bc8187130629d41da83af12fa26044bd817108b20c6c5ae80a50ce2181425183c10b7a11fa0c3c96f131a25c435d80a080eb01bc093896d019201ac4b7838d015e015c4ba805901ea259c03c811907620eac1d9898112f6260c0b884590bd619b436680750143061c48b406f824e25b4064806b12de03d44b380f900de25e41d883ab07662604238897b130605c422c851501421eea037c19312fa049c4b680c900d625bc1c6805901ea259c03c811900de260c1da898102e217a453c86d680df068c1c680f512ce046400c8ba909c218544c7866302e201bc4c082cd075a25ea0c9c0c900d625bc1c680af00ae25d4093896d01ea259c08c8025074a29d41d38979130626042708171131d032602b89750326245c06480c712e20aec4b44193819e25f40108969019a2bdc4b8406b871a015c4ba812712da03d44b3811900d605c40b2898112d20ed41d883a70042260c4bc897d122e138418d85c9030f07ac20a406b871a015c4ba812712da016407a896700f2046400c85e90cba17ac53c8a8f0cda01ac4c1819307560e8c4bc897d09c201bc00882c9175225dc4c6897115fe061c48b406f871a02bc18b86b300dd064e07a896700f204641c6812712da01642f5866d00d600ac050820480df245c197806e814325ec4c1838d00f2046402c85eb0cda197454785e90d26144c58b80a108b226041d883a712f225f427082cd0a7a0c5c1dc835e81430e34016801906c60d8416682cb06ea25e44bb8347061501ae1c6802b07660ed41d78979130225ec22c82cd045d015e093896d00b203d44b38079023203a4015816f0142064c03585f500ae0e341d983b5075e17ac4bc898112f619b422c8b83059a0a4c0a5836280af028407c80f709d601ac2fa80a1032603d44b3816f024e25b407c80f701d200b401581fd0652089c4bd829d040a28dc4b7845700ad089e01680a1065207644bc819301ea259c03c811902de049c4b6805901ee03e40fe85eb0cda01ac326802b059a09dc102855b12de1694113427780b20494289836308ae0d742bf852304ed0d762d5842b09390ca6050819301ea259c03c811902de049c4b68059005a03dc07c81fd0bd619b403585f501d200ac4c0832912f611645c1829312de081429185130afe0d8c1668979085a059a194c967053a0a862358372853b0164289852504ef22b44b741fd83fa26041ce839912f225ec139c16708fa1d3a0fec1d912f209cc1cb897a83b310a40b3406b8142064c07a896702de049c4b6805900f203e407b8119005a02940fe898100d60e441c7897912f610a427e8c8680d700b407b80f9014203d44b3816f00f20464093896d00b2064c0528025003e04941c680bd03fa2604308802b12fa01ac06f8971122e07a40ec8979072e25ec13984df0c1625bc292820484e715542ac85210b5615fa0fec393073a25e40ecc4fd13ca2e9a0c9c01f004a049405f80cf017a0ea44be40a181ea259c0b7812712da0464074801f004a00ac092898303b202fc06780bd12fa0e941d383a312f226044bd84e10b52116405086b70cd6320c360814b8a2608144b740a1819e25f41d38981074625ec22c80a10bea18140a5847f093e064c51e896883b3260c07a896702de049c4b6805900f204640fe822d014a19743028a8f03b21044139897909c225045b0831d12ee0cbc00886c318a6019c48b4273882203d44b3816f005a007c0128125085226044bf85a90d7a0a8422b845912fa25ec5798bf91445076607a896700f204640b7812712da016411685eb0cda17a43498a79005a07644c0827309c225e4643832908ce25ec1a3897d08b20d744bb42738b52049c4b681190056320c289820511a6)) (q (ReplayFast.packedGroup 6 0x19745478349062901be0b5817512d2259401080c9122e31c4330866314f2176c0374185848a11dc110891682db260c1d7897b076a260418d82cd00fa067402d80cf071a07440d281ad12d625bc10e820b02ce17a432e8aa50c462a3c0ff8315062e145c20d8419083a1a944b282911415059e0ba81770d7d04de0d78184824f04941d88127046604dc5cc4127876225c40b381270659059e4bf8343019e00bc16382cf05ae25dc4bd838f16d230944b789830abe221a09bc0e112d2048609b897304d604820b2cb6312d504e601b80bf027201a44b481ed01c225c20aac4271695053610f85d7151601920a5c2cf077e0f042af893d130504be2ed8b2f190e104423d8981024f10a45a5411992fe088c1df833b082e25b44c6812e82230cec1a08979068a25da07cc4bf09b903de01b8223077e04bc034896d0baa018454b8125044607fc097896f18e625b2075c4ed15d22f4428482db09b9037e08880df122e03dc4b880eb01f208aa088c97f01d603dc4b88af1122e0c8407cc3a9024a0084071891701f207a4088896c81f325fc07183bf075204640a5896f0baa2a5c093896d048203e20a5c021122e0ea402b8125029601a45a58033007200dc08b897712d609b4132834f09b62c74562414b86820cec4bb897909da2ba2093ca810dad0466010891701c60ea4041823d15322d2a075c97301d60d5431b891681f3049403084ef18e62d8c2aa896f12d6144c0ff40eb81ee0edc0758b4701be25cc07c891681d725cc4b883a9024a25fc09380eb017a020c4b7811912da13bc2ac85550b1e052a08cc97303ce25fc08c86d682971b84284411983ce087c1df8118824f0efc10d823d048225bc4b681e70dae046654586330492082c4b58a29027a245a088c24109de2e6207ec63712e503e609b896881ef2bdc07ac91712fe04f44b982c3064103ae02e805f1461032602b812515a5031e166839b0cb20c5c270896d09be31c4208805b0ca62a5c03e8057024a031c4b786c10a2a115c06489710466077c0ce82010526034e53589668193015c09283bf0d3205cc0d840c7859a0e6c32c8155062d02961d6865681432c1c642831c80eb2a344c0406f800a01a2032c1e902f6001600281d280af015c02cc96501d628c202bc11901d200b407a80f701f2259c03c805700ea01944c18237048608f4120897112ea25bc4b683bf0526016403780a112f207644c0827312f62e0c1cc8a7e8143015c0328983048225b4050823d12de0064056823712e21b5c0f4816c8143015c0328983048225b402c80f512ce090c4ba823d12de0a4c0d1823712e20efc03a80bb00f20464074802d0c1a2a2c54185f30cba08040a683970a260282037c065130603e407b84ea80cb01d402b80f512ce01e407c80f7023201bc4b88231046625bc4b680a500ca1aec48b80c7035625e2063c96d00b20e7c2f180c712d210144bf4065814a183402b806f12e208cc4b6805901ea259c118896f034601d403c8119045a178c064897917521aec03289168193015c0378971046625b402c807501ea259c03c8119014a08b42f180cf12fa02ec0168b7a814b03d44b3805700de25c411a8975046225bc149823312da068c03a80bb023203a40168a830be608040a685130a2a028622b837312f501be02b80bb01f203dc016806f12da02844bc82b702260cb2050c0e901ea259c02b806f12da08fc4ba823912de0a4c03a83bf00f20464050891700aa0e7c05285f5029a115c32680c9048a09ac14f85df0b4a16a44be82c506a22602064c1ef061d028602b80ad15bd01be02b80ad003201bc0f4898d122e1ae44bc406f877e01d402b80bb01ea259c03c802d00de26041d080a1122e03244bc80d309be0d3419340d3819225e41df80ad175e034c4b540c9877e13845d7898912d5028603a80f512ce01e408c80a112f213840eb40a180ea03d44b380790232015c05d80f901ee00b404f832f09e1027e2f085e509be00e41e9406f805a01bc1ca839f12fa052c4bc406f80b20efc03a805701ea259c03c80f901ee046401680190bd218d453c806f12ea027c48b802112d21b542af8ab512f9027e03a805901ea259c03c81190cba015c05d802d013e25e44d98962813f10a4196832509be0cbc2f0406f817608ec4b781a3175201bc4bc407580ae02ec05680f512ce03e407b8119005a007c012809f02e205940b7898112d225d451a802116b208fc4c1891712e225b40f4806f12f201ae4d9812e80af03d44b380f901ee00b403580c912f2015c0b8898100df10a40d5832c80af009400f812500d602f407e8969168e01d44c1811112e20e5403780bf00ae25d4093896d01ea259c03c80a1129d03f6064897900ea260c01680fd07420e544c0897d029710a423340fd81ea259c0b280a100ea260c0378025003e049403580bd017e049c4b6805900f2046401585e90d26059c4c7814b0a8102860648979014225ec03580f512ce01e407b8119005a137c643832701fa0cbc574834b069a25fc4c0897712fa08a448b416781ea259c0b280790232009400f812500d602f405f812712da01642f58677019225e4050897b00ea260c07b802d02ce137c29b8c87064e03f4197834b1302184c4be4167824e25b407a896700f20464012801f024a01ac05e80bf00de075a064c075130601bc012801f024a) (ReplayFast.packedGroup 6 0x243348a8b0dad002601b800512f20e9403984df064e0b1c004897b13060494031806b00a62d044b7851500662b0c1af4073801225ec4c1800512f20e940928063006e01ac0298b4112de1454006896d034600cc051821f0042245c0f480570c161834541866704020f541ba836108ae051c069406b801225ec03e806b014600344b6821f077e00244bd807d0042245c019800512f20e940f4809f09be04444bf406b8066028c006896d043e008448b81e9077e075a029c97502ee05a44c08a2712d100de0028052801300144bc8037000a25e426f834b00d625d40028979147200cc05183bf001a25b410f8411001225944bf842505ae0e94278806f8042245c09e826512e501ae0028979074a018c0108917014600344b681e9024a2d044b7834b165e137c07a860b12ee2a0401c85d502f60d044bf403786962cba019c021122e2d2c002897900ae049408b842913020e4c1d0803312f900a62708032800b00144be80290067037c4c140298042245c051800d12da087c0f483bf00d5001618880a3001a25b410f8021122e07a41df812512b201bc19c83911306172426f802912de020c11e80bd00be259401986dd00aa19742f28a8b000900ce0b9803712e900a6006896d0042245c05181e9043e0e441df83390b92137c4ac8983062201bc0d1802912ea090c019803712ca2b94040808512ce25ec0b882cd130216bc4fd814d0a26187c3348201028e0d8a01bc17500e900ce006896d034601ec1c88021122e028c10f81e9077e015456d4029801a25b40d1807b0722008448b80a3043e07a41df805515b60e4401089170672028c006896d043e07a402b812502e625940e98615150217540bd8007022e104457a400d8042245c05183bf001a086c1208983047225bc014897d006625e419c803712d604844bb803900e607bc20b897280e700840638916806700cc014897d001a08e44b78241130602ec010891718f213d44bb8b2f018225ea019c00d0482260c051802912fa08e44b7807b043602cc1df8021122e0cbc01b896b014a00cc03989788067008448b8033018f03242ec863516b500ce0d280610042245c02b8033007200c44bb82ed03950296051800d043608e44b7802912fa01ec0398979026e0292039c021122e13d4039812713010296010802906220d5a014c00d0482260c0518021122e00a405281ef12e60d2c08c8978814b0cbc11c896f00f608fc4ba82411306086c1df8021122e0d2c1a7897912ee0e7c164803900d217942ea817702de05a432c80c71302259c4b4831512f612a420880a480a70d2c4bc4037806e07b410580690bb218d412440298042245c014897909ea2a7457982db07e2098c13889e88053003411c896f00f608fc4ba82411306086c05183bf0042245c02a839f005203dc4bd895705a20e04510851318da0c2c4a680530bd225ac31181fe81ef003411c896f0482260c28a80290176028c0108917026e04844b580db01ed04de010891703da25ac090c1a5039900a60068241130608fc4ba821b01460efc010891712ee00e419a802912f6031c2ea813700d100a6010891712ee0cd401c800d0482260c1cf823912de01ec11f89750436028c0908969005204de0f7811912e500a61df8021122e17940b3894d13022b1c1a8400d80c2028c1df8021122e0154092800d12fa2a1c4bd807d005225e409b8397059a07b40f780df12d625cc4c18b6304ce09ac11184df12ea25940b9865d151e26cc18b4029801a25f40308125074a02f401484f506962bca09bc00d12fa01840518021122e049409b8981074e31cc05e896f01be260c28a813b065e03dc4b58b6312361bba09dc021122e26cc37641378042245c4d9839700fa00344be80a3077e008448b80df1306088c0b385cd0bca137c01b8164801b028c0108917024a04dc4bc83910276137c27784f309d2260c111855f001a05740f681ef12d625cc126826704d614fc29e897504c6259428985a90afe05cc4c086db12f60eb42318aae82bb008448b80c9006600e401b897712d6136c0d281c8801b157c1c88021122e0ce41df85d50bb6196433b800c827704dc4bc80a3048a008448b812516c625ac01b81ed0192176431a824b03be05b45cc413789ea04dc27a812507662e62051c0a312e103d61a7838107a9036e01089b3122d032619c8336818314541db839b00720cfc1bb815d09961432051c02101e901ce1a3897712fe0cbc010891708a208a2038c1e5033e00dc19b81c30c121762022c9e712c900860f18021152a25f2010c0cf004225a4022816b130210a44bc8557093625ea022c02112d20494038897101ba2774039813b008a260c4c083ad0cc901ce010896912f6155c0518978808b11cc038897115fe25dc010896913ba03241db81250276260c039834d01820b5c4bf84b113be0cf43d0804512d901ce038897115fe25dc06e802112d2036c039413b875e08dc4eb40cf80ae0c7a051c07112e203744f040718042028c4bc807112e604ec4b44071869a01cc5e58071015e1094132801d09e1028e051865b12ed03260108969094e25fa051c2c906620e4432880cf00b6015c092811708220c54547865d00f226aa037c979015e25b4037896b030a260c4ac8917014601ca037c21f00b6033c1c6898713060ebc1da897b130201f4166831b00de)))) (q (q (q (ReplayFast.packedGroup 6 0x4a624a80bc818b03144a189f10252276211dc48d0b6908e62da8c0f0b6508d63d185c10f4908ce59684b280eb15e42be80748463066425940d781ae026a004c0090815020e0048082830f00240c3418580120612003c009000d0556004815482df00240b740cd80120332022c009008908be004895281db0024076422d80120aaa115c009133908a60048c5a844f002461a42258012256a111c00917f108860048b8a843f00245a0421d80122d6205ec0090179086e00483c68063002401842058012285a100c48718fe229c23641ff9472140a07dc0fb08d907f6301888e83cb2c9c61d412b87be04140958bfe83c70a6c14b41df898631420ecc02b184d075e0a2808d02c107562c9872e83a7170443d41cb860e2124206409d813a013402580f88387002424389b7000e040e24385b080c3150c5cb405f85de101a02ec9ed022d00564e1892903ca26fa004ca6300120a1400a401f811a086200acbb10e850026081806100be017400f80150386042420480090aea15f415c82828387298c0e585c103861c7c222805f00ba007c00a81091289040e53181cb0e8616042e081c30e3e1c4c21d86e50da2040a0e1ca630396170c0e1872883a30d3c25541cb83961cf439441cb83961c840e1c1c30e85072e0e58742839b10f452641cb83961c5c3848bb50df9072e030805f003e00541538597050604242be84088393115c1b641c389122d220dbc4c30a862fd20d8c1ed12a906be2e1887e835b17042e187c08347149c296823d135d06862e2885e8207040c379419f8b8623b20cecb6d0d3e1b3c6224195920e16f448141938b76170445141878afe06161fb83f5006105ee2d9849c800f16d42568007095504365a2810d09b9020e0418bd882f32aa42d0417793360a0a0a3c147146505d63c485c30f1905ce3c385bd0f0505c646b85bd11b505be2d981950b69034e0e085a2819f034c067416d954207c20b5c597090e16d20b3c2ad18c901d603a850282cb0a042bc8b1a82bb0bdc287415b8322112452e415592b600c42648b94829b0bdc07c414b804a04220a3c9f51775036e0a28c6114ae036a09eca4b021904ee0c789f882732ecc52f41378c02040c080881a80af094c02b413591f2112445f4133908a1d74083880a825f0d1c26e412b96e60972093c10f090a05e425741258b86170446340e387c211e420f400781c6001a08ec0b7023904862098c76823f0f9c0ad411d85522c0208dc11f023503060608442823309542624111812a0be207ec3c905ee0e0a07bc1dd036d03d64198a631069037e25e8b1a800f0ea400340db820e057a069c0d3121614ec48740d38a6a14dc48440cf921a24542998912819b033405e849301d903362488ae08193150c58140c78a5a149c11e855881831154222844f10cd02fe25e8c028153094c12e40a587de2c52051c1c10d3a18ec30e84ce8143003c2bc8c80813f16ec3e640998b7a1f3a042c59f11f5003625f800f01f22e340d3804b001902062c9848b0a9a16c203ac2d9064901ce06a809a80df164c2da406b819a0a4c0d0406983ee3042032c0d500920262031c02f0406082411e855280b313240074057837e2e2202ac38b070e0b441b9405380a6040c082875880a71dac0808818806710fc019844f08a622a2022c085075a2d4a01cc783020220da019c43f0066232201bc3c9071500ce21f84491161002660b8009006626b4099893a806704a408f892a805315d42be827c80430f9c1404011820e2ecc201400f86d214b2006c097015a03641ec82048017036404b4009823a04ac09e8134800f090c5ab40058aa215641d7852c80070164002800301c225a40108225122d000e4bf8021122e000c1a1800712f9000e067800312f210a44c0897f0042245c4b8800912da07a400280bf029a19d4003897d072612841dd83c102962d342af897712f6260c01b84ed025d001e4bf8021122e00140718320800725c4004896d043e008448b81e9019e104400185d50cb22a0406d8007005207540088318800f033c20880030baa196406d8971001225b410f8021122e07a4540897d07220c5400881d28007008448b8971001225b40f480cf0822001405f80a9014e015c2ce80031302108c4bf833b027201a44b5803900de06a435a89768007087c010891703d200141ce800302d625a45a3831b019201940038af50c29000e00280bf0042245c02a80a1005225f419c8aad00060322004c021122e09ac07e40058042245c5a580cf000a25d4010891702aa25fa002c009000a25e40b9817700890026004897d0066028c006896d043e008448b81e9077e003c4bb8039067e00dc2f285d500162a040e9400f80d625bc041800912fa00cc002897900c6028c006896d043e008448b81e9077e015409282cf00a6197403e897b07562d0405e8975047a01cc26f800f12920cbc51c4073800a25e403e897b07562ba2029c06b12de020c004897d000a25e403180a3024a014c0398327168202f41928975047a003a039c021122e015405183bf001a25b410f800512f20eac4bd81e9076226045ae862f001225f41d98b39130501ae01980a3001a25b4010891703d20efc56e40538042245c051800d12da0cbc0a6403780720cfc19b400981be00144bc83a500c6008448b80a3001a25b40f48125006e01ac0298b4112de) (ReplayFast.packedGroup 6 0x43c06041d1897e1b842cf850f05fe0bb40e88c8f044a0ad419681838b3a306c591410381f2040c15f8c8e8207167c02380f90a1e040c1fa4047808e03e42cf8183030b12fc18386e105e608945ca82fb0a1e166c12183aa830703e4023830705e60bec25f86e10b3e049e28782b1044a2e542cd8205005607740bb8bc0808f03e402382a7158e05ac0c1822b191d011e0988046812317045f188c300a61052023c6e1008e0a9c56382ab047605ac0c1854b0461011e09380f9013e011c1a98c8f05821032023c41b01f2027c093809d097e1b842cf813d0a1e307452581850b36043c02383af03be151c2778203129614b407080e505a22f1c2dd80911921049e07c859f057a0afc647850f07aa049c081809e824f03e42878a4b18a6166c11e810f821e049c490814e8837167c07c83d50a0a12fc1aa80bb000a287420d43d5897e143c60e83d50a8a151c5d182030a59106e20d809e88171704205441b8a1e0d541a98ab7036110663ce84410f59105e083841596ee2fbc2d041038102150c2c980c902062e8a209c2fb080e15e426e440d940225840f68a128173301c05c440b88aa06ba202c10b00a6000a1b0c5c10613115422288728457065c0cc83ce8187030c154418594963074184818506c1060e07c84bf183a292c1ea854b0306080c11543dd8b76113c1ee440388aa113c435423d847a06c427781de87eb16ec22a844f10dd0fc62cf850e87bb170446043d98b76230c22785c1118207940c943d598da2c5c10180bb17450e1622288d8855f0764101404180822a541c241818b2e05260a48181050509a61348208816f165c05b82af02450f4e2a18c6c812f012c04b43cf8dc20ee20bac997036205d21e3c0ab18190f165f08a9509650736039898b0965055e33d8689039a055a1e0c1d50a150efe3a687ab011a1e320ffc4c303fd092e1258b6c877b0bc45dc43b98a96152405e43b78b820be20abc7ad0f621ea40ab87ae87671cb457343b186b22b021d3c3a70ece0f843b443af847a14421d6c50504790eae58b81df0a0a28e21d4c8f30b8a242a10dc21b096506860d08852874f0f7c1ee876e874b17042e188508663170442a40238662008a0aec15d09b90e8e3f9808d11310e7e07c839b85f6143a1ccc15d01f10e5e07c835303610e563c185c50ef10e4e08e8a4885a70f24645412985a6137208ac0bd02520abc08a439186c602ec1aa438d8a5a149c2a58a4884fb165c13e899b0b690e1e3f68897011a1db21c0c5e7039e16ca0bec17d0b6909a61018a53016e02ec2a5817b0b71060e00e801b0a961524101836d0a59060621182690b6902be0a981830301002e5fd80490016025c1c180af05bd0b4e1698bc486df0db4646836e818f0ed4063433386660e0a1afc14508c101460288049006d018e263806306bd07be29681ef0a4d0dde016836086e713bc294436f8a9216da1b3c5950a9230c20adc7550fb21fac3fc815b0fe90d8e101800486c30dac45a4329889e0ca21afc3670a590d764038a6e86af1d2c2e0874c86ab2e8c0634351924a0784493432b94720cac58b422b81f208ac560430d813e026604c87ca800b0014294423d947213b458b40e181c228420f7c23d040506c60d88b2b12a207a44fe41b1941a06c44fb41eb80a20c320f3ca0f03de079c0f5895c83df25540f78a0c869b17042e188f4869302b405b819a868b1f2c2e287c2868720142e287fa86831e8c2de87a6867b0e9c25640e581ca2be219dc5bd1149080611b85548387243c2e288f681b3165c0e14023925e0c040118bfb0096025c05780d906e6293a07dc23b0b2e121c08180fb075e0dbc100802d029d0cde25a8bf0866b06e410b4333990e0d5a198c301164909fe17a827e858f09642b485a08253125c094427f8792101c1c1827f0955051e25e81468543165415040e38b16038a161cb4f112503ae1d980ea82a30b1c0a8418d889e111442140ef8aea01d205cc18d06de02e407782c2865b17041914329888a2252193c3ef090a10ba191c445089e22ba154c5c105510c8608386f2863f111440f42fd85ea0e2a175c2fd009e103a004c10900620bac004431d8ad6134218dc10b000508b657184890fe208b218cca370b610c5e6368ac10a920db2188c59702ee2e3a16bc2f305ad0c3e0a182988617167c46142f9889e114c45942db954612cc1e78576839b2f240e687b685b30f14257409f8b82027a16bc4bd060e0812168c2c1095d0b365b48c250a510b2e2ce8432825b25844e5812d13e5051e26081468477165c157823a858f113c22288aa85872f541d6818c836b06d4295418d87d20cca08ac11503190aee1f4857e840b081411742ad855a02f20acc159081108c610d823101790ade2c0858285572e3c1da8ac68553170c3bb42a588a6111446342a18912001a126c24d147d0a7e1f58aea853b170448242978a9e153405e419f8b82067a148c2a501790a06112857e80032c7457780ff000109ee2fc86cb0b4100060af800102c109de21b843106462cba13ac5450a8e02f20ffc1ff160509c60fb827084e72d9c104427186b60f840a28a5b08c109b65ce825e84d711142c3810118cd099e531851084cb28fc1f0824d828a3082091c1230b65092e34d86970971001e00385b084930fa45948c7f090e2bea121c4ef09ca09ea11fcb690a59)) (q (ReplayFast.packedGroup 6 0xb320c1c1d90351046e4a287d10306046c49841838fa2247c49141738a8607fa0abc92f002104f664981728097012c5fd413182ae1f2a04cc0b9027a0a1404c8ba1158e0a9c068cb8f0b2e04c456780d08133298c0c180990b7a055a0c3c2fb080d061619d88a083071f3c143883a80e70fa425f82bb00e6072c1124175898628741b9415185e20c14112414f8286078a09ec13d0172053c0a885c502af0a1c41b4151850e20a20a7c13d01720d12029c14f00a61e2a0a7c1bd03821e4209ec2850b2104c6015825504f904b643185bd10bd04a61558499171d049e1b281b4822b106421d844b0f3d043e146828b0f21031e0638526821b071c00340fb86ce08b207bc5fd02c103c623c837a81d708ec2cb83b90b622e7c24582ac81cf0b9420040e5837a085a06ec4c3045d035e00380b985161a3205bc6fb063e0a8436f409b8996099a03fc34d038501ce1f4837680bf0fac02f4071854e0c42003c07100e62b1c0038c13035a06fc2e085c30ff221441298c2b0b460d342a188f0800f01c4153816b0b3e00442e0809b0a16001c374807f0e4902be0a2880a800f01c404081670b2600442cf8007091a08c428840738022067c0088071013601cc5d080fb0662094c2e087fd120222743bd88cb04e2238204dc01100e202462cf8085854e0f02039c5c1105501c603885bb00e62f943c7880701461b242e080850d46190c54f8860810b134c26782e30aca2bbc1c285a080e7064c042878f0b3e01cc04886a30c8609642b483d880e71fbc172807309a50246269809105ca1ed2048cb8505ca0c2a042c795103a1f5c40b82e5170a01ce3508681089e0b942b381e480e3004414e4053837e1f4a026c59f0a15011e2e08052804b0cf4259401180220a9c0264011802201c417d8505004a011c0268b8f055602dc05c8933093101c60388025076d01c60088505004a011c0268ac70556167c100855506920b14142805d8b82170c15488fd082e209a026c025010900a61a984dc804b004420980250a0a0042012c025008e167c0148ac7171e2e8407d853108e61f7c22681510652063425d891d09b205141d3402987ba00960088413004a00440238505156e0804563804c804b0044023804d0a0a0a9c08580fb158e165c2d28123070202bc05682410136265c1be89c7139227044e689b5138a078430740118b3e011c0088025005221a2012c011004a2e841b040298e1a21c41f3850f0052101a012c011008e01741b08b1d023e2bbc0708109004a00a202ec3f500230fc425e8011008e167c62c80e716d6017400883f100e6039402380d7158e059c62c84cb0b3e093c06e810b0b8203ac2778053080a27044e3892d13aa27144e8820f067201c203ac0f1021901ce02683f1097a00440238c5901ce2dac04882d715dd00a625e82d700ea039a008c02907e212f4039859b008e0e0407380110b3e1cb402ec2d7177100a61f884bd00e6166c023838101ce0a9c008859f04de08ec02e8bb9060e0b5c012810901ee00a420440f78b3e0fc40088073177212f42cd80470702039c18382d7004a042402382bf0b821c0a039c01100e603da05cc0b9164903de577809080e70fc40088047097a01d407380728123167c2dd85c117c6201c161809f11b22184129828880e71c1c16b4011808e0fc425e859b002201341538ac7171e0e04162807302fe13bc13c89970b86024451781e70f1102465d0805c809b167c09880908023011c1f8859b0b3e0a140088ac70702311436480f7097a1374277804d18a605d207bcb8f08e62b1c5d080fb097a137427782e318a606c40ab40e784aa03da03ac59b039e294410482070bce09cc0d980bb07ae171c212807480230fc425e82850b3e137417185bb17ca1704461886100221e12070cb1d023e0f9c60382cb0211034650f899b04f1030e2478b8e808f0344023859f01f2030c17d84bf05e61b841838225172a0ebc10283d70a8623ea068c59f01f20e6c061c0c3008e0eda066c1b10359030e07c80d105fe1b8417682250a0a011c25f80cd021e315c0708ab7049e02ac08580c306aa0acc5c78183078d030e04e86e1044a12fc073802b029e030a073c0e7030d043e06680f901a20bfc37082ed044a141425f810f056a0454093802b025a165c5c78183025104b60238084824f0b345fb8390822b03e406882ff0dc20bb411283530a0a12fc08a802b059a061c0d88126822b03e406882ff05da1b8425f8229019a08940238085054e09f2087c0cd01f203441a98505097e0b1415182a7021e0d8a066c2bd0199039e2cb8362819b0afc066809d01f2034417f86e105da08941a9834f097e039c20d8597158e0aac18b80af0afe152c08a82ae819b0afc07c86e101a204b4110809d06a60d3c28280e7021e165c563854b0199043e25f810e825b1b8425f80f905da0bfc112850500560b340c38397024f165c04f410f813e06c450e810383b60012068c10301f2307402384bf027a02741f883d101a2038457f8c5505ba16ec4ed812c81a303e42898c53021e0d241018c6d132e13bc1be81e7139227544e089c701a20b52087c6e118f60b140738a5304ea31b2081c2bd07e203e4629859f008e0f540d6859b097e06c411e82631725011e07c8047097e0c1c37082f305f6167c0938184808f040c2cf804701f207442828a4b07aa) (ReplayFast.packedGroup 6 0x6600c8108808309640b640198226167400c834708690066016801903d6044c2ce843501c20fcc12b81aa80330064089859d028e2992018c01b016a02cc05880a7158e141402c401b8272006c282850715de030c07c82a70b2e048c563824105560804298809909ba12d416f803100220edc02080cc806304dc60a81a1068606d403f401b854e135c09c80310036013c5908ac7171e030c2398507037202642828c2502d62ff41288149182a096431c8a59032e05fc3a987ed02561fda0cbc08f117e04ac473417f8b8a068447e88df0f8606c4576807f06b20e320a4c25101320edc62286c90c760964609403194e2311c2cb8225006215fc0d2814882730bfc1768225054e030c17682f70b2e141426a857f158e0aac09c816b048208fc2aa40a982fe02a2021c40f008602820c9c3471579062e143825e803f091c00f416f843a05ba06bc3610316035c2e084451195062e19680dd02f5035e2e082a506120cb413f84cb038e035a02fca3f025d002e02f800a82fb12340be8c5e802b00541a881ed03d226f2013c027002e07120c0c2f5081e0f2416d833281430284207417b82ca00420b9c5c1013d010632d8040817b161405e416d801a20da0b5c57d030104e61b78370821f041c1ef8145049a2dc449f409f94c6043c3d987cb013e06b4137816a821f1d2c3c881010f96043c2e1844f0f82027c06c879902721ef20b5c74b0f961ee422282b7021e1e440808c670f3105a61a081690b1e08d20b4c28f0469022e6098a63105102261ad814518ba24fc51f81690c7e18e432086a914b219142fe8a1908be2c340b0856b07c60f940fc81fb0116022428c83a10b95007625f801d060e0c5c07c8a49071a02ec1b641558b8200320a6c247026b06ec0b68c08825f298c42885c110a503ce1d1877281df171446b847507c2305404c885f0f0600e412640e39636004206ec2fb163e013c0504035809e00d205ec5890b1a236a05bc4c109b902be5398aa713210256046801f02c217f431540618332065c0b380810179014e09b831a8043150c0b380610b2603ba006c10f18262f94405800d103203cc41183df171e2e84239881f08760084364868908ba05143ac4051829a0042010cc450dbd003660980b7001a208c2dd8249107100362cf8be3001a035c3ac826f103e0f84010882b00a21a2c365810f18890146409813501ea02bc50c402181ae06e404c8c45033a1b2407a869d05ce2cdc417400d801a20ac01080f50b7620e456387d3101614c40fb805304950086028802100be04ba010c6fb00420bd43f380dc80a3170c41386fb00420adc40f809901e6208c18180510fce038c2d0882f0d921a240aa809503261b7a0aac6fb07120e2c1ac83cd142a064c23c883880a3014459a40e3801a20ac25b809901e6208c37d8021103e0f8415b80e2825f0034415809901e6208c37d8021103e0f8415b812f105e12dc0aa80e3901e1f9c18985a10d921b1c2b88685176e038c2398b8f107104be37d8021098608140ee812f02ab028459a412f8b36167c0b98be281bb003437d802105ea0bbc18180dd098608142cd81dd02e61b7a06ec2e301320adc2d086c90d3a20ac266882e80432bbc08f83e715ae0bbc06e80e0801b008440f8301025e003441183e101f21d6415b810f063e16843648689026b2cc4405835906bd04be01080f3063e008415b810f04f6208c01180ff06021d6402f8bfb010e02bc0b040f38b7620e406c8c1281df12f41e981df031628744d78a49025e108407740a9876a02f2050c10b021203cc203408f85f204d2041c21f010605ea035c9cd136a27044dd89c900d6271a02cc559079e1552007c77f1062040404c885b001e20c440083a912161dfc44f808d147e19042de85fd121a0584153816b028a238a007c85b1062094c05488ff011e1dfc04c8c3f153e18e4322800f03e628745f482950286051414d88e306d23204327846d0aea15f41fb8176801f023c42d809902aa238c02c80a1001e0da40a184650af615cc2958a8505363094141415590b6026454f863914b2023c3bf8145150a0554296835908be11cc2d38b8f1219055604c885b153e18fc34f80a911fe12d4267415183e60ec423040a9811e018c40087c70efe216c04c8737106206ec62786390c8a02a40f98b6917d22ae40a1814511c600341b48c8102a2193c236857507ee0a6c0bb40a98f8e02644008831189e18e452c81bb097e1cdc560800f06b2238c0a280a908c222ec1ed83e103962c6c4688b0502a9023e3e3885b1212200441880990362242a01dc08f039e00ec61e87d4839f1f1401d87fe837b167c1de8010835f170404dc761101e07440d7809914c6223c2dd889104de026c32186d30612311204dca630132223c04d80d70372040412f41af94c606bc447409b83a2026c44181bd05360264531888f0b7622442c085c3039e21fc011883d04de03fc1848c66839f298c0ea850e837b026c4418099039e12fc0e88301163600340dc81bd10f1074604c8a6303a2223a0e7c09914c6223c0e781d190d6100c20b41cf9112026c4418099004603fc3f0883d03ee070e5308a3e837b2a6c41e41b790e617045318874836b07dc3b88a3e8363091c0d4c1bb1231064e040823b02ce02f20bac175036d063617d80f88153041c0a280a917d62c22081cb690206))) (q (q (ReplayFast.packedGroup 6 0x2172047c00701ea1f240dd8802809f001c06c801d01ea1e0402788bc8107001c0b8407985e202da03bc46b003900361f4801c800f170400685c102e601dc0dd80b901c21b2431d8a9f0b76001c4304077800e201a039c0170a1d01c600b851080df029400e4067964a007202ec32700390166234801c80ab10e40004051832a1df442b85a5186623bc047801d00aa2334137809900a101562d28c33011e00741f08857105a0264080824d08e62e3a028c82d1172013e2cb810e809b041c49f404b917e001c461404780ce0002022c1c104bd010e06c848d010500ee06c801c802f01141e483c307960bd456b8a63008e2cd453484070aea010c00b805911f6071c0948b8f000e08e40c4803b0189011e0b282eb008a298c1e48ad7038a2c1412a81a500e223ea022cb3505fa0bd402480a080830eb419540059492001200eca63003a239c3fb88250b7a028c4278253104a02643df8067029900d6172831d01cd007600385bb0169000e03a80028037011c09b400194c606bc04c88110ec6000443682c30036165c43d810f107d0006133801b003a12fc41f809b10221d8c04c887b028a00d458d81b9153e18e432085c5018617f444083e1000206da01ac83f0fc61d8c4088099013621940b48c4f0c62007a00ec811107e1f8c04c809b111606c411a401b80ee07f2008c549024d002e00585930a860ad42d9400b94c6142c531850f158e141c04c801101aa02ac00586e1000e2e3c2d58031025201cc029838700f603cc5da81a080231b84008854b01522e3a008c00b00220a9c2db84930335004658b8c6d023a011415a85b680171b840cc80ea800f001c0278011003600745d080310132002c3f480408017008c01a800a8083167c02e4027845a122457182b505b100760038011003a029c00384bd009e004400d801d0016167c09580510a1d002e07181570602002a00ec01b000e0044582801d14fa008a00eca730036001c0088597009e060c0e283050095006e00380110b3e008404c80e1158e1b242a583990c7606e45828b6300360104038401b800e00842cf80110dc203ec00d850e8023001c01380110372167c04c8ba1003a013406b8054809b009c5d0804f0b2e001c008801d030609a4026401d800e009c5d080e5054e0aac0088597009e01bc091801d015d01be5d08ac7171e0a9c059824114e62c140bb857d18020892013c04f000e00441c98a73062e009c0dc80990212035c00d840a80ab011c03c404d94e60c5a003c091009a0a9c0378055091a170c2e0819f000e1fe2020c2510b82010202acc430132043402a8935170d015604c810d0b2616cc2a6806f02ce013c62182970446044402a89ef026608b456b85c1027204bc4768447116d04e6003815a8267310c027821b078d04be3bd800d082e22da092c08102ce164c1e68227091a03b2027c099171e123c06c80e10d9218ec092804f1651049606c812501c1013e07f804e8257035c05c8c45024b1b24154867b0b3e049447e8321182504262c08108814f167c07280a6809f170c027411f87c2030a08ac3eb05c1044e4248a648213304c0bc83a481cb03940aa80e10d9218ec04c8113002206e4084411381ca14140aa8113023e04540dd87dc823f05540728113023e17043d981bb0fd5047e25e81130372137418282e30a0a06f40aa80e10d9219ec04c8417097a0ff452683db0dc608ba089c0e502aa026407086c90c76042654f825f0b8204ca072c155097a038c07086c90c7606e404c825f153e1704080875c81c3170c2e0859f0132038447d8c45054a115404d87f90062001c47640e18b8202642dd80e1056e168406b838506460c241738ac7055608ec0c0854b021a1b8411840e18b7617045d080e5089e0382072c0990b7617045d085a1001a30e4070c8c100332c7408f801915dd02265d088fc80bf017c044401380be004a066c12f0b860682041c48b0105030e3228a59028a0544586401f8376007a051c0b50186028c53188e68147028c4118099109a2e84462826b0ee9028e2e188dc80a3014405180110af615cc26080fd13d60c62061c0c314c6074c05a85c10e4e1fdc3df8099158e213c0d888e50a96171446f823b01d6066410d40c394c6170441240b591d2298c47540b191ca1e0442e8c6311a9029e0ae850a81472f9c008408f920e0364477407b902a1d6c04687d480f317040b682b704d901de06c82c280bf017c04787330df201dc0df809e80ef023c37c809900f201ec053405f80be02c404780a30e461be4373807702f61c52058c099011e01e403d81b90df2029e5f487048147017c05180d9011e170c39540a380be16ec2e08744811f170402f407d83761b1203bc07900fa01dc343406580ca08ca02fca630dd6023c39d873f0dee017c38c86ff00f201dc03d8b0f0bf618a4354851d0429017e37586f7011e1cec051873500f201f403b807b0dfe1c2c14c86470c5219bc354805f042e0cdc28f40a3811e1cec37b8b0b0d6218b4378807700f60392047c6ff0dd61bdc03c807700f61c2c5ed86470c9218a433785fd17ae2c3c39a871900be0cd407c405f85c601f403b807b17ae1cd41bf83010e21001e2e184cb0132022c0e080a30d92017c2e0859f038e023c15284550ea2001a02fc0990b420b1c2b28b80802f005c0a5405985460a42027c05f0115) (ReplayFast.packedGroup 6 0x447e800101322ed406640018006000400583c9095e11cc208803b0296002404c801b004a01fc12680b0804b000c1e4803b01322de43a38b750cfe0d642b6869f01fa0e0c58880508017000420880090036042c2cb8003095a12cc1e68043091a009401d82a7078a2e7c08d892d02a6266c5cd8047160a08dc03540018012104400585970036042c057802d144e27540008be112590006000819313a205c44e7402d857216d2005c003079212ac239818f0076002400d810b13aa00b4005804a805b127c04c8375176a2de43a386790d060d641c78a590be217fc32180fd14aa04fc0a08051019601140cc86730be617745a1809302c5002e004801b00060f2408589d50956122c2cb813902de15844e44009882202640018033018210f401d89b9031e006c03f8c5d0161001e0a785b48007001c24f815d000e1714005802d04a60024086815101c6012c046802f009e000c01a8050805f043400580e3011a00b40fb809f003b01f40b5400b800e127c0b24009800e127c0ae8007007200b404c8019000e127c1d98a3f02ca03bc3208191001a06842fe8159180e057c5638079028613dc00e4007800e04dc06b82a1000e043406b803b005a05b4129812f07c2038c07a808d028a09c4563806d02c2013c2a185f70186142a003c099000e013c0168009011603840bb80e4801300b4027803b00da00240fb800b023a026c03d81d70bf618a435482150aba286a005c02d03ee01b401d8a3f038618fc14d86a900d2003c61185311436014a004c06d007600b40508123028e017c0794007813200b40058253005e0384003805101a60b9c0074007801600bc09d84bf0062001c004800d039601e2003c0e1021203ec0468007000500c6005802f01c200b4020812901ca094c12381350062011a020c00b005e042401683e101f603840618625003e0392017c02d007601b451f863f0c72190431485d314b217f4173850b158e2e3c5d0853108e600bc07f81d706ae023c12381bb0ac628541bc8218805f041c08f81108017022c042806d0076002c016809b00f6000c0a2801902c2049c2fb83e114b227e422e40038b2e12fc04e8002805b02dc05a80eb015206ec0598099019a01b412f863f0c52007c0554009801a12fc0e58019005e00b40c0811500120102030c17b017d00d60e082e504ba15bc3208681006900e62e2803880ab0a64027403784a609645f4863f02860514314800d042e00740468183021900ae2d8854d01d900a65f184cb02920574285812500c212ca008c01108e60672008c0a102ba05b4008800f0a0a0204014826f01be024401b81b9048e0c940ba804f133e189c023861702e500a60ae8011001e02042c9803b01ce00a402a8359019205541c084bd0b2600ec0a4812500da05f404d807502a605144d840118142057401d816d012e00a4008804f00d21abc347845d028a026a008c03b01ce00a42cb814900c6004425f805506b207bc0d1802b004e061202ac03b0292116c34586910cfa17fc116806d0136049c1ff8a6705a6015204bc4df00e5022600681190b36130c0e581a30302081203cc5970501014e091810d014a04740bb80b6806f29cc03c402987be02240a540158252171409740058a1601b425f8005031a0e6407c8029013a323c08580530582040c00a8156800b142c25f80f705ee001401b80ad012d03de285809d01bb0374068c05301a204f204ac0f7023a0244050816d048e025207bc25f0c82034407b410182fe12aa07fc0f3016a099405140d186ba02340ad40af8132042c06089ca80db01b4531801a814f06ec186406d94c6029c03680ff054e2b1c58e80d080db0afc03640a7814e00e2036c0ff081e12cc256806d07da046a053c5bd015e040405341a1801a10220cfc18303de007402c802b134906765c78be2833705ec0b3807683330cbc1dd4197865e0ba20cac32f0629000619c800083270cfc000418988ae12720c2c45707f1054e22b8152803b11bc00e418386d200720c0c36b003905fe242801c82f70fbc00e4135813204d2021c4890085015e04c8056802302ec0084179813206a20bbc099036105ce04c81f0822b0bcc08a4171859e064a0b5c099189d0536143814c82d32ccc00e4167891e0072003c0070c0d0146003805082cb001c1ca407b800e01ea098c007026103be00380ee82bb001c60a4053800e014a007c007001d056e003818482af001c1df4155800e3122096c0070259054600389108073001c01c40cf800e033a0a5c007186d05260038700828f001c37a413b800e1cc209cc0070e3504de00387408267001c458412f800e235a095c007109504a600388c8824f001c4104123800e1f9208ec007102904460038898821b001c4504109800e226a083c0070ec903ee003877881eb001c3c140f3800e1d5a075c0071019039e003881a81cb001c3e140e3800e2012070c0070ff50366003880881af001c47c40d5800e2452062c007114902e600388da816f001c42040b5800e1f6a059c00710bd02c60038846815f001c41d40ab800e1d7a054c0070f35029e0038786814b001c3d540a3800e1fca050c0070fa9026e003875a8123001c3c9408f800e1dca03fc0070ed9013e3a4807f000e03d43c080d9003a023c04c810104be18e452c804f04de2174058813b18b9013e0038099009e)) (q (ReplayFast.packedGroup 5 0x140048007009e166c08c827301c604dc0b680b3013e003c0bc81f7030e0b5c122801d008e019c04386ad17221ce2003c00509860024000800b001a23ec03680990b3615fc071813702da02cc04f8089033e073407a81bb038e001c04a803713260a4c130899480132f8c0028011009e130c000800b001a23ec036819f01320d74186813d0012056a008c51306ba0c3400a812c801f014404f80570165002e1ae801102b623ec04c800f07c201b45f180a7061a04f4096825f049a18fc23c861901aa06ec0008017048e002a008c09911f601b41ba8be3014e04b409e81450129003e00080190105001e071810d011a03d2002c0010a16143c17d8017000e001429880cf097e06346368b1714e62a9c0d3884900ce072405d8362800b143c003800f0aa20014008400f8a1e0004003850b001e23ec00b8b1f00920192007c0010a1e142c0038013001e0d2c47d8019030e0a7c25540138002143c00b800701ba142a008c00711f5003e000850f002e001c285800f00320e7c02784bb00220364051812301e205a2008c00f0002142c1cf804f0976143c00c8007017a004428d86ab0d621a9c31684e30026006c5f180a70425006e000850b073e013c00784bb0a361aac31e8007042223ec5f1830d00da062a009c04f0a361ac43168999002626840f0830c8027091410a401185f6132c00c83fb03e607d400d89991346269c01f820b00b60b240cb89a10caa2aac55b8659002603a400889a9073a065420e81171309004600c801080370bec265801907f6083c1068a03140a27fc01e82c915562adc0cb86550cb2281c0908a09002306240b4400b808e05ca003c00100e6000a000c00117c6000400180eb002200a402840018002001c0964009837630b400f4007800e00042de80d90002006c04c800711f60c34129825b0c7e18a42de88c316ea02e409e801f018a00ac023814c800f001c06b85bf0015001e012800902da012c07a80990166038c0368137147e18e43228bb5025e009c016800702f605fc027830f00ed00b632283df028a030c02a402b879226e4080818f01b50026012804b001202cc097816d02622ed2004c50b005601740bf8008805703d402580b30a1616640b6813707be051401684730fe200ac04c80d50b4e0132016c0f502da01b4098824c804b000c47d81cd01a10056027817717c5002e06a800102d900260bd807700b2119413b4007897e060c0378ac103de031c0d980608003001c5d080070076000404c8597025604cc087808e800f23f40008597019a041404c8a3f0c72191400a8007020a026451f86410d022df408780fa800f059c003819a8003) (ReplayFast.packedGroup 1 0x298c0008005000e000c004800b0b2612f408980228017001c00180710001002600380030002005c00280210a21001e000800b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17965 : (runProg 6 (evenMask 217) (s17965,get4 s17965 0) p17965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h96 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s17965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5305 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1049,(R Z7527 u108 108),Z1049,Z1049⟩,(R (R Z2161 u46 46) u58 58),Z3469⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5691,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u91 Z1392 91),Z2426,Z3713⟩,⟨⟨(R u12 Z452 12),(R Z5857 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1755,Z2659,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z742 71),Z6898,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1951,Z3018,(R Z5052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5388 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),Z2226,Z3522⟩,⟨⟨(R u7 Z306 7),(R Z5750 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1579 u27 27),Z2459,Z3782⟩,⟨⟨(R u12 Z551 12),Z6732,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1799,Z2757,Z4614⟩,⟨⟨(R u1 Z817 1),Z6991,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1997 7),(R (R Z3095 u52 52) u58 58),(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5540 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1174 71),Z2250,Z3569⟩,⟨⟨(R u7 Z335 7),(R Z5787 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 (R u94 Z1646 94) 96),(R u121 Z2541 121),Z3830⟩,⟨⟨(R u12 Z572 12),(R Z6775 u108 108),(R u12 Z572 12),(R u12 Z572 12)⟩,Z1833,Z2851,(R Z4724 u120 120)⟩,⟨⟨Z882,(R Z7091 u108 108),Z882,Z882⟩,Z2055,(R u64 (R u62 Z3275 62) 64),(R (R Z5175 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5585 u93 93) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1368 91),(R (R Z2320 u46 46) u61 61),Z3649⟩,⟨⟨(R u71 Z368 71),(R Z5825 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1706,Z2632,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6844 u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1895,(R u64 Z2898 64),(R (R Z4999 u78 78) u120 120)⟩,⟨⟨Z971,Z7237,Z971,Z971⟩,(R u57 Z2095 57),Z3382,(R (R Z5255 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5312 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z7565,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3495⟩,⟨⟨Z262,(R Z5702 u120 120),Z262,Z262⟩,Z1409,Z2433,Z3735⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5864,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z1760,(R (R u116 Z2713 116) u120 120),(R Z4414 u93 93)⟩,⟨⟨(R u71 Z749 71),Z6922,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1975 u110 110) u118 118),(R u57 Z3029 57),(R (R Z5066 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5401 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1145 7),Z2233,Z3531⟩,⟨⟨(R u71 Z319 71),Z5754,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1588 96),Z2489,Z3801⟩,⟨⟨(R u12 Z555 12),Z6737,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1815,(R (R Z2767 u118 118) u125 125),(R Z4662 u120 120)⟩,⟨⟨(R u65 Z845 65),Z7035,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2013 71),Z3231,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5556 u93 93) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1203 u32 32),(R u12 Z2255 12),Z3595⟩,⟨⟨(R u7 Z340 7),Z5800,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1663 1),(R u121 Z2551 121),Z3859⟩,⟨⟨Z620,Z6795,Z620,Z620⟩,Z1848,Z2865,Z4730⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7124 u108 108),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2067,Z3318,(R Z5188 u84 84)⟩⟩,⟨⟨⟨Z164,Z5665,Z164,Z164⟩,(R u91 Z1373 91),(R (R Z2342 u110 110) u125 125),Z3665⟩,⟨⟨Z387,(R Z5836 u120 120),Z387,Z387⟩,Z1736,(R u116 Z2643 116),(R (R Z4112 u78 78) u120 120)⟩,⟨⟨(R u7 Z713 7),Z6886,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1905,(R u57 Z2941 57),(R Z5013 u78 78)⟩,⟨⟨Z976,(R Z7261 u108 108),Z976,Z976⟩,(R u121 Z2115 121),Z3388,(R Z5270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5361 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z7639 u108 108),Z1088,Z1088⟩,Z2189,Z3503⟩,⟨⟨Z269,(R Z5706 u120 120),Z269,Z269⟩,Z1458,Z2441,Z3741⟩,⟨⟨(R Z519 u27 27),(R Z5870 u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1765,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4547⟩,⟨⟨(R u12 Z771 12),(R Z6942 u108 108),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u7 Z1984 7),(R u121 (R u91 Z3048 91) 121),(R (R (R Z5085 u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5410 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1158 71),(R Z2237 u108 108),Z3546⟩,⟨⟨(R u71 Z324 71),Z5759,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u96 (R u94 Z1633 94) 96),(R (R Z2505 u108 108) u128 128),Z3809⟩,⟨⟨(R u12 Z560 12),Z6749,(R u12 Z560 12),(R u12 Z560 12)⟩,Z1819,Z2825,Z4668⟩,⟨⟨(R u65 Z853 65),Z7056,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2021 71),(R (R Z3258 u125 125) u128 128),(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5569 u93 93) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1235,(R u12 Z2260 12),Z3613⟩,⟨⟨(R u7 Z344 7),Z5809,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1692 65),(R (R Z2585 u54 54) u58 58),Z3863⟩,⟨⟨(R Z647 u78 78),(R Z6802 u108 108),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1857,(R Z2872 u120 120),(R (R Z4925 u78 78) u86 86)⟩,⟨⟨Z917,(R Z7154 u108 108),Z917,Z917⟩,(R Z2077 u120 120),Z3328,(R (R Z5198 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5673,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u91 Z1381 91),(R Z2347 u125 125),Z3689⟩,⟨⟨(R u65 Z421 65),(R Z5844 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1744,(R u116 Z2647 116),(R Z4183 u84 84)⟩,⟨⟨(R u7 Z720 7),Z6890,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1922,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5026 u78 78) u120 120)⟩,⟨⟨(R Z996 u52 52),(R Z7407 u108 108),(R Z996 u52 52),(R Z996 u52 52)⟩,(R u121 Z2123 121),Z3439,(R (R Z5282 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5379 u90 90) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1102 u30 30) u54 54),Z2200,Z3512⟩,⟨⟨(R Z295 u78 78),Z5723,(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R Z1472 u30 30) u61 61),Z2449,Z3763⟩,⟨⟨(R u12 Z547 12),Z6717,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1789,(R (R Z2740 u54 54) u61 61),Z4583⟩,⟨⟨(R u96 Z804 96),Z6958,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u7 Z1992 7),(R u121 Z3058 121),(R (R (R Z5112 u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5416 u90 90) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2244,Z3563⟩,⟨⟨(R u71 Z331 71),Z5777,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1638 96),(R u57 Z2512 57),Z3823⟩,⟨⟨(R u12 Z564 12),Z6753,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1825,Z2834,(R Z4712 u120 120)⟩,⟨⟨Z864,Z7072,Z864,Z864⟩,Z2042,(R Z3263 u125 125),(R (R Z5162 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5576 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1310 u30 30) u58 58),Z2310,Z3642⟩,⟨⟨(R u71 Z364 71),(R Z5815 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1700 65),Z2596,Z3875⟩,⟨⟨Z654,Z6819,Z654,Z654⟩,Z1871,(R Z2876 u120 120),(R (R (R Z4949 u78 78) u90 90) u120 120)⟩,⟨⟨(R Z943 u27 27),Z7188,(R Z943 u27 27),(R Z943 u27 27)⟩,(R Z2082 u120 120),Z3357,(R (R (R Z5232 u86 86) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5684 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u91 Z1388 91),Z2413,Z3707⟩,⟨⟨(R u65 Z428 65),(R Z5850 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1751,Z2652,(R (R Z4303 u90 90) u120 120)⟩,⟨⟨(R u71 Z733 71),Z6894,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1928,(R u121 Z2961 121),(R Z5040 u78 78)⟩,⟨⟨Z1038,(R Z7508 u108 108),Z1038,Z1038⟩,Z2131,Z3454,(R (R Z5295 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5308 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z7545,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R (R Z2162 u46 46) u58 58),Z3470⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5695 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1393 91),Z2427,Z3715⟩,⟨⟨(R u12 Z453 12),(R Z5860 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1756,Z2665,(R Z4408 u93 93)⟩,⟨⟨(R u71 Z745 71),Z6900,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1971 u110 110) u118 118),(R u57 Z3019 57),(R (R Z5054 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5394 u90 90) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1139 7),Z2228,Z3524⟩,⟨⟨(R u7 Z314 7),(R Z5751 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u96 (R u91 Z1584 91) 96),(R u64 Z2462 64),Z3783⟩,⟨⟨(R u12 Z552 12),Z6733,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1805,Z2758,(R Z4639 u120 120)⟩,⟨⟨(R u1 Z823 1),Z7015,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2007 71),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5135 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5542 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1175 71),(R u12 Z2251 12),Z3570⟩,⟨⟨(R u7 Z336 7),Z5788,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 Z1649 96),(R u121 Z2544 121),Z3835⟩,⟨⟨Z599,Z6779,Z599,Z599⟩,Z1836,Z2862,(R Z4726 u120 120)⟩,⟨⟨Z887,Z7096,Z887,Z887⟩,Z2057,(R u64 (R u62 Z3276 62) 64),(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5586 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1369 91),Z2332,Z3651⟩,⟨⟨(R u71 Z369 71),Z5830,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1712,(R Z2635 u52 52),(R Z4088 u78 78)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6852 u108 108),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1897,(R (R Z2901 u52 52) u54 54),(R Z5000 u78 78)⟩,⟨⟨Z972,Z7241,Z972,Z972⟩,(R u57 Z2100 57),Z3384,(R Z5256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5337 u90 90) u93 93) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,Z7578,Z1077,Z1077⟩,(R (R Z2186 u108 108) u122 122),Z3498⟩,⟨⟨Z265,Z5703,Z265,Z265⟩,(R u12 Z1410 12),Z2435,Z3737⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5866 u120 120),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,Z1761,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z4415 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z6928 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1976 u110 110) u118 118),(R u57 Z3030 57),(R (R (R Z5070 u84 84) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5405 u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1146 7),Z2234,Z3533⟩,⟨⟨(R u71 Z320 71),Z5756,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1589 96),(R (R (R Z2501 u108 108) u110 110) u128 128),Z3805⟩,⟨⟨(R u12 Z556 12),Z6738,(R u12 Z556 12),(R u12 Z556 12)⟩,Z1816,(R (R Z2769 u118 118) u125 125),(R Z4663 u120 120)⟩,⟨⟨(R u65 Z847 65),Z7038,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2016 71),Z3254,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5557 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1205,Z2256,Z3609⟩,⟨⟨(R u7 Z341 7),(R Z5804 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1666 1),Z2560,Z3860⟩,⟨⟨Z621,Z6796,Z621,Z621⟩,(R u116 Z1850 116),Z2866,(R (R (R Z4918 u78 78) u84 84) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7133 u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2069,Z3319,(R (R Z5190 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5669 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u91 Z1375 91),(R (R Z2344 u110 110) u125 125),Z3666⟩,⟨⟨(R u1 Z398 1),Z5837,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1740,(R u116 Z2644 116),(R Z4115 u78 78)⟩,⟨⟨(R u7 Z714 7),Z6887,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1914,(R u57 Z2945 57),(R (R Z5018 u78 78) u120 120)⟩,⟨⟨Z978,Z7295,Z978,Z978⟩,(R u121 Z2117 121),Z3390,(R (R Z5274 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5370 u90 90) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7693 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2194,Z3505⟩,⟨⟨Z270,Z5707,Z270,Z270⟩,Z1461,Z2443,Z3754⟩,⟨⟨(R u91 Z535 91),Z5871,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1773,Z2719,(R Z4578 u120 120)⟩,⟨⟨Z773,Z6949,Z773,Z773⟩,(R u7 Z1986 7),(R u121 Z3055 121),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5412 u90 90) u120 120),Z35,Z35⟩,(R u71 Z1161 71),(R Z2238 u108 108),Z3547⟩,⟨⟨(R u71 Z325 71),(R Z5771 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u96 (R u94 Z1634 94) 96),(R (R (R Z2506 u108 108) u110 110) u128 128),Z3818⟩,⟨⟨(R u12 Z561 12),Z6750,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1820,Z2826,(R Z4683 u120 120)⟩,⟨⟨(R u65 Z854 65),Z7058,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2022 71),(R (R Z3259 u125 125) u128 128),(R (R Z5154 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5570 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R u12 Z2261 12),Z3620⟩,⟨⟨(R u71 Z361 71),(R Z5811 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1694 65),(R (R (R Z2586 u52 52) u54 54) u58 58),Z3864⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6808,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u116 Z1860 116),(R Z2873 u120 120),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R Z938 u27 27),Z7158,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2078,Z3335,(R (R (R Z5205 u86 86) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5677 u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u91 Z1384 91),Z2401,Z3690⟩,⟨⟨(R u65 Z422 65),Z5845,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1746,(R u116 Z2648 116),(R (R Z4244 u86 86) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6891,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1923,(R u121 Z2955 121),(R Z5027 u78 78)⟩,⟨⟨Z1023,(R Z7449 u108 108),Z1023,Z1023⟩,(R u121 Z2125 121),Z3443,(R Z5283 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5380 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,Z2206,Z3517⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5736,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1553,Z2451,Z3775⟩,⟨⟨(R u12 Z548 12),Z6719,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1790,(R (R Z2741 u54 54) u61 61),Z4584⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z6976,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,(R u7 Z1993 7),(R u121 (R u91 Z3059 91) 121),(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5417 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),Z2245,Z3564⟩,⟨⟨(R u71 Z332 71),Z5781,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1640 96),(R u57 Z2518 57),Z3824⟩,⟨⟨(R u12 Z565 12),Z6754,(R u12 Z565 12),(R u12 Z565 12)⟩,Z1827,Z2836,Z4715⟩,⟨⟨Z875,(R Z7078 u108 108),Z875,Z875⟩,Z2052,(R u64 (R u62 Z3265 62) 64),(R Z5168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5579 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1311 u30 30) u58 58),(R (R Z2316 u46 46) u61 61),Z3644⟩,⟨⟨(R u71 Z365 71),Z5816,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1701 65),(R u116 Z2602 116),Z3881⟩,⟨⟨Z657,Z6829,Z657,Z657⟩,Z1879,Z2877,(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R u91 Z954 91),(R Z7198 u108 108),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2083,Z3359,(R (R Z5233 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5685,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u91 Z1389 91),Z2417,Z3708⟩,⟨⟨(R u65 Z431 65),(R Z5851 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1752,Z2655,(R (R Z4304 u90 90) u120 120)⟩,⟨⟨(R u71 Z736 71),Z6895,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1931,(R u121 Z2962 121),(R (R Z5044 u78 78) u120 120)⟩,⟨⟨Z1041,Z7512,Z1041,Z1041⟩,Z2136,Z3455,(R Z5296 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5310 u86 86) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u86 86),Z7551,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2171,Z3472⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5698,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1394,Z2428,Z3716⟩,⟨⟨(R u12 Z456 12),(R Z5861 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1757,(R u116 Z2695 116),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6916,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1973 u118 118),(R u57 Z3020 57),(R (R Z5055 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5395 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1141 7),Z2230,Z3527⟩,⟨⟨(R u7 Z317 7),Z5752,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u96 (R u91 Z1585 91) 96),Z2463,Z3786⟩,⟨⟨(R u12 Z553 12),Z6734,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1813,Z2761,(R Z4640 u120 120)⟩,⟨⟨(R u65 Z840 65),Z7017,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2010 71),Z3211,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5548 u93 93) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u12 Z2252 12),Z3589⟩,⟨⟨(R u7 Z337 7),(R Z5793 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u96 Z1657 96) u128 128),(R u121 Z2548 121),Z3854⟩,⟨⟨Z609,(R Z6789 u108 108),Z609,Z609⟩,Z1845,Z2863,(R Z4727 u120 120)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z7103 u108 108),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2058,(R u64 (R u62 Z3278 62) 64),(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5661,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u91 Z1370 91),Z2334,Z3661⟩,⟨⟨(R u71 Z370 71),Z5833,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1729,(R u116 Z2640 116),(R (R Z4110 u78 78) u120 120)⟩,⟨⟨(R u7 Z707 7),Z6884,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1900,(R u57 Z2939 57),(R Z5010 u78 78)⟩,⟨⟨Z973,(R Z7244 u108 108),Z973,Z973⟩,(R u57 Z2102 57),Z3385,(R Z5266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5338 u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z7584 u108 108),Z1079,Z1079⟩,(R (R Z2187 u110 110) u122 122),Z3500⟩,⟨⟨Z267,Z5704,Z267,Z267⟩,(R u12 Z1414 12),Z2437,Z3738⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5868,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1762,(R (R u116 (R Z2715 u84 84) 116) u120 120),Z4488⟩,⟨⟨Z754,Z6934,Z754,Z754⟩,Z1977,(R u57 Z3032 57),(R (R Z5071 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5406 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),Z2235,Z3534⟩,⟨⟨(R u71 Z321 71),Z5757,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1597 91),(R (R (R Z2503 u108 108) u110 110) u128 128),Z3806⟩,⟨⟨(R u12 Z557 12),(R Z6744 u108 108),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1817,(R (R Z2770 u118 118) u125 125),(R Z4664 u120 120)⟩,⟨⟨(R u65 Z849 65),Z7043,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2018 71),Z3255,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5563 u93 93) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1207 u32 32),(R u12 Z2257 12),Z3610⟩,⟨⟨(R u7 Z342 7),Z5805,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1672 1),(R (R (R Z2581 u52 52) u54 54) u58 58),Z3861⟩,⟨⟨Z625,Z6799,Z625,Z625⟩,(R u116 Z1854 116),Z2868,(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z7141 u108 108),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2071,Z3322,(R (R Z5191 u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5670,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u91 Z1377 91),(R (R Z2345 u110 110) u125 125),Z3670⟩,⟨⟨(R u65 Z415 65),(R Z5840 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1741,(R u116 Z2645 116),(R Z4144 u84 84)⟩,⟨⟨(R u7 Z716 7),Z6888,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1919,(R u57 Z2946 57),(R Z5019 u78 78)⟩,⟨⟨Z982,Z7297,Z982,Z982⟩,(R u121 Z2119 121),Z3425,(R Z5275 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5371 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1100 u30 30) u54 54),Z2196,Z3506⟩,⟨⟨Z286,Z5708,Z286,Z286⟩,(R (R Z1469 u30 30) u61 61),Z2444,Z3756⟩,⟨⟨(R u91 Z538 91),(R Z5872 u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1787,Z2735,(R Z4579 u120 120)⟩,⟨⟨(R Z782 u32 32),Z6950,(R Z782 u32 32),(R Z782 u32 32)⟩,(R u7 Z1987 7),(R u121 Z3056 121),(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5413 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1163 71),(R Z2239 u108 108),Z3550⟩,⟨⟨(R u71 Z326 71),Z5772,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u96 (R u94 Z1635 94) 96),Z2507,Z3821⟩,⟨⟨(R u12 Z562 12),Z6751,(R u12 Z562 12),(R u12 Z562 12)⟩,Z1822,Z2827,Z4687⟩,⟨⟨(R u65 Z856 65),(R Z7064 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2023 71),(R (R Z3260 u125 125) u128 128),(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5574 u93 93) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 (R u91 Z1276 91) 121),(R u12 Z2262 12),Z3632⟩,⟨⟨(R u71 Z362 71),Z5812,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1695 65),(R u116 Z2589 116),Z3866⟩,⟨⟨(R Z651 u93 93),(R Z6814 u108 108),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u116 Z1863 116),(R Z2874 u120 120),(R (R (R Z4934 u78 78) u86 86) u120 120)⟩,⟨⟨Z940,(R Z7163 u108 108),Z940,Z940⟩,(R Z2079 u120 120),Z3351,(R (R Z5206 u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5678,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u91 Z1386 91),Z2402,Z3691⟩,⟨⟨(R u65 Z424 65),(R Z5847 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1749,(R u116 Z2649 116),(R Z4245 u86 86)⟩,⟨⟨(R u7 Z723 7),Z6892,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1924,(R u121 Z2956 121),(R (R Z5033 u78 78) u120 120)⟩,⟨⟨Z1030,Z7491,Z1030,Z1030⟩,(R u121 Z2126 121),Z3446,(R (R Z5289 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5381 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1132 7),Z2207,Z3519⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5740 u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R (R Z1574 u27 27) u32 32),Z2453,Z3776⟩,⟨⟨(R u12 Z549 12),Z6720,(R u12 Z549 12),(R u12 Z549 12)⟩,Z1791,(R (R Z2743 u54 54) u61 61),Z4595⟩,⟨⟨Z811,(R Z6978 u108 108),Z811,Z811⟩,(R u7 Z1995 7),(R u121 (R u91 Z3060 91) 121),(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5529 u93 93) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),(R u12 Z2246 12),Z3566⟩,⟨⟨(R u71 Z333 71),Z5784,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u96 (R u94 Z1643 94) 96),(R u121 Z2535 121),Z3825⟩,⟨⟨(R u12 Z566 12),Z6755,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1829,Z2848,(R Z4722 u120 120)⟩,⟨⟨Z877,Z7082,Z877,Z877⟩,Z2053,(R u64 (R u62 Z3266 62) 64),(R (R Z5169 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5582 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2318 u46 46) u61 61),Z3645⟩,⟨⟨(R u71 Z366 71),(R Z5820 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1703 65),(R (R Z2611 u118 118) u122 122),(R Z3903 u84 84)⟩,⟨⟨Z663,(R Z6835 u108 108),Z663,Z663⟩,Z1893,(R u64 Z2887 64),(R (R (R Z4976 u78 78) u93 93) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z7211 u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u57 Z2086 57),Z3373,(R Z5248 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5689,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u91 Z1390 91),Z2423,Z3710⟩,⟨⟨Z436,Z5852,Z436,Z436⟩,Z1753,Z2656,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z739 71),Z6896,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1937,(R u121 Z2963 121),(R Z5045 u78 78)⟩,⟨⟨Z1044,(R Z7518 u108 108),Z1044,Z1044⟩,(R (R Z2157 u46 46) u58 58),Z3456,(R (R Z5300 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5311 u86 86) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z7563 u108 108),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3473⟩,⟨⟨Z247,Z5701,Z247,Z247⟩,(R u12 Z1408 12),Z2430,Z3733⟩,⟨⟨Z459,Z5862,Z459,Z459⟩,Z1758,(R u116 Z2706 116),(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u71 Z748 71),Z6920,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1974 u110 110) u118 118),(R u57 Z3021 57),(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5400 u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1143 7),Z2232,Z3530⟩,⟨⟨(R u71 Z318 71),Z5753,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u96 (R u91 Z1586 91) 96),Z2472,Z3787⟩,⟨⟨(R u12 Z554 12),Z6735,(R u12 Z554 12),(R u12 Z554 12)⟩,Z1814,(R (R Z2766 u118 118) u125 125),Z4644⟩,⟨⟨(R u65 Z843 65),Z7021,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2012 71),(R u64 Z3221 64),(R Z5137 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5549 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,Z2254,Z3594⟩,⟨⟨(R u7 Z339 7),(R Z5799 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1659,(R u121 Z2550 121),Z3858⟩,⟨⟨Z615,Z6794,Z615,Z615⟩,(R u116 Z1847 116),Z2864,(R Z4728 u120 120)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z7114 u108 108),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,Z2061,Z3317,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5663,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u91 Z1372 91),Z2336,Z3663⟩,⟨⟨Z386,(R Z5835 u120 120),Z386,Z386⟩,Z1735,(R u116 Z2642 116),(R (R Z4111 u78 78) u120 120)⟩,⟨⟨(R u7 Z710 7),Z6885,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1903,(R u57 Z2940 57),(R Z5012 u78 78)⟩,⟨⟨Z975,(R Z7253 u108 108),Z975,Z975⟩,(R u121 Z2112 121),Z3386,(R Z5268 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5360 u90 90) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z7593 u108 108),Z1082,Z1082⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3501⟩,⟨⟨Z268,(R Z5705 u120 120),Z268,Z268⟩,(R u96 (R u91 Z1427 91) 96),Z2439,Z3739⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5869 u120 120),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,Z1763,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z4544 u120 120)⟩,⟨⟨Z758,Z6936,Z758,Z758⟩,(R u7 Z1981 7),(R u121 Z3045 121),(R (R Z5072 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5409 u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1149 7),(R Z2236 u108 108),Z3545⟩,⟨⟨(R u71 Z322 71),(R Z5758 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1598 91),(R (R Z2504 u110 110) u128 128),Z3808⟩,⟨⟨(R u12 Z559 12),Z6748,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1818,(R Z2771 u125 125),Z4666⟩,⟨⟨(R u65 Z851 65),(R Z7049 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2019 71),Z3257,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5564 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1231 u84 84) u86 86) u120 120),(R u12 Z2258 12),Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5808 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1689 65),(R (R (R Z2582 u52 52) u54 54) u58 58),Z3862⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6800,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u116 Z1856 116),Z2869,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z7148 u108 108),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2074,Z3326,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5671,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u91 Z1379 91),(R (R Z2346 u110 110) u125 125),Z3675⟩,⟨⟨(R u65 Z418 65),Z5841,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1743,(R u116 Z2646 116),(R Z4176 u84 84)⟩,⟨⟨(R u7 Z719 7),Z6889,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1920,(R u57 Z2947 57),(R Z5021 u78 78)⟩,⟨⟨Z987,(R Z7303 u108 108),Z987,Z987⟩,(R u121 Z2121 121),Z3427,(R Z5276 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5372 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1101 u30 30) u54 54),Z2198,Z3510⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5715,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R (R Z1470 u30 30) u61 61),Z2446,Z3757⟩,⟨⟨(R Z541 u76 76),Z6713,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1788,Z2738,Z4582⟩,⟨⟨(R u96 Z794 96),(R Z6955 u108 108),(R u96 Z794 96),(R u96 Z794 96)⟩,(R u7 Z1990 7),(R u121 (R u91 Z3057 91) 121),(R (R Z5111 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5415 u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),(R Z2240 u108 108),Z3551⟩,⟨⟨(R u71 Z330 71),(R Z5776 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1637 96),(R u57 Z2509 57),Z3822⟩,⟨⟨(R u12 Z563 12),Z6752,(R u12 Z563 12),(R u12 Z563 12)⟩,Z1823,Z2830,Z4704⟩,⟨⟨Z859,Z7070,Z859,Z859⟩,Z2030,(R (R Z3261 u125 125) u128 128),(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5575 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 (R u91 Z1277 91) 121),Z2295,Z3635⟩,⟨⟨(R u71 Z363 71),(R Z5814 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1698 65),(R u116 Z2590 116),Z3868⟩,⟨⟨Z653,Z6818,Z653,Z653⟩,(R Z1866 u108 108),(R Z2875 u120 120),(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R Z942 u27 27),(R Z7184 u108 108),(R Z942 u27 27),(R Z942 u27 27)⟩,(R Z2081 u120 120),Z3353,(R (R Z5207 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5683,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u91 Z1387 91),Z2408,Z3696⟩,⟨⟨(R u65 Z427 65),Z5848,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1750,Z2651,(R Z4247 u86 86)⟩,⟨⟨(R u7 Z725 7),Z6893,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1925,(R u121 Z2957 121),(R (R Z5039 u78 78) u120 120)⟩,⟨⟨Z1032,(R Z7497 u108 108),Z1032,Z1032⟩,(R u121 Z2128 121),Z3451,(R Z5290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5387 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),Z2210,Z3521⟩,⟨⟨(R u7 Z304 7),Z5745,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1577 u32 32),Z2454,Z3780⟩,⟨⟨(R u12 Z550 12),Z6731,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1796,(R (R Z2744 u54 54) u61 61),(R Z4610 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z6988 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1996 7),Z3071,(R Z5129 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5530 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),(R u12 Z2249 12),Z3568⟩,⟨⟨Z334,(R Z5786 u120 120),Z334,Z334⟩,(R u96 (R u94 Z1644 94) 96),(R u121 Z2538 121),Z3829⟩,⟨⟨(R u12 Z569 12),(R Z6760 u108 108),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1831,Z2850,(R Z4723 u120 120)⟩,⟨⟨Z879,Z7084,Z879,Z879⟩,Z2054,(R u64 (R u62 Z3267 62) 64),(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5584 u93 93) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1314 u30 30) u58 58),(R (R Z2319 u46 46) u61 61),Z3647⟩,⟨⟨(R u71 Z367 71),Z5821,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1704 65),Z2613,(R (R Z4054 u78 78) u86 86)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6839,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1894,Z2888,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z7234 u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2089 57),Z3376,(R Z5249 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5690 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u91 Z1391 91),Z2425,Z3712⟩,⟨⟨Z440,Z5855,Z440,Z440⟩,Z1754,Z2657,(R Z4307 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z6897 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1949 u46 46) u54 54),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5049 u78 78)⟩,⟨⟨Z1046,Z7521,Z1046,Z1046⟩,(R (R Z2159 u46 46) u58 58),Z3458,(R Z5301 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17965 ok17965)
