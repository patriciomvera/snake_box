import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 918826688598081576) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1080976068271833164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136354878750888) (lf 7674755343157132083220) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 756683911430455428) (lf 688139) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 112162266251316) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 8855473103149164445786) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 6715371533333206204444) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8486466144289054965814) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 7674638242969750470664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 6494019617145101828134) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 8633995046589074866204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325099) (lf 131956025983066) (lf 12819325099) (lf 12819325099)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7969903271426765963326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 10469212171) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 8855446054063609479208) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852101) (lf 8486529206778466173004) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857655943338) (lf 6493992586751244533782) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112711552868493) (lf 15704580202) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 8265060178308352278580) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085573325) (lf 9372026978707803340900) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130775) (lf 7969741125347505913888) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 810733700471226396) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 102260219117626) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 7969930263337716285448) (lf 15101272279) (lf 15101272279)) (node (lf 3178785) (lf 7969876236634862157862) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 8412697168098940895260) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672799) (lf 136354877866086) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848542276) (lf 7969876222341210996748) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 972886377472131142) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 1035920282332479528) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 11543412780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206375243971) (lf 1117012562409111636) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735787) (lf 7231916392896497319958) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 385055) (lf 131948912115719) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 7305586267904576503816) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 8781532972581023940640) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238822162438) (lf 8486322014807327686684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309031) (lf 16643981384) (lf 4228309031) (lf 4228309031)) (node (lf 794709) (lf 666609716973174796) (lf 794709) (lf 794709)) (node (lf 3244331) (lf 7674737340853250474026) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 94569274638376) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 123151745450056) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 6125012668180596998164) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391845))) (node (node (node (lf 188423) (lf 100064618512438) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 9150503889449974857772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 1144042956669141076) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713584) (lf 882787996645490710) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731789) (lf 1080981567373705302) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 6272640657369000624136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 7305703376888051138596) (lf 3482023) (lf 3482023))) (node (node (lf 14563942551) (lf 131951865233436) (lf 14563942551) (lf 14563942551)) (node (lf 1107986125593821334) (lf 15704342612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658228184424664121374) (lf 7231817308207136849932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227961) (lf 7674737344151785357360) (lf 3227961) (lf 3227961))) (node (node (lf 10805829789) (lf 112161460944936) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 1144037459110920264) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 8781415872393642328084) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 981877083783987240) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 8855401037858544992332) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 8781623037976501747732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 14362435670) (lf 614411) (lf 614411)) (node (lf 11342766217) (lf 123157382692916) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 9372063002007264231514) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 7969732114849716273178) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 7895963154052764991516) (lf 1204243) (lf 1204243)) (node (lf 1080961228892078224) (lf 9371927874227233570870) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 7305766411889671651336) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 7674638259462424887334) (lf 3227925) (lf 3227925))) (node (node (lf 120409073901723) (lf 981870486714220572) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 8781415867995595816972) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 972881979425620030) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335435) (lf 85771235786780) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 8855473075661373751336) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101460473106039095364) (lf 9150621000632472748108) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 981883680853753908) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085556881) (lf 9150666053121420951658) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 7305703374689027883040) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 8412526031313100505116) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 1053944574500307002) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 891803991993270310) (lf 3293473) (lf 3293473))) (node (node (lf 10537361549) (lf 9371927859933582409756) (lf 10537361549) (lf 10537361549)) (node (lf 11732696719070564040734) (lf 139653681234026) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789637) (lf 8781541968785162420236) (lf 15369789637) (lf 15369789637)) (node (lf 3408215) (lf 972888576495386698) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 1053965465221333076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485287) (lf 8781442895090918227990) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187979) (lf 981896878281670732) (lf 1187979) (lf 1187979)) (node (lf 11879686309) (lf 9150666023434607001652) (lf 11879686309) (lf 11879686309)) (node (lf 14698569875) (lf 7969687068957837836296) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271870) (lf 8781541979780278698016) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12282159251) (lf 837755298235498524) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 696349) (lf 6272568601973985820684) (lf 696349) (lf 696349)) (node (lf 3522861) (lf 7969903260431649685546) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 8264916056523206393896) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 136347495596104) (lf 6644359235) (lf 6644359235)) (node (lf 15504007335) (lf 7969687075554907602964) (lf 15504007335) (lf 15504007335)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 1116987273641623596) (lf 1384489) (lf 1384489)) (node (lf 112713499443340) (lf 8486484176279750525014) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507191877809) (lf 891795195900248086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 1080983766396960858) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365801) (lf 128655075131446) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7969849213937586257956) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 85767544700956) (lf 14563844233) (lf 14563844233)) (node (lf 8120623157) (lf 119861129461846) (lf 8120623157) (lf 8120623157)) (node (lf 6510338081) (lf 6125039685380314759180) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 7969930285327948841008) (lf 3473723) (lf 3473723))) (node (node (lf 15100813469) (lf 123156577386536) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 1144040757645852744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 7674638249566820237332) (lf 16711999717) (lf 16711999717)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 1080956277062533160) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442438) (lf 8855419052257054507084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630363545428901930) (lf 6493974572352735019030) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 15033491552) (lf 1663115) (lf 1663115)) (node (lf 11879653513) (lf 131953475846196) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192783) (lf 8855491120846208843872) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7969786158045244817434) (lf 8523800679) (lf 8523800679))) (node (node (lf 82814444134824463330082835) (lf 9371702679952213475356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 112162668904506) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 8781505937789120135176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7231979452087373643814) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539944263818) (lf 1053928081825890332) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532061) (lf 139653010145376) (lf 1532061) (lf 1532061)) (node (lf 15369789603) (lf 7674638245168773726220) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 8781541999571487998020) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 810742496564248620) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829979623499) (lf 981902372551442516) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 7969741119849947774998) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980775231620) (lf 112159514787912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 5682227753418909384712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372063017957162926262) (lf 7674701306558673305632) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12147925139) (lf 9371756723147742019612) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 13690830920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698561690) (lf 6272559594774731063308) (lf 14698561690) (lf 14698561690)) (node (lf 3162407) (lf 7010555475006696325162) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 112155823800392) (lf 140200551866527) (lf 140200551866527)) (node (lf 125909249589412) (lf 8781587004781436207116) (lf 125909249589412) (lf 125909249589412)) (node (lf 3277145) (lf 1071975465952723032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 139649520484396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1117018059967332436) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 7674701301061115166742) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302667) (lf 123154362794068) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 8633913996089433210934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385285) (lf 7969714090555602108424) (lf 5973385285) (lf 5973385285)) (node (lf 3162371) (lf 8781623044573571514400) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 112160655638556) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 128656551526476) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 7453160222693544607756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 7231979457584931782704) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 8264952085320225423400) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1035945568885194824) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 7231844334202947633172) (lf 16577781959) (lf 16577781959)) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 1053944576715079738) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670247) (lf 9150593961442522431532) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 9371981935014948159574) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7969930271034297679894) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1080987064931844192) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 100061195862070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 747672311242735624) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 7969876235535350530084) (lf 3195149) (lf 3195149))) (node (node (lf 118757323341960) (lf 1035913683047874588) (lf 118757323341960) (lf 118757323341960)) (node (lf 171531867439156) (lf 128657222615126) (lf 171531867439156) (lf 171531867439156)) (node (lf 6510223393) (lf 7305631306099873546252) (lf 6510223393) (lf 6510223393)) (node (lf 3277119) (lf 7305793463174249873470) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 1144046255204073544) (lf 112163408068740) (lf 112163408068740)) (node (lf 16711999657) (lf 7969849205141493235732) (lf 16711999657) (lf 16711999657)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 9150548923247225389096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8634085144969901506636) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7674566193072293806102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 15301959780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 963869282075738164) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 8855473108646722584676) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 7969885237237047148570) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 125356808634426) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 7674737322161552801800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 855775194974240806) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8043744272225569259548) (lf 18143888236565) (lf 18143888236565)) (node (lf 102266662387868) (lf 136354743648356) (lf 102266662387868) (lf 102266662387868)) (node (lf 15772442819) (lf 7969849200743446724620) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 8781623064364780814404) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 92368037117992) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 9371765739143089799212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291233317385788735498) (lf 1008926169741606996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567638062) (lf 7305676347593705472022) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647185) (lf 123154362794056) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9371927873127721943092) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 5903624711100845686792) (lf 1728595) (lf 1728595)) (node (lf 16712122584) (lf 7305793446681575456800) (lf 16712122584) (lf 16712122584))) (node (node (lf 810733704834072708) (lf 7896026204447548293148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148056213) (lf 15033172040) (lf 12148056213) (lf 12148056213)) (node (lf 794715) (lf 7305577262904345001996) (lf 794715) (lf 794715)) (node (lf 3309863) (lf 7969786166841337839658) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 9371981903129110954012) (lf 6375612447) (lf 6375612447)) (node (lf 139650796044446) (lf 1080976068271767624) (lf 139650796044446) (lf 139650796044446)) (node (lf 65427854647335) (lf 7231799298206673846292) (lf 65427854647335) (lf 65427854647335)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774371) (lf 1116987273641525292) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388872717) (lf 1117019159478976596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983758) (lf 7305793441184017317910) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695903) (lf 131950724382804) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 12214403126) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))) (node (node (lf 10805764245) (lf 123155772080156) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 14630469716) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451359) (lf 6051225687487578062860) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884652048) (lf 102265856147496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1035951066443415624) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 7010510426915794632724) (lf 131407143526567) (lf 131407143526567)) (lf 3441003))) (node (node (node (lf 9740205152082650513412) (lf 1105992) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 9150404814656219037748) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8781623039076013375510) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1080990363466727526) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1008906378532257846) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 7010555456314998652936) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 7896125283639350624284) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101264032) (lf 8781370831999322030092) (lf 15101264032) (lf 15101264032)) (node (lf 3178821) (lf 7674737351848366751806) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 92364614467624) (lf 11208532131) (lf 11208532131)) (node (lf 125358017388676) (lf 1008918473160163404) (lf 125358017388676) (lf 125358017388676)) (node (lf 16712081577) (lf 882786897133862932) (lf 16712081577) (lf 16712081577)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 7896125290236420390952) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1117004865827668044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549855912) (lf 7969930269934786052116) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 106507) (lf 1138772) (lf 106507) (lf 106507)) (node (lf 11342766245) (lf 12080283700) (lf 11342766245) (lf 11342766245)) (node (lf 14027448523) (lf 9371981937213971415130) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7231844337501482516506) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 6862945485923151052828) (lf 14027071633) (lf 14027071633)) (node (lf 132503030800529) (lf 9371909859828724056118) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108004270018969750) (lf 7969786148149640167432) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326223) (lf 7010555472807673069606) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 136354072559706) (lf 12819325083) (lf 12819325083)) (node (lf 7181475939) (lf 7305676342096147333132) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7969930293024530235454) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 10470121500) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 9150593959243499175976) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 7010501420816051503126) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112710479093893) (lf 16107233392) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 8486421107193269551156) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595533) (lf 9150639029324633423974) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 6494019613846566944800) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 7896017197248293535772) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855355991966666555450) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 936823495592640520) (lf 16711885015) (lf 16711885015)) (node (lf 3211553) (lf 882796792738512934) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 8486484144393913319452) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 139653412798566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542244) (lf 8781532961585907662860) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391829) (lf 8781623065464292442182) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 1035920282600914984) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 119858310889516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 129207314784459) (lf 1144034160575987796) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 7305703369191469744150) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647199) (lf 131950455947336) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 9371972909123995729972) (lf 11611234469) (lf 11611234469)) (node (lf 14430134467) (lf 675614717204676616) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 7674737335355692335136) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044239291965446) (lf 8633895967397272535068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309015) (lf 17046683720) (lf 4228309015) (lf 4228309015)) (node (lf 794701) (lf 8781316788803793485836) (lf 794701) (lf 794701)) (node (lf 3260715) (lf 7969885246033140170794) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 774711499716657192) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 126450682986568) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563297027211302) (lf 7010456383720266088468) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424613))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 963864884029325356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362968260804) (lf 1117024657037197396) (lf 114362968260804) (lf 114362968260804)) (node (lf 202317723467824) (lf 8781532967083465801750) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473613) (lf 1144031961552699403) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907527) (lf 6494001586253917896712) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 7969786163542802956324) (lf 3178761) (lf 3178761))) (node (node (lf 14563860617) (lf 136349911810076) (lf 14563860617) (lf 14563860617)) (node (lf 1107989974220062870) (lf 16107044948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424395685918) (lf 7305604284502109274124) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309881) (lf 7969885249331675054128) (lf 3309881) (lf 3309881))) (node (node (lf 123705863954589) (lf 11274977320) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 1117018059967332424) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 7010555462912068419604) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1008898681950863400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 9150548943038434689100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 58830516477995) (lf 7010456384819777716246) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 14630838362) (lf 1155211) (lf 1155211)) (node (lf 97318121808009) (lf 125356405981236) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7969741122048971030554) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 8043537106642709839900) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011216) (lf 9371981917422762115126) (lf 131953275011216) (lf 131953275011216)) (node (lf 48934106603593) (lf 7674701293364533772296) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 1008892084881096732) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 128657893703776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 7010555458514021908492) (lf 15504023779) (lf 15504023779)) (node (lf 3424585) (lf 8781623061066245931070) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597579) (lf 1008892087766876188) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 8855491090059883266088) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460469257547055112) (lf 8855491109851092566092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574827) (lf 7010510428015306260502) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1053944578930204810) (lf 1008905279020630068) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 132505178579089) (lf 9372063010803357253738) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781975) (lf 7969786161343779700768) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 8486313007608072929308) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1080966172667183162) (lf 1482805) (lf 1482805)) (node (lf 6376087627) (lf 5903624713299868942348) (lf 6376087627) (lf 6376087627)) (node (lf 3195173) (lf 7969930279830390702118) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 8412724189696705167388) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251522628260181950494) (lf 136355548954736) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789605) (lf 7969903243938975268876) (lf 15369789605) (lf 15369789605)) (node (lf 3424599) (lf 972891875030270032) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 94567328710700) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 128654404042796) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 1080987063388209236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 7231979443291280621590) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 1008918476045942860) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9372026952319524274228) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380672499858) (lf 7231844327605877866504) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114775742) (lf 7969930276531855818784) (lf 17114775742) (lf 17114775742))) (node (node (lf 14429642899) (lf 8264979100320919928860) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 123158993305676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 630813) (lf 6493929530858903093260) (lf 630813) (lf 630813)) (node (lf 3178801) (lf 8781587021274110623786) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 8486276985408123666472) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 139646433132616) (lf 13356277955) (lf 13356277955)) (node (lf 16577847527) (lf 6051252713483388846100) (lf 16577847527) (lf 16577847527)) (lf 3359079))) (node (node (node (lf 1368199) (lf 1080963975187660854) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968211596) (lf 9371927891819419615318) (lf 114362968211596) (lf 114362968211596)) (node (lf 16174948529) (lf 8781541974282720559126) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957257) (lf 1080983766665396314) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 8781505953182282924068) (lf 3293449) (lf 3293449))) (node (node (lf 14563942537) (lf 963856087936204828) (lf 14563942537) (lf 14563942537)) (node (lf 8120623145) (lf 123159664394326) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018385) (lf 6493974566855176880140) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 8781587024572645507120) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 125355600674856) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1080992560946430024) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023721) (lf 7969786154746709934100) (lf 15504023721) (lf 15504023721)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 1116985074618368040) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 9150566957436944203852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 7010483406417541988374) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 15033171979) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 136351522422836) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 9150666047623862812768) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 7231979445490303877146) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 12482936890) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 7305793433487435923464) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 7305766428382346068006) (lf 3293463) (lf 3293463))) (node (node (lf 8043618171440365453450) (lf 1080949679992766492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482925) (lf 126459138850916) (lf 1482925) (lf 1482925)) (node (lf 15772475619) (lf 7969786150348663422988) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 7969930296323065118788) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 11274616843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 1035945568885194836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 747680007824130070) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 9060384840) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 8265105214304626065460) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 5903588682303826657288) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2039929) (lf 7969849211738563002400) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 12148170917) (lf 688200) (lf 12148170917) (lf 12148170917)) (node (lf 14698496154) (lf 6493920523659648335884) (lf 14698496154) (lf 14698496154)) (node (lf 3211559) (lf 7231916403891613597738) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 9371972895929856196636) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 981896874993221704) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 972854491634925580) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 12080021515) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 94563637723180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 1144039658134208596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796814) (lf 7969849206241004863510) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 123154631229524) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8855274924974350483510) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 6125057697579801018376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 10469670940) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 136353133035596) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 7674521151578461880332) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 7305766433879904206896) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1008926169741606984) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 7305631310497920057364) (lf 16577781927) (lf 16577781927)) (lf 3506535))) (node (node (node (lf 9740061023700435124228) (lf 1080966174210916410) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 9150620983040286703660) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 9150666042126304673878) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 936831192174034966) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126824) (lf 963870381587365942) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 882795693226885156) (lf 3244301) (lf 3244301))) (node (node (lf 118757994446984) (lf 1053928081825792028) (lf 118757994446984) (lf 118757994446984)) (node (lf 171531867439144) (lf 131955757547606) (lf 171531867439144) (lf 171531867439144)) (node (lf 53332287299617) (lf 7674566187574735667212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 7674728344649111994430) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1144050653250650184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081637) (lf 8781505944386189901844) (lf 16712081637) (lf 16712081637)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 9371927866530652176424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 8855446073854818779212) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 7969714098252183502870) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1008905279020531764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 9371981942711529554020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 972862188216320026) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 6715425576528734748700) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 7969885227341442498568) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 8781505954281794551846) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 8265105201110486532124) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 8781505939988143390732) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 7969930297422576746566) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 963862688294420520) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 102266124582956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 120410416455883) (lf 1026940568519524436) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332299202606) (lf 7969759134248457289750) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253963) (lf 123151745351691) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 8412724202890844700724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 99517749035156) (lf 15301640264) (lf 99517749035156) (lf 99517749035156)) (node (lf 745557) (lf 7453151215494289850380) (lf 745557) (lf 745557)) (node (lf 3326247) (lf 7231979454286396899370) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 8855491083462813499420) (lf 2080595991) (lf 2080595991)) (node (lf 139650796011678) (lf 1117004865827602504) (lf 139650796011678) (lf 139650796011678)) (node (lf 13208400242012121219142) (lf 7305586274501646270484) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 918828887621337132) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 1144040757645852756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321723526) (lf 136348770959444) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 7674584199774221926408) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 747687704405524516) (lf 3293443) (lf 3293443))) (node (node (lf 10134659209) (lf 125354795368476) (lf 10134659209) (lf 10134659209)) (node (lf 855784546461073558) (lf 15033172052) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418639) (lf 6125012663782550487052) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455674396) (lf 8264979106917989695528) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15235375299) (lf 1053965465221333064) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 8781397857995132813332) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 9740205152083120300038) (lf 1138760) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2751766537) (lf 102266661453876) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 9371954915616207143002) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1071939182069006358) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914660876304) (lf 1035927976699134006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108004270019068102) (lf 7231916385199915925512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211535) (lf 7969903257133114802212) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 125358956118106) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101198496) (lf 7010501415318493364236) (lf 15101198496) (lf 15101198496)) (node (lf 3227973) (lf 7969885257028256448574) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 1008898681950765096) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1026932871938080844) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 7674737328758622568468) (lf 136355549855972) (lf 136355549855972)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8412634124301227360296) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1144026463994544204) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549839528) (lf 8781587009179482718228) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 221195) (lf 14362001415) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 117659824472116) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448519) (lf 9150639022727563657306) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7305631313796454940698) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (node (lf 97318323159184) (lf 8486484158687564480566) (lf 97318323159184) (lf 97318323159184)) (node (lf 1108003719927611542) (lf 8781442887394336833544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522835) (lf 7305703377987562766374) (lf 3522835) (lf 3522835))) (node (node (lf 120407060603027) (lf 9371864809538799108124) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758555) (lf 139652607492186) (lf 12550758555) (lf 12550758555)) (node (lf 6778806339) (lf 7453250294686092181516) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 936853182406590526) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 85771235688476) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8486529186987256873000) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 8634112166567665778764) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 7969732112650693017622) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552835717) (lf 16107044875) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 9150503893848021368884) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353743) (lf 9150666050922397696102) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783975) (lf 8781415878990712094752) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 8043591149838238384156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1008908577555513402) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 972852292611670024) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 7674737338654227218470) (lf 3244321) (lf 3244321))) (node (node (lf 10805813403) (lf 8855419025868775440412) (lf 10805813403) (lf 10805813403)) (node (lf 11732696719070832541742) (lf 131957099724906) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1603336999258325028) (lf 7674737324360576057356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 1071965570348073030) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1053934681110429736) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1026943867054456916) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735783) (lf 7674638250666331865110) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647215) (lf 139647037456456) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8855473082258443518004) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8781325793804024987656) (lf 14430134419) (lf 14430134419)) (node (lf 140204310388927) (lf 7969885240535582031904) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 13690896460) (lf 3691307031) (lf 3691307031)) (node (lf 794653) (lf 5903633720499123699724) (lf 794653) (lf 794653)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 774711500521963560) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 128649974677576) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 7231817312605183361044) (lf 16040911075) (lf 16040911075)) (lf 3457381))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 581639) (lf 581639)) (node (lf 1035927981128999046) (lf 1008900880974118956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 936861435992506508) (lf 1144046255204073556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194321) (lf 7674737329858134196246) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 7010510420318724866056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 792723700679311396) (lf 3211529) (lf 3211529))) (node (node (lf 10805747849) (lf 139648446742556) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 16643981396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 7969687071156861091852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 8781541988576371720240) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 117659019165736) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 1053968763756265544) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 7231916391796985692180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1026913080728780840) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8265123241897275113548) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7969687076654419230742) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 14630871130) (lf 1269899) (lf 1269899)) (node (lf 11879653541) (lf 126455917625396) (lf 11879653541) (lf 11879653541)) (node (lf 16040714439) (lf 8855473106447699329120) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 6494019610548032061466) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 8264898035527627112476) (lf 1812111379) (lf 1812111379)) (node (lf 131953274978448) (lf 9371999931821271629878) (lf 131953274978448) (lf 131953274978448)) (node (lf 66526426882133) (lf 7969849198544423469064) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 792724800190939174) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 1026906483659014172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532085) (lf 131956428636256) (lf 1532085) (lf 1532085)) (node (lf 15772459235) (lf 7231916387398939181068) (lf 15772459235) (lf 15772459235)) (node (lf 3457353) (lf 7674737355146901635140) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 9372026945722454507560) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039078920) (lf 9150666036628746534988) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574823) (lf 7305658333195195957270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1035926877187506228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353681) (lf 9372063014101892137072) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 8781442900588476366880) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 8633886960198017777692) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187621) (lf 9371972912422530613306) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 936839988267057190) (lf 3227941) (lf 3227941))) (node (node (lf 10805813389) (lf 8634085118581622439964) (lf 10805813389) (lf 10805813389)) (node (lf 105015911309471) (lf 139654083887216) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909316706469) (lf 7969930265536739541004) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473751) (lf 8781623070961850581072) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074084997) (lf 963864887586111532) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456714) (lf 1117015860944044116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485263) (lf 7305766419586253045782) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 9372062981116543303732) (lf 11879686285) (lf 11879686285)) (node (lf 5704933445) (lf 7305631303900850290696) (lf 5704933445) (lf 5704933445)) (node (lf 17114710206) (lf 936836689732173856) (lf 17114710206) (lf 17114710206))) (node (node (lf 12282224791) (lf 8633913981795782049820) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 125358016593996) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 972870984309342250) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 981902372551442504) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 6125039689778361270292) (lf 16040911047) (lf 16040911047)) (lf 3408231))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 8412724198492798189612) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 8486511197877514797142) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 7674755344256643710998) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 7674593206973476683784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 7305793448880598712356) (lf 3326217) (lf 3326217))) (node (node (lf 87970997764232) (lf 981870486714122268) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120606761) (lf 125358687682646) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018337) (lf 7010483400919983849484) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162431) (lf 972874282844225584) (lf 3162431) (lf 3162431))) (node (node (lf 15100813457) (lf 126455112319016) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 1144042956669141064) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 8781442893991406600212) (lf 16712081639) (lf 16712081639)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1144006672785244200) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 9371927886321861476428) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7231844335302459260950) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217805837) (lf 15033524320) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 9372026976508780085344) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 7969849208440028119066) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 7674728314962298044424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 7453340380972290916390) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 1116978477548601372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482909) (lf 128658162139236) (lf 1482909) (lf 1482909)) (node (lf 15504007363) (lf 8781442889593360089100) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 936856480941473860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 11275427880) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1117010363385823316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 8781397859094644441110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 117656804573256) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 9371909858729212428340) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 7969624018563054534664) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161176) (lf 855771896439357472) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12147990677) (lf 819740898920677404) (lf 12147990677) (lf 12147990677)) (node (lf 12148170901) (lf 14362001480) (lf 12148170901) (lf 12148170901)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 7305703380186586021930) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 8634112140179386712092) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192414) (lf 1008918473160097864) (lf 105015844192414) (lf 105015844192414)) (node (lf 56631493189671) (lf 8781623033578455236620) (lf 56631493189671) (lf 56631493189671)) (lf 3244383))) (node (node (node (lf 13221601413) (lf 12080734260) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 963864884029227052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1053968763756265556) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 855766398881218582) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1302663) (lf 126452897726548) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 6493992579054663139336) (lf 5704818709) (lf 5704818709)) (node (lf 3195139) (lf 7010510435711887654948) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 139651667968076) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 7969669056758351577100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 7969849220534656024624) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777233) (lf 819747495990444072) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 1035947767908483144) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7674566191972782178324) (lf 15503777959) (lf 15503777959)) (lf 3359083))) (node (node (node (lf 9740205138888510980100) (lf 1080966174479351866) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2751782921) (lf 9150638997438796218412) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 9372026971011221946454) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 8781587010278994346006) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 963870381587464246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 6494019600652427411464) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 7674737337554715590692) (lf 3260685) (lf 3260685))) (node (node (lf 118757994430600) (lf 1116978477548503068) (lf 118757994430600) (lf 118757994430600)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 7969714092754625363980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 7969876249829001691198) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 139649252048936) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 963882476215369804) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175112361) (lf 7305793440084505690132) (lf 16175112361) (lf 16175112361)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 9060286475) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 8412724196293774934056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535120453641) (lf 9150593979034708475980) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 6125057705276382412822) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112709673787525) (lf 15435874315) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 1144013269854912564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 8855491123045232099428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 8781623041275036631066) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987481672) (lf 891787499318853640) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 9150548916650155622428) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 128658296356966) (lf 69823216705591) (lf 69823216705591)) (node (lf 8634112179769926238370) (lf 7305793435686459179020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211601) (lf 936857580453101638) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 1008898684568207400) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 11543314476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129206509478091) (lf 1035947767908483156) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 8781415873493153955862) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 126452897726536) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 8486511179185817124916) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7969876233336327274528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 8264961085922410414108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 15435874376) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 7674512144379207122956) (lf 745549) (lf 745549)) (node (lf 3162411) (lf 7969849217236121141290) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 9150638988642703196188) (lf 4228112411) (lf 4228112411)) (node (lf 1144019321196298398) (lf 117653516222536) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400242012121219110) (lf 7674521155976508391444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 12214951990) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 8043699245025388494892) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1080992560946430036) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7674728322658879438870) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 12214501430) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 7969732104954111623176) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163))) (node (node (lf 14563860629) (lf 126454307012636) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974220161190) (lf 15301640276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418591) (lf 6272586616372495335436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178809) (lf 7969876242132420296752) (lf 3178809) (lf 3178809))) (node (node (lf 1297089471455674384) (lf 9150422822457658785832) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8338874188302428700867) (lf 1080987063388209224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 6494019607249497178132) (lf 135805726941383) (lf 135805726941383)) (lf 3162479))) (node (node (node (lf 11342520453) (lf 13691347020) (lf 11342520453) (lf 11342520453)) (node (lf 3288670217) (lf 9150422829054728552500) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6051252716781923729434) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1117024658312331376) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 1053942375477051446) (lf 97318390276241) (lf 97318390276241)) (node (lf 972895731106496662) (lf 7305703361494888349704) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 972867685774458916) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 8265060165114212745244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 126458467762266) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709555343520) (lf 7010510422517748121612) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162439) (lf 891817186132803646) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1026913080728682536) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1035940071327039564) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664420122792) (lf 7969885233938512265236) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 963862685006069800) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8043744298613848326220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 972858889681436692) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 14362402902) (lf 352267) (lf 352267)) (node (lf 11879653543) (lf 119858847760436) (lf 11879653543) (lf 11879653543)) (node (lf 16040730831) (lf 9150666044325327929434) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 756690504942682140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275011240) (lf 8855419040162426601526) (lf 131953275011240) (lf 131953275011240)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7453277330577507614758) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 963856087936303132) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 125359358771296) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806307) (lf 7969759128750899150860) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 8781587032269226901566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 8634112146776456478760) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 8855473095452583051340) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 6272640665065582018582) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (node (lf 837764100167843978) (lf 963869282075836468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353741) (lf 9372063008604333998182) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783959) (lf 7231916398394055458848) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 8264952078723155656732) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1026922976333430842) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007638) (lf 5534689831825006821388) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277089) (lf 7969885243834116915238) (lf 3277089) (lf 3277089))) (node (node (lf 10537361557) (lf 9150566931048665137180) (lf 10537361557) (lf 10537361557)) (node (lf 11732696719070832541726) (lf 136355146301546) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 195719848296484) (lf 7969885229540465754124) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359063) (lf 8781587038866296668234) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 1116985075893731368) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 125355869110316) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 1035951066443415636) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735759) (lf 7969786155846221561878) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370723245044590002182) (lf 112159514853452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234445) (lf 9371981916323250487348) (lf 11611234445) (lf 11611234445)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 17114775790) (lf 891800693458386976) (lf 17114775790) (lf 17114775790))) (node (node (lf 10671546515) (lf 102265050841116) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 696397) (lf 6051207673089068548108) (lf 696397) (lf 696397)) (node (lf 3391789) (lf 7674755355251759988778) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 7895981175048344272936) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 131948912214088) (lf 5570617411) (lf 5570617411)) (node (lf 15504007367) (lf 7305604288900155785236) (lf 15504007367) (lf 15504007367)) (lf 3506533))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 1035922479140995116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362968260748) (lf 1144050653250650196) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194289) (lf 7969885235038023893014) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731785) (lf 1035947770391609434) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7231871349203642138632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7231979450987862016036) (lf 3227913) (lf 3227913))) (node (node (lf 14563942549) (lf 918820090991411228) (lf 14563942549) (lf 14563942549)) (node (lf 3691421737) (lf 17046683732) (lf 3691421737) (lf 3691421737)) (node (lf 1843297) (lf 6051252709085342334988) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7969903263730184568880) (lf 3391803) (lf 3391803))) (node (node (lf 10805813393) (lf 119858042454056) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 1080990361923141704) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 7305703368091958116372) (lf 16175128805) (lf 16175128805)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1035920280117739560) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 8486484170782192386124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545429098538) (lf 693636812295585814) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 15033171975) (lf 1400971) (lf 1400971)) (node (lf 11342749833) (lf 128654940913716) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 9371981940512506298464) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7969759136447480545306) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 9150341751067296202780) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 12482838586) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 855758702299824136) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 8781442903887011250214) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 1035913683047972892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532077) (lf 136354475212896) (lf 1532077) (lf 1532077)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 7969885260326791331908) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 819747500218302504) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 98967589650476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 7453232285785140805654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582794) (lf 17046757502) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1053944578863022218) (lf 1116991671688134708) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080987069898670284) (lf 5460866824533992112136) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577650871) (lf 7305766425083811184672) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 9150395794262824747036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 8855473085556978401338) (lf 3557072917) (lf 3557072917)) (node (lf 14698561738) (lf 6124985642184786214924) (lf 14698561738) (lf 14698561738)) (node (lf 3309861) (lf 972868785286086694) (lf 3309861) (lf 3309861))) (node (node (lf 720662262378037388) (lf 8855446047466539712540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 936825694615896076) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 1071971067906211920) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1144037459110920276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452495) (lf 7453340372176197894166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 119856096297044) (lf 1695889) (lf 1695889)) (node (lf 11611185293) (lf 102266795671606) (lf 11611185293) (lf 11611185293)) (node (lf 5704933397) (lf 7674566185375712411656) (lf 5704933397) (lf 5704933397)) (node (lf 140204243271870) (lf 8781587015776552484896) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14429708439) (lf 10469572636) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841239) (lf 126457528238156) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 7305586270103599759372) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 8781623050071129653290) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 810740297540993064) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1008923970718318664) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 7010483405318030360596) (lf 16040911015) (lf 16040911015)) (lf 3424615))) (node (node (node (lf 1122313) (lf 102263910105146) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 8486511174787770613804) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 9150621006130030886998) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7969903249436533407766) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1035951068658057312) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 139650191573046) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 7969741112153366380552) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765))) (node (node (lf 118757994446996) (lf 1008892084880998428) (lf 118757994446996) (lf 118757994446996)) (node (lf 171527438237736) (lf 126458199326806) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332689952801) (lf 7231844329804901122060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 8781623053369664536624) (lf 3244351) (lf 3244351))) (node (node (lf 1008894837821505680) (lf 128654135607336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125358017388738) (lf 1117024657037197384) (lf 125358017388738) (lf 125358017388738)) (node (lf 16175128745) (lf 7231979442191768993812) (lf 16175128745) (lf 16175128745)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 8265105207707556298792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 8486511192379956658252) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 7305631311597431685142) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 98961684234292) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192781) (lf 8634112179761805312100) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 855768597904474138) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 8043555121041219354652) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 123157785346106) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 7969876220142187741192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 7969849215037097885734) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 1144000075715477532) (lf 1286173) (lf 1286173)) (node (lf 1417373) (lf 131956697071716) (lf 1417373) (lf 1417373)) (node (lf 15504007331) (lf 7231979437793722482700) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 972885277960503364) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 92368037019688) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 1144031961552699476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 6494019608349008805910) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 119856096297032) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8265123228703135580212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 5682263782215928414216) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130777) (lf 8781505950983259668512) (lf 16712130777) (lf 16712130777))) (node (node (lf 12147925125) (lf 819740899725983772) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 14630469704) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410617757850) (lf 7231790286609372577804) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260711) (lf 7674638261661448142890) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 9150620974244193681436) (lf 4228128799) (lf 4228128799)) (node (lf 139650796044470) (lf 1035940071326974024) (lf 139650796044470) (lf 139650796044470)) (node (lf 61029808136231) (lf 6493929535256949604372) (lf 61029808136231) (lf 61029808136231)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 1035926879402246196) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707747) (lf 1008900880974020652) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 1080990361923141716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 8781505945485701529622) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1695879) (lf 131950455947348) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9371783759039157452854) (lf 4228259887) (lf 4228259887)) (node (lf 12544182333624451366932) (lf 7231862342004387381256) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 119857237147676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 14362001492) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 8781325796003048243212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 8781505959779352690736) (lf 3473717) (lf 3473717))) (node (node (lf 1297054836638056464) (lf 7896026211044618059816) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235342531) (lf 1053962166686400584) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969714097152671875092) (lf 131407143526599) (lf 131407143526599)) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 1116994971498381370) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670245) (lf 100067638165556) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 9372062999808240975958) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 972859989193064470) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 1080989263955099748) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 981884780365381686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 7969759126551875895304) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7969885242734605287460) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 918820091528314908) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 139652339056726) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101264080) (lf 720652912501719052) (lf 15101264080) (lf 15101264080)) (node (lf 3547567) (lf 8781532989073698357310) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 918826688061177896) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 981896874993287244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711983273) (lf 7969876226739257507860) (lf 16711983273) (lf 16711983273)) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 8486511172588747358248) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166964745) (lf 9371954907919625748556) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857656139946) (lf 6272631657866327261206) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112710479126669) (lf 15436177510) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 918833285667848244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 9371999957110039068772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 7010510433512864399392) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 810733699665920028) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 136351925076026) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 7969903241739952013320) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 7674728331454972461094) (lf 3326235) (lf 3326235))) (node (node (lf 18143888187405) (lf 8265123215508996046876) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 7674728317161321299980) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 8781587036667273412678) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 1026913083077722152) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 112161729380396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 120410282221763) (lf 1080983764853276756) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090855) (lf 7010555464011580047382) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385031) (lf 128652189450312) (lf 385031) (lf 385031)) (node (lf 11879686315) (lf 9371954894725486215220) (lf 11879686315) (lf 11879686315)) (node (lf 6107619411) (lf 7010438362724686807048) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 882793494203629600) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777031044682629126) (lf 8412535038512355262492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691405351) (lf 16107044936) (lf 3691405351) (lf 3691405351)) (node (lf 745501) (lf 7969660049559096819724) (lf 745501) (lf 745501)) (node (lf 3195179) (lf 8781505956480817807402) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 9371999917527620468764) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 119852807913544) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 6051225691885624573972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461))) (node (node (node (lf 73735) (lf 100064618414134) (lf 73735) (lf 73735)) (node (lf 819747502366670982) (lf 8265060173910305767468) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713566560397) (lf 1117021358502264916) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 7969876227838769135638) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1140957193) (lf 1008923970718318603) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 738665111987978248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935))) (node (node (lf 10805764233) (lf 128653330300956) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974220161174) (lf 15435874388) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105784551419033653416149022) (lf 7010456379322219577356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211577) (lf 8781532981377116962864) (lf 3211577) (lf 3211577))) (node (node (lf 1297089471455658000) (lf 11274879016) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1613893) (lf 1117015860944044104) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 7305676346494193844244) (lf 135805726941351) (lf 135805726941351)) (lf 3260783))) (node (node (node (lf 11342585993) (lf 1106004) (lf 11342585993) (lf 11342585993)) (node (lf 97318121824421) (lf 12080185396) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 8634112174264247173210) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 6125039693076896153626) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1144050654123114616) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833321) (lf 1080963973643927606) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108004270019068054) (lf 7453277314084833198088) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260687) (lf 8781623046772594769956) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 128657491050586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709555343520) (lf 7969741114352389636108) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211591) (lf 8781541996272953114686) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 1116985074618269736) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1053954470104957004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131956832239784) (lf 8781541973183208931348) (lf 131956832239784) (lf 131956832239784)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p33387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca87cc0f501160b3c05450f785ae417607682f08e6b0d0439a473fa0ba1cfa87ac02f027143ce39081dc882701b4209502984e640a2878c4c10a6943be32086cca163040c25947738f721dca814c0e90e711cd61708063037a42c439a902899ff09c467f50ed868a1ce239ac7350ffa1dba67fc27519fd38be1a083431c5d1e663ba87988e2f202438b50eb821604f2874c02f07ed439e017801b07e90dbe085836e8103019c040428b809a0a2a872c1c901b541460fc823ca07b40f414f46ff80c64142063c6ff018d438e07e8023003a1bf286fc105208f121406d470fa08e026a37ec29101011be602f80c700be1be437e88090ffa1b8c387807321be04f2870c65d0939437e134833d04bd43763be86e2a1b71c643bf5079a0f2077286cc3c52175435e02f827500e60014126504fa09e031a86ac2db2051434e08290d08f27202c3c950d1811e036a226c091089941461a0825486030c0406d4fdf8d7a1592516c0c720a204fa3c0c0c70df21bf440487fd0dc61e0403a800707fd113e048844e94573f7c24f4a29945228ac3198a2ca19f01ac06d50cb837a021486550cd86921ce2865c10f0692420a864c62917d9431e067830ca18711bc02f83c52185431602f90c3883a100285fd0bf018d43063cd849ca17f1bf437380768e071c0c06350bd80be04fa85dc60908713f762b78fdc8db3017c36c50b985660bc285bc6f9018d090e121824e8fe720343f98676a16b19ac18650b380be09bc01c8072a1630de41d150af8dce1d3a856c0e704e60b5439c50ab819a1af431d90358cb60c3239cc05f20c21ee439c824d001e001481a506180be1bac3899060a09f413c12950a98d7a0ea23b8c7e10ee1429e3358308a06f031c81b81dca14b0ac418247458f721d123bdc7fd0ef51e1e3ba8786a147199c1865047a08e031a850c1fb04711bee37d80c69fbb031c24f8fdd0df1427e84281d6a13b07e411c509b819a0c1284cc6e70de50a6e1bc829aa12f021c14d509590261d9e4068766a127017c07381b503ae04f483cd0550e493fde3a287b90ded0b2e04580f7059641e236ec6dd0f41200e40288028e031c0406348198f5e1ef440c47a3901a1e8a39ec73d1fee0bc2848c25b06b9423e34985510d8542360e783bca0230c541ce837c835703d40d5480f9022203c808508b890e036a36fc0f30dbd408606680d1204140f6063903d0e7d4226404873ca10f1ff439a50858e4a1b9e3fe86e6a1070184063905102891d964088764a10303641de46f190161bc283fd02505e941f67e087bea0f7168c817c677205e1efa83cc053015141de405873ea09f413c39a506980c641a2823c6f910121bba398c0e305720bd236fc08b009202a236ec0c70dbe1c0a369c7310e721b4c36e86e30f0a411a83ac6fd018d1b6606386f90dfa1b4c36c86e30f02411e8238076a0e70f04838c0c708021bf4837c7fd0f0141b639c87b90f0941ae3a982f4a0d307dc1275067878a13942035065806e037c811506380c203a413e80c70df21bf436986d90dc61c3c830c073000604f27f1c04d1fc5412e82580c6a0bf1bc482ec80b0e99416e04890598906036a82bd051018d413682680c6a0ab1ff4387505381da409a828c70f209f1ff437e504d8dfe3fcc09e504b8e02412617b87538dba1d4a823c007080106ae04581ab20410dbe030832f06de04f43ae870b90121c2a822c0610072039c811c073018e408c371471d8fc21c72818d0310e61410e0dd813ca0832024398471990161c623bec8090ef940fe0638719207b202c37d503b810e0b4c076903983ae031c81bd0230e41064604681908e231c443f08736a06b04f403990338e1640c640486e28e0f075c097872310161c1a817c8110fe10aae04782aa80870cbc0218216a05b1b7439c502b90261f5e40687d684871ce406386dd0e0108ee11d801d048540a60fb824ca04f0bc4812c0c70e96408e40486f8a0430144054501f80d607e412f47ed80d607e413046e18dc21fb280ec6890d823f0c35a501b803e00c411c5019809e3f5a0cac08d0329405e10182050d0940560a88360a0271a2c35a50118d121b0a3aac80d0ea9403e221846683df040c0f7500d8bf20c12273c69707fa139a805c6a30d714026029823c8feb1fd433b500782020c123d3c8110f4d4016016802f0b39400e2218462896f1afc32f880f10221f9a257c4af019e12da800c01b005e0fc27ffcda105723d727fec1fb05860a9a7fdc09109120f4c2274ff98e623fde404874a8edb20243b64ff58f063fce3f087109fe310342e385d10d0907fe06980d7006507f60fe81ff0d0913f635584fd00da12242064fef80da12242054fed8232132a7f5c6790cfe13fa3d9c8090f653fa634e86b89fcf18142ff8fe58d3e1ae2145c06701fa0a2c0404fe380ce0a3c0404fe182020c2a7efc77d1fbb20243cd45038a0619ec27e4fd381220f347e94fdb890a3f6603683cb08193f5e03380ff01013f56033848508193f4e22d848308913f46242840a9f9f08dc11380329f9b08041534fcb90021f0640687c09f931a0c33d825b06c13f1e341867b039a073c1af4fc58bc23eea7e1c7ff1f8320444074fbf8a4a1ae27dec123031d3eee10082669f733ee4288851316713ee659a851b16d53ede5ba8b8f0a1e2d027dac495093230727d9c3fd0851) (ReplayFast.packedGroup 6 0x73c1c483b4a3a70e241534fc3853218ac79f46c39f861b0a8e8c4b30af538c61a18e30a39f16042d151cd8b7a472e3e587bea0f7160483d51c98a4a15e28e3c4c10a61471608a818ca38718ac36051c187a610328dfc5a107f31f0c3ec43ef87de007c1fc51bd80aa117c8ddc3cd07e146e634085b0a36f0f942d051b58d421ae28d9c44322a546c635985faa35f199430e51ad845e0cea8d5c15123531abc28251a7862e466a8d2c6af06bd468e34486b4a3430c5c19d519f888614d28cec4a70afd466e357815106bd46662c6861ca32f110c2975195830e14c28c9c5910b1e00ca8c8c67b0a5d463e33c85b0a31b02240438610a317078c2bd518983da036a8c3c4ad0af5078e0f581e301b5461633d8f15839e1b2a727c31306fd200e40187d89c5f393c71783451e29460e2c18612a303122c329508d871242328bfc0630f0a41bc81690750016093a8bec08908f61ef28bdc01b047145e62de91778fa21c121d5c37907553a5e226844f1c1f0f342354e0b9c1606ec8bb4e0b9c1e382c0e18e969c1f07040de81c51c1d45de0df81bd1ca945d6378877e9b2303ac06f80e91b2145ce2009171a1ba01da8b7c06109ca1fe47fa8144a2db00f403080e122d61fd4377c70b0ddd45ae0cf8096a2d30b5c1d151678b2618728b2c2d70e021dcc1d15163807610642009161a1ba01d28afc66922bb121c3294e4f9c5e393a8adc1cd02360632853c28d214d45661a1813ca2af199c185515582420c640c6512381fa013c8915153898214ba0d0c115038e06840c65151872a08ea8a7c0e50082116404d514d831a0644091852ea2971b8c03b50fb8b3643ea2eec5d70bba1a128a4c6a90d8d451e1eb83d50d0945163c383fea07b021c16e83792079450e13a90d4a28342dc1f8513f890a103289ec6470d8d44ee0f990b32062093289cc48d081944de08290b4a1d70b6c875513588e61ef2899c06903a2036a898c6a70d9544be37687a1093d44b632686c6a2570d1409e512980320202893c6410c4144961c883b8a18b0b6c0fb808700c641d438090870e8a4312891c2910101439603490e4a24314a40c0511f8cd612d237ac0970dea1c9c0eb511d8b26188a88dc64301b544660898156a22f0744034908aa22b16cc206511383b20264391c6f10e4544460268080a21f42dc1fa510d8796102a384c58d0c4504be04b812f0e121bca885c345208544262d58684a20f196c2ff510588b20262880c7bd0e061b8c3c39100a207109c03d41fd83fa08f2880c077000e0ffa87cc4e5028943063de90c0a1eb0cf41da50eb83ee410484490c5849a431414f50df83fa090286cc6e700ed435e1e08400835b06b405450cba1aa1c4482147f18f5e1fc238bc0f3010105f608781b30de61bbc82a8717027a05f4862c33d217b0dd41da50bb8dce01ea230c0f908c202b239ec087056607d439e50b787a20f3c34250ad80e640cc82150ab8dce01ca836c6a70d8d419e81686eb00e50d8e02981ad21f10d6e1ad867d06c5413e83684008df301ac37c5045890242aa39ec2d30e793fc600f90f48e1f020c387424380c6090a7efc063209d3ede0368ff09023039c86b46d380ca1b4a406c1b5208913f627e84fe8537021c14d480b85ae0be2404c0892175201604490d88ffb12047ef47fb85c2432a3fcc47920cd1fde7dc8fb68feb06d487546fd80da1bf23f7c06d21bd1f960da90bc8fc706d485647e188e2431203bc05f00ed01ce02f807280f3017c03c407580be01d203dc05f00f505f6042817c849b018c126409b8106026a14ec087053905fe042817e830302140c0440380ca100a200c0650801025e0418096886b022421a43ff80ca0ffa203c065080d1016032840484a3018c128425580c60952127c063049d094e0318252828b01840a2413f80c204fa0a0c0610281050e0308142827b018409e4433811210ca21bc089086d02660418098853f021c14f4439811210e23eec8050fe91f3e40287ce8f5720143d5478b900a1e2a3adc8050eb51f0e40287c28e8f20343a346d78ffa1b5a3b0c7fd0ec11cb63fe872c8e131ff438447bd901242da368c8090da11e4640487dc8eef20243c841118eee04423b5c7770ed51d663bb87588e931ddc3a447af8f7a1eba3d2c7bd0f491e3e3de878e8fb71fbc3ed47d18fde1f423c6c7ef0f191f163f787c48db7204436d47d590221f523e5c8110f951dd63ba87e48f771dd43dd47a18eea1e823dcc7b90fc51d8e3dc87628e5f1ee439747b78fc21eda3d8c7e10f611c9e3f087268dab202c36a472b90161caa33bc7fb0ced1fc63fc86768e0b1fdc33b46db8fe219da088c7050221005636d80148daf1b5c00a46d58daa0052368c6d10029427e073805f213d43fe1bc81bd05ba0e8a86ac06321a9410e087806120853ff60478ffc9fa301b47e8444981221122058c08b016102b604580ac9f8b01ac7e2425f80d6097a225c0910895099e035826684c701ac131426180d60982132c06b04c90abe04782ae854f023c15342a9811e0aa27e6c08f1f990ab604782ac881b01b4206415780d2055a055c08b015502a604580a8815f022c0574fbd811a3ef20c7c08d031d0636046818c832702340c9440f80da103a208c06d0821102e036840a9fdf0f4c7f750fd81fe3f8a7ddc06b1f751cf639e829ca13f427c03950fb8b32)) (q (ReplayFast.packedGroup 6 0x9e4782486780da01ac033841b084e33a2430c26b04de340a417c06d00d2019c6928cc309be34723d6c7ad00da01ac03480670a0620bc6928cc319e234741a284df2016218a417c7ad105e1ae242bc06d00d23ec47d284df1cf5210626f88b4905f1eb4034806d0a06035c065869f0d461a7442b882f0bf212d4430927910d120be41d8837105e21041fe8e6890af035c065806b04ea09f4796911f1e19051612a871102891eb6291885710ce01b4035806710c217e43d68f2d19e23ca43358f0d04fa22e23d6c86710ae21842f985f90b66141c46a92350cd61eb246ac06d00ce348c7ce8275117121862d980d7019601b403584b50cae3cb47ce85b71f5d215e35b886701ae0354065806b00d2148c7918857096a21841ad8361063e0ee242bc025002e008c2fc85ed0be6210443488bd11aa23d41fa8f9507ca08fc42b82131de53c8e06b80cb00d601a4012801724f212d42f685f3117a235447a83f507ca3c8c1a28e60a4f301ac03492789cd301b403580691cd20d14794436580d601a41d7831f06c93e560358069062e0d82433c69d00da01ac0348067004a005c29186c724f648d46918f9d10c20d8418b88670bee0fd47ca84191165219e03588671e5922e641d83fd106d20fe1f28f1c907308fc1c9823c8f5b009400b83f500ce22e43d688d511ea21041f2827104ea33ea3d6c0670f5a16dc1fe883b04e209d468247ada4fe20ec41c883f09760f9427384290f1a1eb293fc06d00ce09c493ec27519f922e60368067106e22f413882751a0a16dc67e48b39166150445c47f18d2e1fc4273486790ce2c8e41e85411071219e0658067002e008c136827519b62c8c2f9823e90c3019c012801710be218c430927d24fe0ff443485f10bd220bc43383f504ea0f9468a527f90c2217c0368067004a005c68c8275105e17dc43383f507ca3e3293ec85f00da01ac0338025002e3c9467683fd083221a478f85e907e949ee03580690d8e48d493ccf2d068a39ca91ac0d7019648d293bc01d04bd49d63748783083a0ffc939c00700e945a60db9168a4e309c417c526f85aa090a369c6d3049d49b633f8683041549ae157838f055149a61e0841707fd499e0f9926585c6093a931c49b21b343643cf477b8ef61e5292fc1ff081949762ea921aa3f30f342245039836e40e2640c6a90d9130fe80b825e965f0e440544b2b8a5a0602591c26904e20c346804b078376043c0a24aff80c2070c3804ad3898626961ed868491d30b6c12a48d98876454a43ac1a7238921ce345868f24ba44c483688e911b22cbc43a887315a62cac32783b301b6151c59184a911d707b42bd48d9a4ba44c4836868f075e1a2c475894523f22362475d25d0d1e44c41d7854915fd23a61ba925d20da44c4345868f0d0e236474084c1238e454c24585210af213fc8f881e322b52366474853d0a7614fc6008aff11b2235c62b89930766193c0f1857b0952036a474cb07190223a461f88eb0766193c2a4854701b6269492f8c108ce31304338866f0a6214bc0bb842f06fa1da4306526182ee10bc299525f8952462a92ec68d16e5496e03582610052036a92cc64524af1a9436352558d5e1a12929c3e524a3160c2d0524f82a21abc260852f23821412926c3e30b41492e0e590d0a4933ff43845247888611a28dfc62b0b0646fc30652458c52162430650e9803643a288ec091011e4472921c7c30fd549063048f0e9dab0d0c76a523f8f4e13a291ece57068238d291dc54111b548e610885a6a46f125432f445588aa354c2298d4c88ab115422b8e5c9e3339541a28f18a46b199425a40158ec6005228fc51f236948ce7e086c0a45f02440478709011600ac00c922ea4630e747e1522f87ea11a23abc7c50ead48b66e5819b1a59362e15b82b31b1535ee6bd82b51dbd48ae048808b094e119a912c5830b453a06048808d0a6537c601b80728b8b171434247698fb61da26e7c5210af1357e048808f224d21766af885c9adb37c40ce8d989abf48946e7819d1ad921766af8e809047009c068815721e2223442e853f104548a625a8466a44f3a54759819b1b3143c6048808d21e12176913839510ba0da442a5227804e03449138157236a22b2913c08b011a05740b081ae9b87024404584669abf370c0cf8d5ea44b06640cd8d34a44706746ba52218d42148c35c521f84020982506d033027928060fc827f04c127e65068a0107c627e2103c20704121a1290ec08705a61c0290dc1f905060982368c06303e61b4290cc47b078a16dc20352178b6e101290ac10f1459484e8e3844ea423022423c87bca41f09bc0f98216a41b15ac2b1520ba41615ac2b98ebea4173e5c2b78ebca413073c1c4818ca40f1a4436052058202480e0e580daa403123420851ff8cd6121425951fd857a47ee0fd82a6901f203c3ff51f180d247c28fcc4c1232916962c185a4a3ef11542298d36a3eb19848f9c6e1100d45868b083fea3e301b428151ef820603d469e517188e210748b884049bb70b5416c8dda8baf0f5c36385d7081947b620e8404a3d717841335099a132025a8f4c10b021e34a2516c0611459479e02d8032a3cb16548f1c6ad0d091cfe16982f10e7e425a8f0c2d303ea0acc14e51df819e477613091db803a02028ecc65d05f1475e0e6811b02ad470624491c0a0af06d482b8142a3ab) (ReplayFast.packedGroup 6 0x62c29853198906112a98bc3af262b1aa4365531387a6122422553119f063dec20a8f74a61f0f944a7530d8cca1b1a985c6a70d094c2624184b4a60f0d6c0b18292a60b19b417f8600a607113c241846aa6034a7c5cc52ff81b20eea97ec1a10af14bee454836910b14be60e783b893cf0db44f352f786da27d297ac36915b94bce1b48ae0a5e3130c01941e183c2036a977c3db089d4bb6247865ea5d71a942c585e4a5d309b42de52e389164b8a973c6a50bc94b96356835ca5c70abc018844ea5c3148427d52df8c5a407296ec1cd0236063a96dc10309692b4e569844ea5b3141c8da52d78fae4b563f4865ea5a71a4431686bea5a331743168c5497cf18ac3198be6a59f0b846c54c8d8c5618cc6464c578c5618cc62b52cd80660c9c965c4c50d094b2634e913ca57b160c95e9252a58f13140aa91a8a58b016c1fa52c381e24302960c4a71d2d4afe245866ca23344640b952bd87f2184a95dc62918b54ae615f866ca4cb0ff42dd4beba4ca2faa95bc5070d714ad6315901ca5670da449952b1a50e2e9a957c7db102e1b0211ac3ed046a16c2956c7dd0fb14aae3169206a55314942bb52a7838e036a952c3ed08d5415e0309056a547200c80952a186da27ba94fc36915c92a6628a850915314a7610082aea5371a743655095a12a1b02943c36915d1498e07592628baf13cc2eb503d837a40f293ac419250d23d607088f491c31a44470527181d649d2876c2d724e1362e13a90ec9af7362c6bd51d981e24762906c473241945c60759170a2df070c8b743ab85ba0eaa814c2d52051488e3469222813700fc04d46d580c61b52595c1bf16554a660f491c8a41f00e4907521788fe485a882c0e5220947fe08291fea14f0414853516b807a45aa8acc1c122b10a6e16e829a901703b4405480988f62022402c47710091ff60e287fc8ff301943fc509d850242728b9c05b22e50b0607b82c091f300f447c47f580c21fd237ec0fd0df93bce2e48ef28e2f012438b52978bde103294ac5b70da54a4e0c385329c9f02140438e4ea5230c7c1ae528f8422473a3c0c781000200348b042cd81ee0b320d6c0f503594a360fc8262a5170d1493d528981d21b4a943c3c1007609d41a280790dc61df48208401018a094a833d06704a54a163418360a13b013484e528384fe407a88cd11902e94a0607c80aea4ff0acc87b483d8916186432946d3907a1b4a93dc1f304da0932474c1f711d149e602b813892f714ec4bd52238a1a12ec275497b8a92151c4bd4d6d9ada3a5265cccb924463a1a864c6970d1a1a4c6534be9a4ca43245f452658c5a18ac5f2523587ce0f944fb4b23806e2c8a90ec5a72486198290ac0c5018609343888142a39b07cc170824ca2e70a3415e85af22c707ec11e513b8b2e00ca88fc3cb1fa1444e2e69138a13308041544b2381be4264039486990d209cc59150cd81ce01ca834c3b922920ed2796c09100d20d641a890170d0a0f6c0194f2983a20eea791c1f904cd3c362c091cf0c5a4732779c6790cfe0a1c76bd01704c10b061608e7b80aa02a2734c27700861d341784d63803e102a396c5b724c91bce379872d043123d601e88f4917b07cc45e4d238e66093a68ec3811ff9333e0da80ed1459333684b87452439332e19e91d48deb038437a4cc79fea101a661c4cb0d0932e60cf81991ac932de0e18cb389ca04fa658c3e50a163e3a591c26f1dc10b36166830491f3067c47c46d5810e07dc36a48f981c2026247bc0d5004206941c1818c91eb067c88948f19996333c20a8ccc91df032c15f830a81370ae404d48ed8abe1eec38a48e18c5a16ea46ec0e904e60b543de8a2d0dc6000c03948d783ee090a468c2db20d12316137913a8e9b1cac3a648c38022101a45ec26b24dd22e60da81dc86cb1aa41b248b59d72107475d48b38f0641bc7f99075001204fa44bc67f0cf21402435c6050c06162c2d848678b021682432c2e12199218e006840690bf217c742819d1ae1217e0cf81991ac5215e385813c90831a2435f483f8886187241dc34905c2415a41bc0a708d520be0dd92148fe31fc465c8caf033632da3f8c7f11966067466347f1833e066465847ad842a169a3d4c8b3105e141c3d6883f0be217e42fb87f1106e148c41d849911a2237447688ef09760f942c084e70b421f043d4483b804a005c1fa806d00d601a446b88f711f223841f283fd1cb20d1478e4837906e21923f8c82f0a4620fc2fb85f111661adc283806b00d20d84187883b11a2237447688ef09761fc241dc7ad116620fc2fc883a907f22cc41787ad00da009400b8023107e148c591889110b221fc443849910ce228c2f985ed07ea225c11f88b911360f941fe8eec8fe316043f8483f916620bc3d6806d00d6009400b8b23112221fc24c85231146221c2f685f311360fd444b83fd049220fa41ec013000a45ca41dc49911ae15044784837893221aa417c82f0f5a01b4035806900ce349473b8f2f1f420d1420e900b10bd20be0368069108220bc41e85031076143c41b482f8f5a1ae4034806d0a06035c34f86a30d3a17e432b8863105e215c21388c3117a18b4462486390c622d420d8e6890cf1a8c7ca48418f5a01b403580690a0623d44338f29108238ca47ac06900da140c03382751a3a20bc20d88b491ab0f048b148b990a2084c44b48699dae))) (q (q (ReplayFast.packedGroup 6 0x2d6428c8b36a73b468c99186b498eb1a243468c748c270a543094c6f8d2231ba309c42f0c254e6e06683baa7330f2c20753958b061832943d287151d4b5625e84bb16d147d631591f523454a8e1f39394a4cb18a49324fff8f824b52778cfff1de1304e609853b2545304e620854718254e5e81791cea72b0f945dd53938952128406d500983f6402294fd29f15154e4635586852277165489d45978b2e00ca40cc031047913a640c84e8a71f08447e5538d82760d6a9c5c2d701e2409a91fd23f0ffd4e26110822d00654e1e54a836915dd4e163579014a707130c8f252f3a5e62a1a666c2d319993f2e35a8fcb2449460e2179182a4670f9c1f28bb8992b48cc3f34c8f818e1edc2af4afb95f6313a646cc8d191e3252621c5410a72310a9c0c78f0f8d4abe957937f8b06183a48fc541123d4df69218662a6f710ec29953798916269422753778062132a9bac215239d4dce8a38412a6e3143c54b44b181b212c29b7c4c31f9d4db617689e2a6d70bb4330536989861a129b3c55125a54d963e587e69837151c60d4c8f8c52323a9b1c2ed13d147ce2a18541153d30369a491f320252fde6068bf69873007401883f097ef30e42a1853917ed30e65fc853d1871478e2c591e297832ec42a18bc0a63f4c7c53b52a58b22088c2d844fb9ff613ea051c0a325494d865ad851b16654d7e9ad935d95da0d9c4f9535b86da0da44e9535986da278a914c08b0122032406992289d6b01a4033817096171a24347868b16152ac6245933e8a9f1624314860e8a9b153c55c854d1569153e2a8854f15613ac67588f850ae63ad2758c56d0ad63ac29abceb31f0615bc7c44327864a0c9c0195303a60611a29aac3cd089521063158840a1231ab484853538b22162c92f534d8aaa21029a4c62d0cbd4bd65c7836915c54ac6246840aa55b0ff4470520780a202a2815c2150426272257ac67d227919d633a83308b2f1ab42cb86849553014407b80a8889b3f2c35a43db971e15144b1434787b62d841c7844d07b60d1c1c88af50d7d262e29f8aa8931318cc99b902b240d24f618f86a30d0911361ed893d089a4c5c97a8b648d7f1afc29c853f13151afe61c8545131111361ed83470d7e11345ac857b0a7e07a44a952a38a7a300a35fc3db127a0d1c2178b5916ce2d945ad854f0d7e2d7c1ed836d0bde278a74bc31f071524f61ed8a8292534a8c99b491f8a722aa235fd33720561afa1edd2b1068e4ab449483db123d24a61a3844d1279247e1a392ad089a24a41c7857b123e44f42bb86870a0e3a5c99cc53b17053a5e35a88010f8214ec74b52c1842a084c4e0499f8a92267a49ec38f12794ac61a3853b16fd267e29d8541133d1136241844c9d2f2cdc9298b7a923f113c48f8e9687b70e3c1ed46bf8c661a4435f529184b64a42956c347255314ec2a08b78a01b14ec2a08ab6981b14ec2a3854118192bee29d854118f52bd6806893d089b129c226493da01a11342bd900d089e247c960492b81ea02a2491c6a10d09247e00f81ac87b70f6c99c844e8fb313946a04347a5524d243138347269a2d8498b9259085e247c5af8b3316ae162434c87d8923f10bc57d8af515e2162434b87d987fa18343ec87cf0b750ec60c483b10a62169633d86ca868f4aa42d28347151e4c5c2f992b0868f4d349a4862707224c5c92c842f068e15244aa895d126612ec34d858925591eae2a0893c8b871f2c3ff4347a69a4d243138391262e496421785491256246c48f89230b121a6425d83fd0a1618343ec87ab0f9e1f7427583470b854d3e40387d10b754d3635391c707061b2a2d2d2a907220e3c2a4895f2692189c1c89317085e247492c895b0b0618343ec87c31226257449982150d320c442d284cd0fb94ab618892ad0c194d2636686c70cf60e0c29852a992524aa41c88952a55324a499d842f269e4d2425385770a0e4aa45b28b6716c2179c8d1934d16bd4d462c4863324c94d3e494933b071e4d2425385770a4a129c2bb850716ce2a0c5208b5d042a2d8491287c5100e468c5b25349925215145ad4929a67624a41c88549085e4d2425385770a0e4aa44af896512c6179c8d1895d269b20043eb933692631524498534b863e24b63568360925315241c78929072224b448e8913042a257c21792250f7e1f544b189650bda4cdc4ae49298a9224a41c8895e925324a42a4933b071e4d2425385770722141c4ad8913042a48943e28807234625929a4c549072224c62a08958925b0e444ad49298a9224b42a4933b12524d2425385770a0e24c49298391123d24c63e288070722468c49853498722249e2a0892692530e4449453478d5e054427f5345894e15ea9a1c4a70aed4d0618180daa67f1a74363533d8bf2278a5fdc54b17f54cee99d839126594cee1c89332934b0f644d2500d819e40321edc031003e0f6a99cc0cf257e17d418253378b1218cc3065335820a0c12999c5490a8e2542998c48b01b54a463569290925b0e44496500da01a4afa1edc3db079a16c42fa823892fb0fc42d8497792fa4cc44bb854313154cc62a2854b17f125f62a385410a9225f2997c9950a96300a996cb450a96254a995cb6526534bd4541524d8b06493459952b3a5662472993c36d13d14c9607c80aaa6471a345bb532187b6167298fc36b13994c761b689e0a57f120c95f531b8992) (ReplayFast.packedGroup 6 0x371e6e38d389b8337046974dd79a7e37240cd8dd69b8b37140cd8dd09b8f374c0cd8dc69b9b11fca564dc19b82066c6e654af9a6e34bc69c847f03e652b61e08417209d52ae017815691f3182445f472381c2067c47c872303bd1bce01f82b90de6026aa4bc039292d52a601c8074a94f1c9c3a854a584e64582a51c10f027d52860e783892299527e2e78260a93b14a40c7549b840e0a9aa4cc073215f42bc178549784f201caa4ac0cd01b212caa49c11f02ad4d562419354a92310bc297548f88ea11fc6d2502585b240948ec473f83ea0acc39f46d585b61b5239ecd331a5a1cf46985079836a41e409e548d810e0b4c15990269c3b0d0470e4f13868a3c4aa45c0ff096a1c5c257848308d14d5e1b38a889d633ac49ab54898402097aa43c48907a6104aa42c105050a0202a41c00d0026090a691c4810c791b5636a8d2295032b6c1b48a80a90305440b9547f88de1272a04c31728124fc2a3ec67f0a6151ee341867d09fd51e63158fff244951de24a83e32487197c92185a0a8eb0f9428c844d0b4d51ce786834128cd45de8bb85baa8e31a0c298546f88d612d421e84688c874afc321861ca71711cc0e2938aa8db0e6c122835ca8d71f4440b5469888e14baa33d2ab20fa473aa32c0f108e6409a96bd2d70c19518e02d93f6a5130b54944546193ea2a541b38aeea0b3071c046810320b1517e0e3818ca1c303c487050bf80be42faa2ec239071a0a9a8a1c3452285516e23e9268a8b311c426f9268a8af11dc1e283fea8ab04340d9817e84130aac15382090c3943e60e190f88ddf23e437787f4a8a7186432a40ab81f2120c22e80ab003e1122a28c58d0c3d513e320861e8f5322442a0887e8d8703a403b451791221b0c3d4851710fd1b0e36187a9912222a43d4869d0d4222bc2a888868d87214436188910d66513c4438551115e1aa497d544f8d5e4bea361c06b00d221441b488590d520d6c36188aea89b11fc0f9904e86fb0c4c1be4f1386863c4a72bc0e703ae421403a4e2b80da01ac0348e571c5616dc7264e3386860d04719544b827205c2a24c06b00d2452e340867906c11b6e18986da8da300e4368914aa88f13943f25445840e49aaa21c5e104c13c363488f0ca3b30b648ec43ab837a0eaa814c3452051267e05384688d7f267c35f52e38c324b8a04dc0e3013545ae070916aa8831a8c7df504585ca411241dc06310754136030904ca2cb06dc8b248b380c222caa1fc3412399413e2db904f0e5949c6211803b00e9458639b86e900e6001412747e5a4e210747f987e50022000c8b0543d810a20baa1dc05907e150e634e8fbea86f040c84554358c8e036aa19c43b0a5d203e40791a2a863015402c81aea85f187c7e685e4a85b022c0488468a85702340488534a853470489f8462a84f4e9c9e7542582920d82a11c151268e1a0c8d253dd8cf619f409240f38bea4f72056c0f30159505ea0b8b64a7734ee45a4854716b1232629d854711914bd697a8a88a8431a0433c835ea83f095c105541d829a0ee2a0dc1e9035e05d40b6852123ad31be3448c6e8deb00f40db86f48bbf177c3424bc1a75605b25dacbc10a82151c5da5419839606ba9fac59127e94da618f9384a1931abc9b44c71a19231c29eec39527b9505e5a0850b16e9504e53f836d13bd4f769ee9413094e50560f4857aa8275034a08cb65281f151c5a9540da6b2151c98ed31d1501502e11c940983f24e124f3c9e7150d501e9ec9326a80b0c5c8f242bb85320aeaa01d1c7034a15e25e6cbcd0a1a146459a53b98a7614f45a252cba7fa4afa63bc3fd18ed313e31f861e989b1aac9654c1d983a31342a18c02983b15042a38c1c983f4ee46278547183d4fde04893f6a80329042a08a44a74b06149d2525589824952258c0cd09614ffe9e88304a7fb033c1825105808244129fdc1fb05594fe60e78194a2f700b48bd53f7879a00ca9fac01d006225f214ec60905394fb61ec8448a6df4fb49e7936ea7e70d8c2bd4c6fa19231ba9f8c26127094fbe272882ea7db0c5c92a53eb887e118a9f4c44723314f9e6808f5b08323d829f2c1830a614f8e35693a70d094f869e28684a7bf4f7c5b241ad80aa06b29e1d3c313a54f7e2a08b8ea7bb4c9c9ec93db8a822d929ecc54126b14f5e542836d13c94d669ac8a8298873d5477482b31e792bee6218afaa7ab047c34253d3839605ca9e8c0cd07714f3e35792caa79b0a9c31153cb8a2e294a9e2c31b063a00ca0d6c1ad0af51b0e34491a307361b0a9d3c321278929c603593a688c301542304a5994b229c428a8a68a793052c0b653c7819e19629e2c32300654f0e1ce89d891bb018c46e53c1963e0e7457653bf86c24ef61ae93bb83a20ee2993d32715114ee62a0854318094bde54a92f7175d4dc635784c506461a1254cca9926e22a9a273c4bf0aaa139a9dbc151268e140c261840ca76b05441ad53b38d060d729b0d3610a32145c59c53b183d215f2585cb0b0d691e060328780a75f2c4c1ce8adc8eb71d6c40a53ad822e046434241e782360d6a0f0c1e703c14eae0e583b8a7530db44f85327a64e2e3a81ec1f720794e9e03480d507720d6a9d2c4c90a6131c63458c70a74729dc9aec39d14f54d6e98f935d15254c7e9ad931ea743131c2254bcd9666144c5ab4bbf977e14642868bcc977f30c42898bbea73f)) (q (ReplayFast.packedGroup 6 0x9dc1588d2f1a5a16bca87555b836a058c693555581de019423780892aaa34ccaac955b2a4241d2aaad5551a8155761a98d2eaaab448c8fb80ef08de15bc24d879f20de5552aadd06f28ae554eaa98d40aaaf022420a8d37224634ccaac952d1a5603bc238806503721ef4aab555985a60b5416c8d311a5e350c1008289293d555ea968d2b0ade06e407790f2aa730b54238806501e2122c6a08d3b011254e469581b90ade40daaaad4572aa7139426d8d272aa3058c69f5539811211c4032952d2a7241bc83a81c32a255526a9680651a6603c413c803900ee1b8c3be90412a9234bc16a81f32a2e09346a1833d0916350469d921128ae070c0df84d91a4e475c6945549aa5a34cc0788279007201dc37687a10dd61d4c371877d2a9216ccaa58d430916350469d945709ca553e26d8d272a9b058469f554b9a6609e407882d92a1a197490f82f5056634c2aa4c46d01e2430c69d848b1a8619742a9c553093d551e0ab8d26a3b7476c06780310baa1032aa2c1f905020982aa0c47d1a8154fe93494599a6e0a2480c5215938e34bc07d816b1e3234fc69b82d504e20d1490a8d2d21fa34f4a2c87830f0a3fcc8168141001e093290ac34503e649ec90a873b0f0e49a24e3c2e71186350c1fd85cf0512487c90d816b1a6234b41688d3f02be0acc693827709be140c4e348c3aa56057c69395411a66230c69782892a56057c69395411a66230c697816b1a7e11fc07d8f191a6e49a43c18ff32a7e0cf493b554386ea0ef2461c2d908fe542c2db834504a61cdc39d8ff30f0e230c0a05541aa5611fc8918d3702d634fc93487830f0a3fcc81695411a5e0b8c2db834504aa003c0a0554181f654fc19e9528aa7f050ca9ec1c31a8154ee30391e11a6152be6979507295d54e6a2b952baa26137ca95553781f64394a9ac7d91a4d54ce0758076aa630b5c69a552f83f220e2a96c41d083632bca95c16b1a7d542630c90988aa7107423f87e1080a54242a98d40aa530a1493bd2770101549e0a6835eaa4b0afc84d5099a1320e3c94e552387863c6469b48d7810e235aa90c1b91a81547e8b087271b16075c69381972a320d0469a951d010e02146988d2902364822a8ec7bd04861b8c00290ccaa37021c0448d311a76120c868551984a63f7c820800129c5542e13582731a5a32bc7fc90fd1a793fe6138865d01e211fc7fc950b0b6e11fc83790870802004c3964ff9aa2e32bc17185b7083634fc0b18d27068a47647fc8252aa2f03c417182732a2b107494a535588b64d52a89c15f1a4d544616a8243117a07dc6968d1d1a6140a68148d26aa13003416c865d01e211c4032870321821e84a84550b8f3e542aa87c28120a1543669982d901e209a420e92951a5e197423882831a5a00e403b86ed0f42542e87095098a86127aa83c28b2a0b09b469655038b6e0f0423f8406aa030e041cb82a68b9711d4075827d0cba44bc03d45c58b96171268bd5011a2e10747c95501882a106469054ff95ca0e7458c53c189e613bc3424a3b946e28ec1ce8a50a45b4f045d74e2195c60e7458b4e0181ce075a6a3cd47056e0acc6a54d479a8e0ad4710445789f21a12229c4531c02115c69e445388b2114c69d50d981d6436491654fd9fa2007ca425443891a510c2f08031082553ee00f840ca9f3042c826470d8e1a41dc14d54f789021ef2a3fc453245a18243ce87930869512e02c8138a45b114ca3f4f19809e020273ec481101938ce1e683f49baf28b4459801107fd372e7198f189b0b15042a289069abb04840c648d3939a4b044f548cf87064f42465c01d00620fd2463c5490a962ff2438c019289520ae41588d30a86231a415c5410a8e232a218cce10cfe50aa04ac2990122022c047808d012a36146ae843102f221c2414ccb91bad209e41385490a961514463922b11a5209e41485470a82209c915882a91932324467853d118d371e1c983049b7f48b46df4d679ace39f40ce8dca9ad306746b4485f90be371a86dc0d1076933ce064912899c302440478622964b33843048cf292971fe486d8b2a92932c944a5854112912c962a28549164953d6263852ea9e725844b292ab12b953c65ad854512a522464488545103d11362269250a9df15142a0898ca9db11ac23383df085e46faa75c08f01221c22a74c5e51fde1872a73c56f03720772815c10b02812aee0f9826f04a129b64e88abb042228ca50ed02b14da083c50e54e588ba03e424184b2a05f40bc2d054e38dc601ca3bcc77d0ef153861338292a9bf07942bc54dd852205c2a6dd43520d9535e25694d6a9b312ac1f754d783da15fa812c0f120495356189829906fd534e2c9861ea9a3164c324861ea99f179461f834d0d0953369d68032a5230ebc94854cb840e0aa2a64c4231eb9509ea138032a6fb4df42d354c794922e7414c8b1aa15f017c07482d3018d1deea4b8279215d13a625d8693211e154428484e8815b0f0c21a877b07d1012602480aca98b494c28c844ca9870e7418a837aa98305440b84c4f8b26313aa5fc667107952f608a81190a6152ee3168691096d52e62538462a86f023ca1b4d5b833e06646ad53b38cf64ecaa5bcba316360e7457354b5850207e41a9825ea52b11fc94a54b38d961942a58c485082152b629884489d0715dc08185789ac335840ce81991add35866b0819f1d05) (q (ReplayFast.packedGroup 6 0x181c32d80b5017203c41d4952b1a7a1aec24384b50ca2197c2b38d410b661fa42af84070fae14ac1e4860c909b03ec7f18d2d03e6091403381cb249634c416d89c304d20a4469982d12b2e0acc12687330e6e41dc7f9909706ea566469c80db2a56023486d884d1a520544583559980ce03ec9258d311fc634b44e182911a660b6c0f98269048a072cacb824d0e6641dc8f086072b32350c3048d3b1fde3fec26083d302be05ac27e49c380ce03ec9258d3105b63f8c69681f31e3202040af8d37003200d46939205068a09b469982d1049a0acc39989c30e5608641f289c4aae355c469782890baa477aab8c4891a76121469e846d00ce03ec0e595991a86566c69986fd22460a448429570ab370b8c07d8fe31a7602246a08d3d04e203c469681f3048a057cacb8d27049a40b457f5599a226123401580daab2f34bc1a29512ab2b1af46a04145838201841a4800b20ea420c843800f04a9002e004800b0289564e7fc8d2e917b021c0fb88bd24de34b41348273222232ba961c65d258556460da81b72b1f349cac6c3531a694f561a98157023a4f52ac5c1f505b609bc1275589820a561c69e5031a06201daac2c1051a7a561c06e80fd195e040469595851a5e06d401c8087019e562c69c958904c2099c134833d00e6203437182dd0e1634d40a1834d06aa13649b9558b820234ac07e8caf020a34f406e87d90fc9562601880cf0819561e2398d40ab0b06d416d8d8aa17b0b4c15990bd212d551e26c84e52a8d560e0e181b91a4e34ac0af9549195d4b1e0168121258e1a149e786ab04cd4b1e017802d0bb2099c89c92c6ab031c2cabf833d06a6050c693557f8b9e3eea583cb071a4d3f762398fdcaafb181c157557182d634dc23291f71a7e27de21089f6a5171364171957121fa4a2c69655718e6e3fcc1a28142aa0b09a407f91112a09421602695049caf09a47f180811a5a007c3d9826d1a5d1ece2ea91df081915a603380fd01b50e9e35d833d06ea0ebc1d38d3483b303746a087b309b634fc0b08d2b0372076420c841d0ad234dc69e8567020a12a41f78d330b5e34b40ee9085292d07666a087b309b634fc0b08d2b03724104ab3833d00be037472b8d3506a634bc13a807b0dd21bb439387a103b21ef4005824c83b306e406e80cf019a032c8698d3d0ade07642a5849a9caf06e43b6956702920cf402f80dd019a2cd4ab887bd1a660b8417281051a5e350c69e90ff0ade34ec0ee8ddb0e4a55f485d4b35810a02f40008d290746395c44ec3751023065c0c645699a821ecc26d8d3f02c234ac820956700be037420c841d07fa34dc69e81051a6615a413e8d3b1022116c69a84af2ae220cc2f7889c8f673504ab3805f01ba1ecc59a841d1a7a47bc0828d2b2afe34cc0dc8d3b01124844ab882d52aba34d23d9cd410f661df42b381ed1a5606e42af85630a521aecac083ff28ae0f0469d8d371fa615eaac0c1ed1a5606e402f80dd019e106420e8d371a7a04147e984ad1a6634ec908856905b216cc32b8d42aaff1e443d99567019e2cd420c841d1a6e34f41e681051fa6116c25786651a6614a4225865b1a86181c3fe82d91a6a18dc1a985b71a5d2cd60a88b34aafb09a413d8d2d00b655daabdc0dd019601eca54807504ea34b401a8d2f03f24fdaabcc06f020205b4ab38151020a34f406e80cf1bb6443469c90c3083a1e1c376807b295201d413482751a5a00d469795778b5e54ba6edc1051a7a040469580dd1a6e47dc93884230dda1e8424d856f1a8115a60e9806f02ea037406780cd1a66041c2b48d3909ea52c4205802f07aa055c8f2906706a20b54697456983a601bc0838d3304fa05d402f808901ba11dc1e288d51a6e542437186e90efa4104393840709b255c469a881123ae34a40d98d410ad20772408c33d06a620446978ddb04a555c60db82d70f795426699827d01ba4334a4b8035000a34b4a9085af24de34bc0fc82831071437686e807aa1ff0d4c69a835106b2559c0a4814d00d20cf4048848b01b60374ab88d3f02c234ac87f95091a6143fe0db808705ba031c81c8771032e43fc1d18d2906ea0632abac38f055d55ce04382dd20e955c606e848b012201bc2838175020234cc16b827d2ab61bac3a982f90cb6173c41e8653243655be303873caadb350cab5c4811a81559eab08caf017203142368151067a559c69e847108de11d469c8d3b1a864434a438d370b6617849388d2f0dc609d48208252aacf558465780b9018a11b40a8955f20cf0cf488694b1081634dc2d986ad228e00ec1a88d2f04ea419aab0c1632ac120461a98d2f02a20534034816102c634ac6578d41102211f423c956a902335040dc827501ce121c869833d1022559c69d50d385aa0b6c69990d31a61204604481b901ce018c90887010dc640b44085567890e0cf404880db020a34cc16a95190b66199441e86531a62181c862556182be559cab08d3caacf0544ab3556b9a7255a67f78d3aaacf11c423784751a7234ec6a185cd290d5586ab0956581fe05d2ab0d56102e9558e126903100f555860a88d3f282e557eaa08d38a82f3f44a58801f01022f342f89416a3cf42dc8f3555b80d6525c0398d2d006a07e401d8033216e34daaaac06508de02240779555082a106c69b8d3f009e448c69995592ab61ef4390874b03ba126417c82f704e2) (ReplayFast.packedGroup 6 0xe401d8d2d1a6e07e4130825f0d5a0d440a991e68df31be493b89031a86349c06691db1a72331c2d991dca3b7476ca4fc5d504c1240ea4f80cd003a020437ccd27195e1be4ad28d268df334ac0e58d351a82071c694890304c2097ca4f85b3067a350c821848105ca1c4cad087b901d21be2481cd2b039634d40e38d2900e2036406a80d104060804698838b06f207940f089db0a8a240aa2dc0391a59358e06c80cd1ac6020293bc0cd24ed01c60d880cd04d2549469381d1039234d46a08d2b00e256c413281631a7e56cc2b68d4309021af478c85d51a6e516c69c55b1aa4a0534693552584d256c4a928070ab6309a412f801d019a02040385525aa4a16cc13485cf0baa350c69c8cc788fe033478c8d37067a03c469595b1198e34f2ad8c47f078203bc20a95b1080234d43c181cf1fe647a4acbd0f91a81549613480cd23b901c665780712436565a038ccaf00be06c406685b30b9e17542e98d431a7211fc0388d2703a207340e48d351a52350469582e50d7a021407388d50df61c0469b90770f7218ec32d952504be52240f88d3105360ac417683091a65549606a80d104ba09ec1a8815323ce34b2038c5cf1a86175469c847f195e54940388d40aa4b32bc12f81f92b2d01c669c84e51a8616cc0d8833d02861c543c3827f080e01c40068011209a0b6416f8d332a4a34c2adbcff5028556d6ad28d2aab670534ad4c5cf04c9516e26d945b0ac641163db87828df34114699427f89ca1012059c2690166072c37c8d2a81670a2469a8269195e09fc0008009016601cc8acc6e30e16456213fccaf1a6a0b94ad28d2b038e34a46a084812b5200e4696827f2b4203a469955a99a821204172826900c206c48118e7d81d2544a37cc1cf1a5202141448caf2b3e1be473e95a88df3350424081cf1a5202148f481b101b232bc073959f27de1be469c55b183620b9423f87d92b5f22cc82b8087001a34c420385b3243d56b68218d28ab570af418455a983f234b2ad3d3cf081556960e995a3827605b2ad0c10f010a06c41a1904cab3f036406680d505be0b946988d35249607440b646f9810a50f437c84d9007656768868d36a9c7090c3de800529c539f60e58d2b1cfa3502acdc5cf09b200c487187d91a71438e2468412909b07440ab43a98752213469e43a9a24634dc0788d2b06a634d4ac8833d21c617541d484151a71438e14290e304c10ea62d985d50b9e34e46a1847107820b9420087830ee256541d455999402565e13d8d2ca9cf040487254598a5a10ce0bf854b0865364607594e6874b09a42478289050e0a0c2e78caf1a663644696803928b234e420e95330dc61ba437590890eda1df43938753074a552469594e71a8155c62b781dc874b32bc6c88d330cae194c35d860723c234c47dd883d067a34eca2b87d91a4e0d4c69a82d7074a0bc41ba82b11f99516601c85cf091e12347ec94591a6e181c21195330dc642243bb91e11a6220f469d845308de0f0c21a5513850e34caa2cc48d0ca5432e3178d3508e220bc69785b321960a248ee50cb8b6620bc69780f11a5603bc0da806501fa34cca468d310512487a417c0f11a5603bc03395130b6616dc6a195551a7620bc07e8d3305aa516493d482f8916024406d8d41039e13946948085219620bc69882d5297e34caa89c1f304a25166a898736a12f03c469581b528b234bc84b927b05aa54de699952b852244daa2cc289198f03fc0788d2b036a40640408cc71a6d414e0788d2b036a09a413682771a5e34cc89180fd2a52020469b9541067a331e00e83c104c216cc6a084e5198e050a4ead1231a6e0f0419e954101e234ac0da84150802414c3c1462f8c5e34f40788d2b036a03bc1a189d520aa1c94a2c49d581e234ac0da89d4aa2703c469580ef036a1c9ca2cc57103b948561a181f304da0b8412690f78e6e421c7f99075001204f2317c34301e234ac0da862f1a5e07cc13682e1049a425e39b90539fe627563ec81428c5f18bca2c49c781da06d415890f70ea21c9c461c1dd0a8a075a317c0ff068603c4695839b041a06d409d83df0c5e4684a108289109a34cc16b85b11a6609dc4e68833041a019446989eb042a0b44829921f08fe173c6a1484d851244da317d5291a6609dc14489d28c1b0d0c69342f38c1a3f52078c0fb05e634e4461862f1a8634d40788d330522428a179c0fb05e634bc14487b30c1b007c04042f381f63f8c696884d04d2183469a943f0e6e3fcc1488d330682057c69382f31a7e34d40e0814309ba3502426c60d1a6a091407d816b1e32020469f8d3702be007c8428d2706b6444c1a481c11a8627542108d3d25163f42078c9c71a5e03c4a9590968c5f230c6a1862f1a5e48541488d33109a121ca9c8d3ca42b230c6a1952b01f6428c6999097a42a544a583d27b1a5918be07d862f13870a24040462f8512007413085d50b9e34e44618d428c1b55c442643c9a38234ea179c1c105ae05ac65780e91b1609f469790610ee61d4c1d483a305e20be435d83750562196c7e68d31010e418c236862f1a86178432b40f181f63f8c6968269287e421c3a7873b0f0e1cdc3db87711fe61ccc83b82911a660d0417088c31a8603c4698808f05e603640e381c92a6e2c1c69442f3811e03ec03394371a7a54e406d40f19186350c07d8fe31a5a0acc8f082f305e2))))) (q (q (q (ReplayFast.packedGroup 6 0x34a41708085206d053e0598d3d08e6051465780f11a5603ac3178d3900e234bc06c814f039e34d417083490e2216cc20891c109b234ec0449056829f01c46978145195e053c16a8d33051634b40f98d29016634f40788d2b0ade11cc3178d39036203641a2910b04da1c4c38a902d0f7609442d984112382136469d852d0abd053e694808523d202cc69e847301d601c469781b1068a41320a2c14f016634f4075862f1a7201c469780d9084e108c69f8d371fb244342d985cd09b213d46a08d431a4e429c1718145287a34d40e78d28829f02cc69e9587016634f4075824b1a56053c69a81d11a4e35042b781cf23d201c4697834520f1053e0598d3d01d6053c37c824b1a5601c4697806303620b840638727105f55c46a0471180e234bc0598d3d01d61be40d882e10c5e34e41a481451fbe13641348d628df302cc69e80eb0c5e34e40388d2f01b2022404280bd1a7634a41e981cd039e349c69a814509b2102a17dc4f51a4d092e0598d3d01d601c469781b101e207240e58caf1a4e4b3c69a40eb81d603bc17d424781e234aa0a7c5b3048e32bc0788d2b0c5e34e40598d3d00e234bc06c840d082247041e583d509b234ec232808923ee053c693883b1a6a073c69485371a8214b45d942478b6618bc69c80711a5e06c406c8247081a47041e58d3b1a6e022401d8275217d091e0388d2f05c2092c1238d351966240a317c0711a5e18bc69381d11a6a0b840598d3d039234ac07786f9195e107423887fb0b6e1c446a147fb84ea1b4a388c0b31a7a18bc69381c91a5603bc23881cd1a5202140d880711a5e018c0e88d3505c21ef43cd8d410ade1be4657841d093611447ee865b018e1edc06c85b30cae1aec94d85610c0614a429682691a7642fc8fc803b1a6d1be63178d2702c602cc69e862f1a4e07246958d410ade34fc2be841b09b6053c5e7462f8fb202cc69e86f91a5603bc238862f1a6a073c694943d00e234bc16a8d330c5e34d40598d3d0df234ac23880ef0fca32bc0388d2f051634b41368345105d18be0598d3d0df234ac23880ef0fca32bc0668fe30c5e34b237cc0b31a7a11c40388d2f01e2071c0e58caf1a52350469a80eb09ca1fea059c0b3195e03c469580711a5e54ac69982d501da01c46978d41214e32dc04280091a5207340e78d271a6a1be41a48711160d429e23e90a71a712c1e0388d2f016632bc87e8b06996f02cc65790fd1a5a01c469780630362031c3808ff3205a448465b8d26a24301c469781d11a6a0d0493d4cb7816632bc87e8d2d00e234bc03181b10df247a40e792151a691be60388d2f036244aa059c0711a5e02cc69a81d1039e349c69486f91fe6442a37cc0b31a6a35040e781cb1a56039c37c8d39214e34a404280711a5e018c0d886e9216634b465b80c6a14f120423c880b9a86202c69d4cb780e234bc16d82d5214d1be60598d35039e34a404281cb1a56039c6a081d11a4e47a40388d2f036211f42728cb711ba4fbc7f98d3305b61ba469890b31b2234b2059c0711a5e06c406c80cd05c21be469381cd039234a46a08d2b010a039c0598d330cd6448439081dd0ace12d2890c0711a5e018c0d892110f7a34ec240847d1a8634e4405c3d3222502ce37c8d27039234ac07381cd1a5202146a080711a5e06c406c80cd04e602cc0ee8567096a01c469782e100c606c432d86651016350ca7b874a81671be469381c91a56039c0e68d29010a35040388d2f05c2018c0d887210e4e1ef48b0847d0b6602cc69c46f980e234bc1a482e10362448437c8d2b01ce362a890c0711a5e1c4c816827500e234bc1a481b110ca473486a80e91a5a429e6988d331b230af48534cb3a06601ea1e4c6e300f5054e157844f06ea4482059c479079101c60a981b124fe1c2c0388d33050a32bc059805f23ba34d46a086e90dce1c9c6598d2b01ce0774ad28d910ace349c69e81cd1a52021485c86691a86567c2409074a173036406684b49967072430686f880e301c43c8c0ed01d20bee69580f1195d02ce93f870b05f6054c0d881d1039e32cc69391e91a7202cc09f8d432b3647aa038c0710e9e1b9c93b407185f6054c03887911a720a0c69685d51f7634c416990b88f2349fc385815300e232cc69a82d705e20a0c15882d724fe1e4417d8d2d056634c41008fbb055216cc2e786071a82350c35e8d22996706c40e881cf1a4e47a46598d40a4ff1b8c93bd1dd24ee32ba82ec2d30566417293bc28902a547760a98287050634cc6968cc781d2525a17dc1530506054c69682fb2a25271e69b8fdb1a711be60e481c70df10bee17d8caf00720cf403881b101d201cc371876d0e16240c1d18d34920707440e786f9ab5a349a1d1c0e905ae1dec1d182b105661be217dc15304b60cf40d880f1050a0a040a68d2b1a5a349c0598d4305f61c4c82181431a5213640e792011a6a18bc69c42fb82a602cc6a18d3301da34b412d8257067a01c43b9875305f634d44e3916924fe1be669883751f990bee69980d907660eb432b86590cb6181c17d873d05620a9a184c4111a71054e37c8153195e053493b415382a61be40e48d2b01ce017c6a081cd1a52074469a80710362033403986e30dd61b9c84487531206097ca4481f103f234c4696927f2ae60a6c699848108e60ac41848d430cd234f2481c14d0df1054e37c80d501a2) (ReplayFast.packedGroup 6 0x18f21d5c11b1a52053c697811d016e00b49358d3106820eaa2f1c5b31a86046c69481bd0736053c6978063023e047405b801b005a1a142c9858b24d634c41c581f706f2178c14d82b12ad6235c134823d1a5a08446a086cf0d7a2cb22f1c085016e04243a190770e3a1bec0c0847f08f614a469c8ffb1a750eae0de839b00c6021414a837911d20e2c5688737210e1dc483a86350755053e0a4811f023a00b4133814f1a72176e2ed85e30d09053e08f811d005a099c12f811b1a5202dc1448caf1cfa02f40a7494b8872091e1ba957c829f17641448caf1a8611fc0328269010a408c01c82831a5902f60df8d40816f053c6a1802d017a02dc2e78266816f053c6a180bd0b9e0c8c19e814f1a86091c05e80b7005a098413482871a660b4c16b8d311a6a185c1a983550d0a349c0918d2912960a24657494ba15a1c7e01c871ba43634b20a7c247017a00b431382d91a66053c8b386d7850e09820a7c2d91a6602f4016814f05530a1c12f414f848e0b7c698861b05b234cc1728d35029e34e405e80c5018202dc084802d067a0c8c1a983550d0a349c26481231a520aa42d986d7195e32dc4ea8d3c8daf235409e8d371fe63f4c8b986e91a7a34b420e94a8855309845008269050a34b465780392159053e12380bd055234ec36b8d4305ca053c69a46d7805e00b48f585e10c2a0c8c36b414f804e008403882a91a76122406d8247017a00bc00d802d05be0b640a78d311a66186c902871b04ce097c2f182fd054e4b349ea816c8e370aa469d8489048e0b7c698861b005e0c8cad342a9848e02f421782a906461c6c69a83530e3e350c16c8d331de6187238fc02f0bc2438c26292c702491c6e1918247017a00bc17282dd1a8634c42f086170daf4f3c87143278042009c07f9046855310bc12380bd005a099c8f59166848f02f41548d4305be34c494e82e5048d0aa605e8109005a0aa4243848d091634f469c8d411a760c9c133833d0bbe1b5c69384e521f23fd4a2b46d7805a02f41938267023e0d641a98d35288a44822efc41d2aae32ba193c5cf01790aa605e8021004e00b403880db05520abc69882d31a66173c329830304c10aa6013802100e2036c05e802f003600b419382a90bb2099c32982610cb20c0c1d795311a6517662ec85de855300bc1ba80bd021200b408f84c90246349c2278d291a760aa42d985e11a72252c6a042a984ce19641d7926b1d2d02f669782e105b634d469883811a5e0b546998071004e02f42b48caf05c234d401092051a56484c69e82db1a620b8c6a180c5016e00bc01682af0c2e0ed41dc8323279e47a43248d41023e438c69394471a7102f669782e11a6a01c405e83b905b634c41708247870234d205ec2e31a86122c69d848d1a720f146a08021242634f416d8d3105aa34cc1708d35018a030405f80bd021200b435d864d05520abc15e8375071234b469481f30a5a2cac38d871f0dae1eec01c8561195e15bc123521385c6350c038848721a547a636286170d092f5e26c856b0ade34fc69584f501e234e4657841d28ad270e245861524251b768f48d41040608149e08d3f040200c400e840d1a8634c416f808701d6033c2448d3b0c4a18242ac89c3195d15662b5847500be109c836915317d22fb45eb849f0ab21b728f4c031081d3f760dc8fdca3bb0184031955d1a4d473623a847f08f634f469c8d3b01221fba895cd2b01ba34cc0da833d00e209f48308773074e44ac09e8ff30dd2525c69685cf243544ae0da8109000647a4408909ea2430b7469850978a8a0772385c1c100c203ac84b910b0dc61b9c3be870b028604f426c8009002241cc6a194431a7211c43f095730b66487c698510b81d649c469b90b700ea10742138d391a7e3bcc2ea93c1081d425e0e0806101d600040038003007204f4696871520aa28043c385b30fc234e42f08d4320e711d41729074a06f440c69f46c384e61b0a237c0eb091e34ec229846f0935373624680710ad2006437e4d639a5e07cc69c872d0e76421c3c3955308fe0b8c2db80632a06101c69b800d009e35040788d2b037241d406e80ed01020a446994cb7820a0a44038806719e6422c6a191231a6e43f46968cb71a5e07cc6b187ef1a71358e6a095051b9a1cb469f873b02c61e1c69384e52a0532de0388067020a0a44679908b1a8635042408081003e43f469695290f660cf41d48d39212e349a659d5731a612c1e0738074945703c46578d2f04ea34bc2d980f1195e107c23f883b24ce2344481cd2d1b2234c241dc73b20821e1c3718401000e01e2388c41d01d611fc16f8711038a070c0dc8d351a4e34ac41d85b3120520ee20e80eb08fe20ec481c90304d24a541438d2e92070404075830d02c2196c69f84db0ad628ac202483b8b6e34bc143835304c91c4620e80eb08fe019416f80870f7a1b8c41d87110b6e34bc5008d2d0072566403b4711810e0b7c23f806501d61c0c3c387bd0dc61074388483b80ca03ac38187870f7a1b8c20e85b30e2349cc3f046f981d6019407891231a5634dc0dc841520e50a7616f829c84a30944317c2771a59094690d82711a5d092e45983fe839b1754697414f80e20b642b48d32828b444c6a140b381e234ac69381b5251501c66a080b31a7a051465780f11a5615bc23980eb00e234bc03181b1029e349c0e881cd1a6a)) (q (ReplayFast.packedGroup 6 0x46c69481b30486091c69d83571a860eac013802100e205fc06d80dd029e34bc0318085016e0424017802d018e1c0438e87b9077a235c31e8d310c0e054a121c2431a7205fc0179114877b046c69481b302fe090c69c802f0d7644540a78d2f00c6046c6948085016e009c010807102fe036c06e80c70e3a090c69c82471a760eac05c8d35023e0474084802f1fbe235c19e8d31077a0dd40c08529089e186c34284f90ba2104a121c2471a760d5c6a183ab004e0084038817f01b6037405c8d35029e34bc031811b1a52021408f80b7021200bc2db847f0ac234ac0d980c70e023f7c8bf82430e3a1ee46a085e3067a004c30384070c7a155435d95430301091e1ab8d430756009c010807102fe036c06e814f1a5e018c08d8d29010a02dc084802d08f610cc35d84571a7216dc2b08d2b0366031c38088d70e3a1ee46a08d311656091c31e456181ba03c48f7952d252a32ba22bc17f005e102c21986bb06ae350c23d8027004201c40bf80db01ba053c6978063023634a404280b709b235040df852d018e1edc2b2443386ae350c23d8027004201c40bf80db01ba02e469a814f1a5e018c08d8d29010a02dc084843302aa0ef46a08375037e40fc5954433886634e41ab8d4308f60eac013802100e205fc06d80dd017234d40a78d2f023634a405b8109005e104c2d9863488670d5c6a1814f1a5e16dc36243578756009c010807102fe036c06e80b91a6a053c6978063023634a4042811f023a02dc01784330b8a181c37f8d3b0bba0d5c22b86850c2e0eec698833d02aa07dc86a8733210e41dc3c99075053e05ec2b0435780e202e41ab8d348bbb01c408e811f017234d42e286ff1a7610cc2d985dd0d8a34e237fc61506ae1a122e2c43302fe047c08e85c50cb11b161d58027004201c40bf80db01ba02e469a814f1a5e046c69480b7021211dc31acd4100c602140df8fdf018e0cf438e83bd06ea2caa219c3ab004e0084038817f01b6037405c8d35029e34bc031811b1a52021408f811d016e0424017802d0d761b143428d41037e10cc69d84790a5a031c38087030e3a1edc8168799165615941ba84d90ac20abc69890f521a9158630385930872438c1e28d38875705fc08f811d005e0eac7db8d388757009c038817f029e34bc1d58d432a1634cc2b486ce875700bc08d811d023e05fc013802100e2036c0a78d2f0b8a115c06e80b91a6a018c6948085016e04241ab86851a8206fc06387030e3a1e641d58d3b086718542f143578d8a0d5c1dd43ab837e0f14a2c417f829e34bc031811b1a52021405b810908da158431a817f1a720eac219417f8c6a09a40a78d2f0ac205fc698846d019e018c08d8d29010a02dc244848d1a8234ec6a181bf0a5a1c0c3cc88092a461b3e13a8cae8c6b053c697856102fe34c423680b91a6a046c69480710c6a34e4244848d1a8234ec6a181bf0c12431231ac14f1a5e15840bf8d3108da018c08d8d29010a02dc08486350867350c2458d411a7606fc29683c5018e1c0c38e8799086518d6236811b1a5202dc6a085b7037e235a2b0c14f1a5e046c694811f01d6075469e8d43090a120c69c8d410a6e34ec2db852d0ac232bc07480e71a6634ac0b08d3f083e28ac5ea456181d634f40788d2b01da54da1d5d50b1a6609d4a838cae82ff046c69480bd08da033c05c8d35029e34bc031811b1a52021405b80c70e0241d4381871d205a1ee4837879902fe350c1d58489090634e469e85b70ac2004c39682692a1634cc31a8607206a18da31ac02d07020aba2b0c46d08021f8420d9551195d0eae08d8d29010a02dc236814f1a5e018c063871d0e061e640bf8109005a34ec1d582af06ea2cac6a043ab9a7611b404280b700c61c0c3cc860723320eac2968d40875711b4017801b087210dc1e1845107e634da0bfc46d021200b4246848b1a72350469d852d16560f144a540b9829e34bc031811b1a52021405b8109005a06f405c81d507561c742b0846d091a122c3818d391a8234ec3cc852d16560f141bc817f0871158605c811f023a171405c81d5023634a404280b7037a053c6978063005e047408f84570e061e641d5871d021200b46a085611a7614b459583791a6249ac30b86070d0a10e41e28d3909f2438a2b0cd290ac2178e298844e8ac3018c3038619207a34c222bcd4108fa11e469c8d3b21c6270c22b43ab8172075408d8d29037a053c6978063010a047c08e80b7005e031c6a0847d1a72177489c41d58042009c03880dd01d6036c2438d3c8173046c69481bd029e34bc05b81090042009c01680711a860eac06e80eb01b634f424284831a72350469d85b70d7a14b42f184db1a7e02e43ef87971a4620140bfc60724d634c205cc0eb1a7a35042418d3b0a5a02e438e87b702fe15840ea81611a55178e90c90450ff90eae6a1811b1a5206f40a78d2f00c6021405b85e32ad61c040639075205a1edc83783ab09b218d469c85b7080e004c37f463589b2046c69481bd005e13d46a08d3f0d7a483489f8d3c8757046c6948085016e06f40a78d2f00c655ac38087b9205a00bc6a083ab0b6e103c69c43ab8d7a053c69780b7005a348c303926b1a6223a419e83aa8bc7350c0a78d2f00c6046c01785b30bc61aac35683ab0c6a11d423f8d3d1fa234e231ac6070b66350c69481bd010a02dc38087b92b2a) (ReplayFast.packedGroup 6 0x9f402f800b00b64fdc0198d3b0796022469c84772a32409c38085b305621dcc32b83a7054d0e8e6998d2b195e34bc1d18d2705aa09f402f8791001601c40ab8d4109b213d429190a7037234e4a8f87810b66106430185fb1a6e16bc1494433816e34cc24780b923de34ac07f8caf090e199416e8d2f0746349c1ab82d504fa017c3c8800b00e2021c219833d02ae350429190a703725234811951f1a5a00ec2d98d370b5e17ea219c0b71a6609f43c890d50e6e1c9ca9088c287470d143f14357891e02e48f7956485bb34cc13e8d2b0f22173c90d86570ca634b430394970e7a1b8c7dd876d067a564489583a32b1d02e66998665090e01c405c8eb501b6023c69883571a5e173c32b86531fd20b721abc2711a7e1994243835711a243542d98341068a195c3298d351a4e3fa416e913286af09c416a8791210e41043a786e305e20acc69690fd195e01ec212841f1a6e34e41e591128173199424384b5096634cc03885751a8234ac85381b906ae34bc05c85b30866194c91780da8867019c0348413a05232ba1abcd330f2201c403585cf24b64344141865304d255ba05cc79100e2018c16a8271117a547c6988caf011e019c06d40b78cca121c038810506ae16cc65b85cf0b9a32bc6978d3900be12cc25a8275016e34fc2ba8d411a56429c0dc80e711aa34dc22d8d3b08260224693951d00d2434a05bc275083e02dc69b845b1a7611dc1e2840110761e1c46886ed1a6201e46c8945a816f00ec1e0807104ea49d403c8d270dc601a43be80b9016e10021abc071090e041422b8d2f22be19941ab84b3096a15d46a08d2b037210cc65784131a4e01a491780b888af0a1c92d44338ad20a44894441380e2039c6c590d305b623bc69843579d6a121c33286571fd2457c03880b905bb53ac2fd41d589b655320a9c05f1f763c8c6988d2d010e0b7401c90228283527c69c82610b6601c42e78d43239a23540758121a26e34f2084d0890c4e01c40908d310c12042469c85d524ba34b48f08d33050e098401486dd0fde34f2090c47b0c4e10bc0908d33050e487c8b3909882430804044800b0f2204847dd835323ba349c3de81bb1a52048ea80920882431df403885b30baa17242e98d39078a101c26c93d51a4e1fe46a04109878a1ddc23d88050c1214f421a40c7832a34a205cc105211502de0058029003200ac0488d3b08ee34e42e6925e8017050469c954100163502010c26900f5002e016800b1a5e008419e825f016e1e44a8940b7818e34a40a98021067a00b40058d2f04ce048c09085d903aa34c404380b91a4e070c0a08d3909ca02dc0848a2c83ab495c8464021801634bc0a980b91a4e070c0a08d3909ca031c6948123024202dc084802d21f21c543c380212106021c044800d1a6234ec20383890b664a74133861b06aa1a12010c02d0041054e0058d2f005a34d40a981d500431e4469980210b661b5a0eacd35028234e408480b91a4e054c87c87150f0e002c69781c309ca031c6948121016e00b4841800d080e16cc1ab82671a860d7c8d286a90d7a238a0e6c5b310c5002e0e681411a7207546a185b70172349c0e184e5016e0424010800b2105075605c8d270386050469c84e5016e04240ea8a2d06af031c694802f005a021c0448d3106ae34ea1dec619055d0eae2db950b05510d5e2458619055e062c22743278386362a154d17f2906101a063c1411a7202e469380b7010a031c69987911a8211f49f740c78552350c0638d2f0172349c0dd80b7004e01c40ea83270ad2362c65743278552350c05c8d27037602140a08d3900c202dc236848b090e1c0c69d8d411a7a1e1c1e284e50bbe0ffa154c1411a72031c69785b70172349c154834500410aa605c8d27018e34bc1a283568043050469c80b91a4e0424010802700e2037407580db1a7a120c6a0916f1a75031e01682a9018e1e4436b8d32818f021405c8d27037602dc03082a9064e031c7f981411a7204240168267067a565a193c1412abd0aa60a08d39005a0eac154825f067a550419342a9855234cc1d580b91a4e06ec04281411a72018405b85cf1a860a2423f8283195e1ef469686e3292d0aa601682a9010a02e469381bb016e0eac0a08d39077a34f42388109067a41321dec287226d0eae2d981411a7202e469381090042009c016807101ba03ac3c880db1a7a34cc241828704be350469d833d22dd0d5e0a08d3908fe0c9e05c8d27010a06ec08480b72099091e2428d3c839b02e41a28d268283050405c8d2702fe17540a0833d0172349c016826702ff0d1469741418282350405c8d2708da070c2428d3d01d6042405b84891a760224826414180e2091c69e8141064e32ba0a0c17f1a661e44017840d0b66102c05b81411fe652940e6417f848e34f4010802700e205fc082908b2ad9091e6a080eb005e10342d9840b098a136405c8d27016e04240e18473210602140058d291a5e04842ed41b3836601da121c2730d8606ce002824c828302e4693810909b205020bfc0b91a4e02dc084802f0042009c03880db01ba040469581b5209a0214694812102463eda0a9c0b90c19053e2448d410a5a34ea05ec0bd1a5102e608d8d29017a009c010807102fe036c0a98d2b23de0d5c6a194e71a6611d41d580dd017234d40a78d2f023634a404282432a21054e1ab8d432ad6))) (q (q (ReplayFast.packedGroup 6 0xb8c1d48d370796103c8a983c3084e34fc27a83271a4d0f0e04480eb002232bc00580712a6642fc37181c3037e07143be8d271a5234d427c84f717ae06541c392630d0a11442d483ee8753123c211845321b20f0ca9986290dc61ddc21a42fb8b6601c412342f9a6fe14b421c40ad824234bc2d990a31a8616dc69c91c1015a34f48ff8fdb08d102b605682bf06090ace213856b225e54ca056c0eb2146350c0908d2f0b6e34e42d991c11a7611ec04482e3002232bc69881f70c1202b469b83cb1fb2103c9fe8d410562188414e85590e8a34fc57f82fa815b1824247847b0076108c22983c3015a51fc2cf9106843309bc0f980392a66086439786ea848f01b406d802b0819048614381210b660a1c90f8d3100e20acc6a1925b048e34e40088caf05e71c446a042b3850e428a123c011195e115c1234251957600e481841d5a7aa34d20bfc2b305e904fe04091df29f503c607f82f28167176c0c6401181e234ac1288d2700c206d40598d3d01d60044134829105120a3c6998d2f1a5a55641a2927b0e6e421c8168ff30e4e1d3c09e85df05f200242488700802302cc69e80eb01e234ac1288d27036a01840ea8d332ab20ea46a180111a7217348e08d3b1a8248442b790f28023094469387d901e234ac1288d27016634f407581d51a66556423881b5116604fc667905700220cf420385b304ca05fa09fc2511a4e02cc69e80f11a5606d40758009027e4154392882e849711c40da841b09be092c0068dd68497106c12543a9816634f423a81d51a66556407580f11a56094469381b500c235042b785df0e521c843a987bd23b2021c00482711a6241e4697833d291107560788d2b19e602cc69e80eb04a2349c0da806101fa0ea46a1847505160204696801f02de075469c87b31a5e0d1417190f724f507560598d3d04a2349c1fd81d520a6358a1d4c0b31a7a03c469580711b9a15a469c95551a7502cea9b80b71a86094469380f11a5603fc6a0848121fa34b40da806100ce01c43c89559075202cc1448d2f068a49ec843951b20e902ce05b8d4304a203fc040801f1fa21ecc05943a9aab21e4405b8d4304a2349c0788d2b1a8212040da8d390ac6139400e804f116634dca8183c11a5e101c14485b32b5e0cf41314251aaa2094469e80ff1a82100487e8d2d01e234ac03380710ada0ea42428cb71a6609dc2ef87290ea64174305d0d11a610ea60788d2b0752094469e8d410ada02dc6a184810802136469c8563009e34dc93487830e4e54dc2efc79103b9158e05b8d4321fa34b407f808104d20a246b1440181e25484695425181e234aca90840104a23502200c3a901e234ac69d95551a7213d42ef8d3e84a3100469991231a6e03c41488cf304a2123c1d480710ad2350c2b184f50dfa0f4c69f857d0f6610844fd90851a5d158e23984011a66448c69b825101d6123c1d484d901e234e420a83c107fe1e0c83787b70f3e158c24f862d0c621be40b1857d117515a62458568875303c40b18d3f0c160ea469c8d3d04a2106c6a0857d09b62f3a1d4c60b1a72002c03881572ac2058c69f80f11a5643f405b8d2d1a8635040dc856d09b60ea4699879104ee07746b1872520de54fa1d4c0b71a8643f46969123075252ba305c1631a7e03c46958fef1a8206e42ef8d3d01fe505a2efcd3b091e10046998291224603f469b846523ee395c4fb440184a203c4075848f02c635042be847301e234ac0ee87212ab2224c44787bc84a303c469585732aa1092e0da84df049507560788d2b2aaa34ec1fd81631a4e177c83784011a66182c69b85e30b6609440ea460b80ce002c02793f703f218bc0ea45e388e2105486b440188e2448c07e828b2a5234dc696833d082a0f0482990cb0801177e39280f11a56058c69381b501d620ba0eacd392b2603c469582d908e20194075828923b21d4c0b18d27036a20cc38041b39a7234bc0d98d2d03e6178c6a1872d210e1d3c8ec41b385aa0194075846d019e002c0388ff91a86122c69d8d4101120f142ef81d50e021ef483a902d0dc641bc1ff9547067a06cc7f18cae83ab06e40e18d2b1a4e03c40ea8caf21ba515a2f1c2d505ce122c69d8d410bbe0224075846d2a7232bc01c9549217e138e0dc8d2a86ef0b9c6a1848b1a7635042ef83c5011207c403280eb08da002c038824503f208046968d3105a60accac1870120ea33343a2906f23c20ffc200860b2a8e138c27084e522f2349c1bb958c8bbb070c0e2958e88af115c24682870dba527a22bc5d100e2115a2edc37522d11766699808f04ae096c13e87910bb234d416b85db054e0ac43bd871a8bb7564419e879100160dd418f91690ede1dcc37390612ab60d6469345d983a601bc1a9816c8ba3174414382648ba328046968039020234ac0828d3d00be0374ac8827b00e60a1c373921f2b0e34c4ab995852b1d17160f890bd1a61159669680cf1a661594329883d2a75159606e865b093e15862b58d4080ef00e406e8b0700ee34ac13c81011a6510ce101835104cd0e9e1398791217505161e58791093e19740a24357883e10944e340b3816634ba16ec58d0b6102e62e7925a816f02dc6998665090e123c05c80c9019647bc07f8d2b195e0b746978357086634c41d1952104fa1e441d38d370076433484f86e90e4e425a1d3c2d50f220cf44628d2d03f6) (ReplayFast.packedGroup 6 0x34c430480351a5e07dc06180ad05aa0044657827300162344399873b20ee1e4c3ba829f0c6e0dd432d84b308a210dc294817b018d04460738d3b0112042405680351a5e0b543c880e71a7602240088caf00be030c05e8d3904e616cc7ed8d370076408a084c0c3015a00d469782d5002232bc139879100be538a073c071017a34e4036905a8187429c6a040bd801601c405e80c301ce042426c956702ad02f601a8d2f017a34f40758011195e02b413982d502221e44369841f1a7e5484695816102ff54f46934111806a34bc05e8d3d01d602b416a8011195e09cc3c8800b00e2039c08484d902ae0cf4a8c40eb8b6e03aa084d541017a34f405680351a5e0b543c883ab01d702dc6a140e7815a00d46978011082502f61fd80ad006a34bc16a8011195e09cc3c880710366107423880bd1a62023c06d80691a4e039c40e80ea81cf07040888d34817b00d46978011195e02b413983fb0366039c69a81090222349c899808d0179044603881bb036a34a4695808d11ee036a084c0351a5e021c2388011195e107405682d504e61e44075c05f01d5039e01a8d2f03ee039a075c7bd0791039e0088caf083a02b401a8d2f05aa09cc3c89563006a0d0469740b98dd61d4c8ec403580d602b40088caf00e200d469e905b1a76039c69c827d0171039e01a8d3d00d601c424280db0056175489f40b99a8200d469e80ad002232bc05c841f016e34fc6a180e70372070c69581611a4d039e16c83c508ee02243c88011195e017c005807120ea1c04837877301ce1fe42038d272a8e0d4c19e90a91a69039e16c8791002232bc02f917d0dc616cc90d94971a5902e623b8089006a34f40568791002232bc05b8d4305b202e436c90bf0b661c7a05cc011195e071469a8109079100d605682e7002232bc05c8d3901ce16cc2e78d432a1a0b6432e80eb04fa1e440088caf024200d4003803b00721f8469b8d2d0f0a16bc0fc8753047a0ac417a40eb8cba11c40088caf083a1e4437186ed0efa1e842a940e7817234e405682e7002232bc038921b1a5a00e413c81210dd61d4caa580e704c20ddc92d40e7817234e405682e7243634b40088caf04f200e409086eb0ea6552c6a18791074a196c0758d3101ce3eea075c2d302fd039e03580ad05ce0044657807121a21764aa48d2a817302b43c88011195e017c2ea925d1a5a350401c827908e602e46a186dd05b2099c2ee91c11a76022481140b98baa01c42468246815b00446578d330172039c69e80ad1a5e175422b40ad802232bc13a8d33017201b4056807101d634b41438d3111a21ccc83b829d022234ec04880da822303ac69682871a6234cc05688d10e6641dc14e8111017201b4038842f01b6210c2e385cd0c4a350c3048844853b07dc0888d33017212242468d3b1a86429414e42878222039c69e8d33017201b40088caf00e24344ad591730912196c69b8d3b0076108c86c40eb81ce34f469980b900da02b40088caf00e203aa088c0e71a7a34cc05c806d015a0044657807104d20a341438d2d1a5e03ae07586e32082562c9338d311a86123486840eb802232bc07590b281cf34cc05c806d015a00446578071016e19ac24291ff1a86434425a8d310ace0b7c0738d2f03ee42d4134828d049e34b439b904100721edc37190cd1a5615d46a08d3f214e01e48598425016a34dc88f845b09b234ec295855e81cf0a1c2ea925a817302e433580e71a5e0a1c18640e7817219ac0888d39002232bc0738d3b04a234dc20c8d39022202e433580e71a76094469b83c1016e350c10c82e284a3116c25940e79a7202e405b8d430cd604440088caf078a09440738d2b057a0b8c134830c85c711fc827944d03ee240a15ec011195e107c25a85751a7d094604480b9016e350c1718d3908fe19ac08880ad002232bc005807104321b4c20f84b51a7e15d46a08d2b03723f7c154833d2a8d02e60888d39015a004465780711a7a03ac20e8471057a34ec861906f0f3e02e4698808f219e34bc128865b0cce12746a191f705c60bcc8b9826f1a5902e614a82bd1a7634e40088caf1a7a1074088807105f234bc1438ef30172433c31288f91a850be60568011195e430c3c2902d04ea234215ecd391a7a11c40088caf083a03ac08880ad00e202448678d2f05f209441938d3084a302b40088caf00e24344185830d00d20af41348d271a5a0d14128432785b61fea17dd573210e23a217cc11100e202448678d2f1a7a34e40088caf0cce350c171827505e7004465780eb2a29086600886ce822302b469c811127fa02b40888011195e428c89b8d431a7a0afc1798d30822300446578269051a0a1c6968d2f007204446a192670e7641043c386e3219a34ac0908d3d0906350469d87f92a9e4862090c41d2a6504460088caf0072002c03880b71a7a35040759171083a551c19e8250815b0044657800b00e2048469780ad04d20a34696803905f634e42db85b90b6a350c05b866722ae34f415880eb083a11c410c95331a821b8c372877d20821ddc395943f241e34d41968327091634ec04483c528ae1b4427084e52a8e1c1433b833d0fb6044486a82f8864f16dc6a185b300e2194c30390eb057e34c217dc5b305f634f48ff8fdb238211a217dc011195e02b41468d2d007209a40908d2f0b6603ac17d846d091212346a08d3b1a86)) (q (ReplayFast.packedGroup 6 0xec010825e807700d400381051a7a04046958d410ade0034697872101ba56440ee4013815a00d40088caf000e003469785d10d561b8c0828d3d01ba032c064800b084e01dc9388d2d1a6e4a0c0fc835123cd00363718011195e09d401a8007020a34f405680dd002232bc8818d3f09ea34e420e807a800f02b40038d3909ea34fc69980b71a5e0b540088caf04e600d406e8013084e34f400683570e4e16cc8b04013815a001c69c8d4109ea34fc0088caf1a6602dc697803501ba0e9c392879f001a34f4239856b0936127c0a291f70cba202a006c0ad000e34e46a084f51a7e34cc01a81031a5606e42b685de800f34cc05b8d2f05aa00446578273015a136401d86e30efa4104061800701d6093c0098402800f003469f80ad09b200ec371877d0186515c69d8d33016e34bc16a8011195e00d406e8273252a350c37687a120824224065800b00e234f4238926925120ffc69b85b30b7216d40038013078e09342b2946303f634c419f83410e0a34d43ed90eb1a824914159400d80761b8c69980b71a5e0b5400880ad09b200d46a0800d01d6058408340c380761b8c69980b71a5e0b5405684d9002232bc20e8d3d01d600346a0403b802232bc69980b71a5e09cc01a80dd0186525c039807b1a5a00ec20e841f1a6e34f48f78d3f074616bca6c40c39a6602dc69780ad09b20cf46a082d5002232bc139803508fa030c0dc8d2b23de54b40908243000e451439d40c3806a03740088caf00be0aa40758d3d083a44040008120816f02b40a880b71a7213dc27c90170baa099a05bc0ad02a234cc01a80dd002232bc05b86e3292e02f669680b983f20a0c12f40b7815a054469984d91a8202dc16c82d31a8655fc69840b7802232bc699827d211201c405b8d35001a16cc90d8fbb04ce1714696400d88fa1df401a80dd002232bc02f8405080e107400691ef09c61ef205bc47d0efa00d406e8011195e017c0e287bd039a054a056c03501ba03240088caf001601c40ab80ad1a7202dc69980bd1a5e0d641a8827d0172556a05ec0b71a6602b469c800b00e2055c01a80dd002232bc13980c301d634f420e80bc818702dc69982d5002232bc13980ad1a72002c03881572ace0cf401a80dd11aa1b4c12995191a6e107482080bb23de1b8ca848d2a816f02b469c800b00e2055c01a80dd002232bc0828d3d083a02dc69a83531a5e09d405ec07b0173076437140b7806a040469581051a7a02b469c800b00e2055cab3833d01ba0044657805f036e02dc69782e1118a34b405c85b30b6e350c333828d017a34dc6ed92711a761b9c41e8cb2817b16bc2ff40b9806a03740088caf05c2231469681011a5606dc02f88d51a6e45cc17d8d30816f00d40808d2b036e02b469c8011195e041469e841d001601c40ab9567067a037402f85d10b662354abc8d371a7655ec87f86e30dce350c3b68b3520e502b6005807102ae559c01a80cf002232bc0568161221a02dc0838ddb2ad102de005807102ae00d406e80cf01960044657810520ce34cc7e894b121a60b5c2ca86ad03aa34ba056c035002202b48f78174815b00d400880ad016e34ca056c0ad1a8600446578d3f084e002c03881572ace00d406e827d00f61bb43d08561028a34dc2e6948708dd02b669f80b9015a34ca05cc011006a02de0808174815b00446578427006a037413e80b900f500d60088caf015a02f469c80b71a7a039c01a848d1a82350c0dc81c31a56349c0b08d3f084e15ac2e54035817a34e40088caf006a34bc0618d2700e201b48688d3102121b8c82091428187030c05e8d3900da02b401a8d2f002232bc139800b00e2055c19e81090dc6410486a860a8213030c05b8d3d017a34e40088caf015a00d46978273018e5672061c0b71a7a02f469c806d002232bc05680351a5e09cc3c8807121a234c406185b311a24104371810909ea40da084c17f01cd030e073817f016e34f406180bd1a7200d469780ad0f22004465784f51a7e3504213856b23820e9c69d879f093605148fb40e7816e34f406180bd1a7201b405680351a5e0b540088caf04e61e4403880e71a62042469b803b084642fc0448d3b09124342084c0e71a62023c06180bd1a7201b405680351a5e0b540088caf0f22017c03883cb021241d40448d3b0912036a084c0e71a62023c05e8d3900da01c406d9087017a34e42448d3b0112044420785b3021104460088caf00be02b43c880c3006a34bc16a80bd1a72122469d80890df61c6413980e71a6201c40888d3502f61aec1dd83b9067a0dd41c4824d1a52003c0a7818082f7136405680351a5e0b543c88011195e017c06180bd1a72122469d80890e061dd43dd8273016e34f42468d430cba41fc1588d4101ce34c490686391a7e181c27784f32995044605680351a5e0b543c88011195e017c05e8d39091234ec6a092110e9602dc69e848d1a86197487640e7816e34f406180bd1a7202b401a8d2f05aa004465782730f22017c04388d720ea16cc37380c71a6e0f2c89c90251a85031e01d84232a6502de05b80bd1a72004465780ad006a34bc1398791018e16cc7ed8d370076039c855879481cf02f469c8485018e16cc20683bf01ce34ec6a1807100da04448688d31001620242948d41037206fc6958d29034a063a063c0e71a76350c05e8d39090a01c4036811121a2) (q (ReplayFast.packedGroup 6 0x467a159c5111f950aa687d8622853f48cc5e383e318010a76352864f0d8d0a1e22a8e5a848f091c1278a048127024c6a38e1f057238da12acedf04f633e2129d1470815093e4fc824707c227f2126c059221d091e91a89f884870154887421988fa139420342038d4a1b2a0f5c3b50d9507661ce8b4283ab0de439f41cd890611220e2c2990a9d06e608c92f0836715f42428502834b144c1fe934f2025063e307876906f5060618b94050b2d05fe08a818e82f701449924153a28e103a0a7c4c9098e3f3a0a2c6ab0283096c80a81510d0613fa091c031054d048622191268223166c01d4109805a006c11e40eb8c821b22073c317019704dc19d40bb819602ec346906d16d1032e346868b0d1e1a2463d8c6b1612320c0658ab902a214841b68a1b1f924d1a065c6890d1e2c243468c6b062e466c290838d29be0ee202bc057009a05c2063c38d077102f618b9384817702ec3448b84817702ec5bc864f0d1e02f45709131076622344458b59018e462c2a48956818f222c4469393277102f63468b68817702ec346868b18f231a405e8653090e030e2908576817b1a2c3478b050d1a31a489883b3187a239447394db095a02f205dc68d0d161a3c324864d11ce2c1463c88e518d244c461e83b301b602ec05ec5490af607ac4d140bb8d1612a42a38c0e817302440359330816f085478640b38cf61a0c1af40ad87fa1702044cd170846346a03dc581248501de89e94d701b50086035802080eb18a432f40738532530a038c2a30c4500ee2218622806b118c009c469002303e4054400f8d0219e41ae400d839e5062005c6690615001e0779134800b194432b848b0c45000e22e80ae8003001c69380112b4600040628035002232bc0808d3305aa0b5c6978d35000a003413c80031a5900160008035020234cc16b8d3505a634c416c8d4305aa34bc06080071a4e001469c800b0dc61f64ac0400b806a47bc0088caf020234cc0028d39083a037403d400580020b5c69a82d31a620b646a182d51a5e030401a80dd019e03240088caf001617847e2834d06aa4dcc26c955b2b021b8a000c03500020014ac391ee800b001c69380112b69000e01a81f904d2098435680cb01920044657800b069a479c13e8d37028234ca000c035019603240088caf001600040028d2f000609a4006834d06aa09f413d8d331a5a07e401081411a6d003613480071a4e00d406e8011195e099480f8d2d04f234cc08281010baa34f46958d392a6a1f92001c00d00020014697800f000e349c01a80dd002232bc02f9023000600e48268d2d067a02e2007c00b010e02146988d290402048a002c2190002001c693800f2a7a0012006c00702fd00160068d330432001c693803501ba033c0088caf00be1ef483a902311ba1b8c843800509b201ec12783fd0b660c22007c0071a4e00d406e8011195e021c04280bb1a6234a46658738801b001c693803501ba004465781011a5606d46c54001800e349c01a80dd019e0044657805f1a6a07040008d33020a34f40068d2f069223140078d2c801b001c6938011195e00d40008d33020234ac0068d3501ba4a0c696803900262034039800922b1004e0088caf250634b401c80350ba2001c69381051a7a070406e805f04d2097ca4482031a62174cab986e7221500060068011195e000413c827300e234b40fc8d2e800300d406e8011195e001c6938d35038200044328d2e800300340088caf000200e405e4001800e349c69a81c1002232bc02f803501ba408c0068d35000e349c0438001001234c40098d2d03f601c48ac803a80e30044657826904e6097c697403b806a03740088073195d004e69a8011195e00240038d27038200d406e834300e9003669a800d1a5e004c01d8d370016021c6988201011234ec01a80cb28c634b4004833d000e349c0e080dd002232bc0388d3300eb04f4819949680e3001c01a8011020205b201dc0130012000419e80071a4e070401a80dd002232bc01d8d33020a34f42118a0d00e900ee00980851a52002419e80071a4e070401a8011195e002c038803b23de34ac09e90930e26065c3b980b280770cf40038d2710ae004465786e304fa031a009c33d000e349c0e0803501ba0044657805f0f7a41d439090550026001c69381c1006a03740088caf00be002c0388d3d23de04146958d3320864594694889d1c01004e0038d2703820044657833d0026418c699402183f2479a009c03501ba0044657805f000e349c0e0907520aa0cf400580710202174469586ad04b6410c3858d29063e204481c400f80261ef483a904d0dc6421c001800f24e201d412a8d37083a16cc7ec8d38802700d40828d3d000e349c06e8011195e021c0048d31027a45cc7f98d370dd249c2006c007048a0d6a003c0ad02a2001c0568035002232bc0068d2f0ba21aac010400d806a001c08080ad0022004c006877d006a001c0808d2b020a34f405684d901ba0044657841d08e2485ca2b84051a8634ec2d994bf1a620b6ca908780804300343be8035000e041469e80ad09b2004465785d1250616cc6968039004230fc27b8d392b1247b2010c035002232bc00385d10b66041469e8101015a13641349171002705d427a8d38801b00d400381051a7a02b406e8011195e1b8c0068d2f0ba21aac0098d3f09ea13c469c9017083a) (ReplayFast.packedGroup 6 0x1554559454fa026200c2a745dd868a3b522edc067009653322ecc54b0a8e25a22ebc35304cd174626084fe8b974cbc2a485471305171e2cc84470c49067623a92c2825f00f407182b5021a0674097435786ee0d5a043c0870106360a2e2c4db09ba39322dfc4671cf6118a2dac66728a1157e29d89a68aaf189c9764511891e15ea277c44322cd121612985e488f30e5c4b144578c821b1a1e9c36715b9026e04d905f0e610dbe80c948a85e303ec88842178e56085a16bc53b12ad00de1cb803707a61afa163c5790453072c0f541dd890a15da0eac53f126506fe577836b13e900de01b922107a606fc9cf8b82837f0e5c29f853b12a504fe4b180e98a922d9202fc5b5128d00de290857707a60e5c2908393006e46d42dc85211b9e05448f8850328f63faca118485270a4dc4902813f10e100de02f838f07a60e5c05581910a42159c748803701d20b5c16982d505b23a547478e8b1d3a023c035851081d30544706833d09b20e5c1c982b101d233240ea81bf016a038c0768d651d0e0b3c0b28e8906de37220dfc1bf05e1075613b90fd1d1106fe3a7875120aa1c9c81588b91b92059474340e982a201bc074877b02e23a2493c81bd898a4d1a01bc521071e02ac02f8567076a44c41c783d3072e06447488e9505ae0e4c8da803726b6117c1ac82691d2a0ac40de8e8702be059474d8e0b1c1a37242ab81bf068635941b782cf1d1106fe04180e305e21d4c57f41bd836e077201bc3d3071e0e5c0c88e91199203a41588037076a0b3c74a8e8905ae1dea055c52129bd00de0c883b51d2235946648e9504fa038c01b82d72931017e290805f02a246d41e985be80bf017c29094df23e23a0c2b384d9072e0e4c82d80ab0a42140c24291f101b60064013813929ba44da055cf6d1ece02ac723405f8a42537c741838f00be06f4a3d85031fd60ed486483b9222641b20dec1511046445c83683b6815706fc22b405f8a4215e42b383d309b20e5c1c982b1045202ac16382cf09de06f402f81d508f2157c7a684571c7511e677e8e2508af14b423c88ed08ad157e26c81f505361d0482a84571cee14b48da942308bd07567a48efb1cde07d4386845680bf13640a8815902be46d402f8d1f1e923bec13e80e903a9017e16b81bd0b96017c074855f1c0e3d3477e81f51cd1157e042852d08f2323a277cf891f023cf40df852d08f2157c3da87b720aa13bc22b8d0d02be394a114c52129be47c42bc8e8302ee159c26c82b104523e240df85c51ca6115c82d87151f021eec29684790abd17166cc815902be35b4686827d164508a6898852129be15e474183d309b20e4c15885c501c646d4a1182290ba2171c0ac815f0b96117c13e852d1646067470345d185ae115c389875326b609a417845c78b8e39da2e5cd250b8f14b422f42298a4246d407182d7037a537c8f885791d060f4c1c985c702be416c2e5421f843e08a401945cb9f52347c1ac845f04fa155c14245c78a4246d4a6f91f11d060f4c26c839320b639bc1ac845f287a155c7d445c59b6647c48da942326b60d6422f82690d7a14b46da8dab286e02e46c387351afd077607682f1294e07722dac5b512c916fe1c985b9a65614ec22f45b5873a24ca2cbc0df1be114461e1857887a71654290838f0b2a0e5c8e3915b22a6130427f85110aee140c35583d31faa05c22cac3970ad515668e386a70d9615642b1456f8a92249a2b5c93129e115a65af863316c11596a3e85b08ab3130483691c70ab21594297848b22b6175c8d444fd89fa454a2b2c4c1238e1a9c8ad84fe8ac7073c0f5456195022d4a27ec4c1238e456c27e45598982471c35386cb2616073c6ae4553a38e517c2bd452ba9fe2e6a288d2fd238d13e6320906c89ef1a3c3448b0289eb4e0421444f3a562495a1e1c10307850d26348834884ff11f413f424b81de092a278c43f29e913be04390ae89c711d487040bb8ace02ea162c2c520111386026950e8017041400544918916514a244c19928a911ee35d8c6e88df1acc23744778d4e44f2237c68918e111b62c7935288bf4bcc5c144578376528a1f9c055079a117c1f9425189060942229c67b250902260448d17083e106c20b8d1481130224229842508423462229cf8d084e344a044c0891f1d10e633c868102a510de0a4816c886b06a423344138d360ff42c082490b7d100e3c385e28803097410543ff83d214942bf43fb891e52ea1e4c25706c10f1e91f86b48787121c90140f5a68a07940f694350d8e1b3435483b5268a129c1c783472972119c02a80f5165d0eae2c091b6811302247cd43a987de0e9e1fa805508cd0e962d1875705f50e8e5d392a1151d0e265488aeb06d22eaa1bbc377194a18cc65443778c5618b46514359a70e2eba1abcca7195a18a46554355887e0fac23442858106017c832413f890a03fc0338285290a53f409f952900321aac90280b309fd0d262c486330b790cfe3249166866355d416843278c563ffc928430d8cae1872184cc950cbd01ee316807a8127024c6a38d48854b0a9410542fb86260cc2179ced706c107de0fb86d485c70c5c9b742e185c20bcc171850925b22952179c2e127960bca17cc1512036015c9d3940a85eb0c543f942f38ace2962171ca5305c314542b3851b14b2143c96c8a6285b708543e087550cea168a15ec03b0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134040954503f2097c38b82f101ba03fc19e80bf2aee0304097813d107217a404180c51baa3b3c085847f209a070c76640c581060a040fc804d04be0cf404080ff01ba0a2c0da80c51ed637a423f94f8818b020c09d828105e205bc0fc804d04be0cf404080ff01ba1c5c0eb847f018a0ac415a86ed1e95075e0da806120ae1ef426c87211172159c293413d82d23eb47658dad08fe020c82b84e51f5504be06080bf009a0a04040954503f2097c2d9833d01ba0a2c1788717025e0a1c11c84150bc609fc3c1878520de3fcc39387b90f3e04f40b48db51aea138c0da854b03ad04f62d9833d107200042f485e702161fd409e8d790382197431d880f17dd08e614381f905021c5c026825f05e20a2c04080dd2a8a16cc05f80c1025e0cf46d08da31ade08e40b4865d0bce229416c428783f20a04026825f05e2020406e95450b6602fc0608471067a020c0dd828702d20b646e8810b209a070c75f42d988e206d482b904d09ca042c6fc428788e20cf475e905709ca3e5a11cc281009a54ba0ddc5e304721dfc2cf86f120a20ac48a7412f809a04bc0b48f6f1d56364c7ae81b501061054361412f867a20e42cf812f000235ac6c684030fe904be238808304723a9c6f281b529f1030605f804d05020204aa281f90b6603fc14582f10e2e04bc0dd80c11c22352c7228e4702d220e46db85af033e390488291750bc503060268281010255140fc80bf025e06ec2d980ff0e2e20e42cf85af018239d46ab8e630473116402084150782178c3bc83e88183019c02682810102551406481f904be02fc09780c102d220e42f485af037601942e486ad01fe037406782f10e2e11fc11c8e191aa636f4041819f207239441a694cf0cea1b44293856708d61c8c9f68286847304bc23f8281009a0204aa281f9017e03040b488390b5e179c0dd806501ba0bc438b865d04722cfc20a8d4d010638546a68e4b0c6a36e211cc067009a0a040409545019207e412f88390b5e179c05f812f0376172435680ff019e1c5c1a694cf0cea11ac9f68287180214ec60840c183760194140804d010255142e481f904be1ab407f80dd01920bc438b8d551cf239c470d808308fe19740b785db04720d3406090b708ca0a1c72f8415166108e634d8e53047206dc158904a83770194140804d010255140fc80ff01ba0a2c1788717296a056c0b188390b5e179c2be81bb05ca0ba416f8dad05b236d2174c57d1c120b6470142e58afa3b2c16c8ed085bf020c032819f05be3ec47c58fad08e640e216fc57d00ca11fc16c90391f050b6632e8b3f171a105490541bb9ede3aac6c98f691eaa37ac23a80830c6904be145812f1c86058c7b1412f85020134040954500ce03240fc825f0b921ab438b81bb05624274376832b062e0e5433a82d902b6058c96e8dfd1b4e3d0c0978e9885b3353c15a8e38837702fc140804d010203fc06e82f10e2e06ec7338e6b1c2e353c73281690cba36ec8b590490ded06ee14082f10e2e52d40ad81631bfa369c7bd8ec5033e1bd205fc28b017e1b6416186ec82fb141c3688406818307e4140825f2a8a1ab417894b5069a06ec0b740bf817e138406086ed28a20f1414582e50dc6058c37c40c180ce01340fc828101025514064825f0b921ab405f909d062e19d41ca84e10b5e179c2f480ff019a0a2c178871702761a6ca6782e31f7a1bb4a2883c501820b7c16c8e8d1b023cdc7518f33033605f488240c181820cf438b86e70df205a4293856705d236547b58ead1ebe37b422c88f485d30ba417589f08df33dbc1698f4e8ddb0a0402681f928b902fe16180be8807100c38a40c59f5a3b3c6d8816922da381205fc2b1018a030405f8281009a0204aa281f904be0cf4066828b05e21c5ca6983c50dce0b94371815b02c605241c78e09072e3b447b78f4f031a32e481d46e78dce0b7c16c8ea31b023ce48b681691bb91b9e37382d31e9e3624752816922da3782373cf6f1b2a3ab40b4916d1bd91b8e14582e50dc50f16140804d010255142e481f904be1ab42d980ff019e03241458067078a0b9436e86e39c7a0b4c72446dd8a0e0a0402680812a8a07e412f80ff05e2054441c85e9080f15f43fb42e585160b9416f82d91c6e52d479843c5818a030419e84df02861c543c38407080a0efc1e2841b274e19d42278fa705be3d1a36cc6d91eca0b7c79a46d985a60b647a2427f83861394adb827e8377024434283d90bb505fe7c884591b51043e76084591af103be0468fc70cea05fa042c47500c202140dd810f033a41340778ea881db043c07690788daf0344063463b88ea0b6432e863a8a031abc28088970d061b4236acf9b0cba3d8a27bc68d09ed039607280ef1ae91b4e1ce8b1c8d870f0436146d1a192509a367c6cf09ca13747bd46cf9efa137c7c446c595be2dd41b589e48d87019423f90708d371ab418b835e8cef12fc5ac42b38d1a0aca33ac6850cd3132426380328c7b2b945cc836b13d518e6482893306d6258a22ac3d928090a1e22a82871aa211647364637836a04f21a5c75b0695127e23a865d093d18d60cf90388c6309ec8664119823249e2317c6cb0af20f0c2bb461ba4f2512c2d8461981b21122083c07f03da041a30bc4ad0cd9183e83486cc8c1b3234648460b8512476a1c3c1cf070e3572303cbb717fa0f9461045df957e) (ReplayFast.packedGroup 6 0x2ccc29d8b368107020c3e4428b802e495c14e862725da462a143c02d26ed0a062a5853f176509fe04e846684f3110c01d94a10a65092e5e492a317c508e600b866928d200ca10cc67f0cf214bc30a86c683bf005c87d41db802e3a0431786c683af0f9c59941c38c92495a04bc3a7200500fe01f82b703ea025c7fb829a8383106478f41bb8b1249920dbc581202620043e082f5099a219a0ccc5dd1c3a388a06bc27b04ea3b6a06acced19b609ac68040b583be02d40ed406d88323b0a035c6530d8d01a63678e5480cf3c4c7264017836e214443c806b00d2019c45492fb06b6114c1cd806d110e1a3428986b510021d9c00b836510da0df40bb853103ae222a00bc8a910f206dc42892fb00da221c289806900d60d6c1cd8017114622bc53892df2696226a036c06900d6114c03691aa80cf06642f880670f52216444d8879002e228c06b80d500da01ac03494390a3e22bc1dd8657110e18b41fe8f13247906660db885110620db41b388a910b2019ea2087a8804b09c466a4023868648f200bc1990d660354036806900ce21e40e0889b0386216497d8851071a21b41da8023115e0e7400b8cbf1c9a38ac332841d1ca1005e0cc88790d66070c97d885110b20dac418838d10da008c457839d01aa0ed4036806b00ce009400b8f13068a33942fa841907ea3c42011c1c310b206640e0889b0d664bec428838d10da0c5406a83b5037601ac03480230d9203ac31388a1055e16241c988490532063c1a183411c4d070e0dd80d500d601a41b0835b063e0ee40e186c683af14ec43f41c380d601a40dd8361063e21b41ad80d507723e54428839b061e114c0cc81c111361a2c43c806d0c4e190445085050b12221c1fe85bb22ee1f3425f876711160df40bb8530838306ec06a806d00d601a40e0885906b64d2ca2483b90c8a17920e0c1c1033106ee0cc81bb11361ab442c81c186d617bc41841bb8376145c1ca8890837706ec443852123e106ee43c81990cf201ac034851303761aa41ad88af14e20e6c80e86270c6622841c0861e8377066435992fb10a206de1ca881f0a9221fa0ccc0d500da01ac03488a910f21ea428f888703321a7434f86a30776226c42c83fd033b3c4c72683411c5906664548fbf0f5105fe32492e682fb20fc33f9196827b09e4677412f8d9e394a087d49b0c4503761d99130818b0fe49ca40c1a9de31142a489aa817f28745364087810e36fa04cc08d254d021e6b3819f03323562042c54d0bbe2ada041c7490575019635e8f8280c3150429c8c3c800f182caa285cf000d010653f89df06da2d02004cbcd16ea142c5b2400783f20134140825f010255142d980ff01ba0a2c178871700ce02fcabb80870dba001c03280090836010403080851c8238546a6865d01063f7473040858836178c0dd906f1a9635143cf8573093d01866ab81bb1cc50106238841b067a092c26f827f080a41bc3cf80610936010408740618a0e35dc0dd920a8083127c24d8ea708b235aa004c5b3067a002470c8ebb082e09fc76640098192141c280833d01ba0104283857d0012136c23e8bcf11be105c82b8e5c80830cf42b680099ce63ebc6d784df08fe020c82b4007809a0a04040808701fe0bc40038ec3001215b47ce40098502013404080ff000e3e7c00484811f39002602682810102021c36e80ff000e39941788ec3036a1c5c6d2808300c202fc06e80c0800f0134140808103f2097c04386dd0e2e0a2cabb80bf067a03fc06e82f1000e353c6b88da91b1e367403081b50ae6523c210849f0f3e1e6c82a87bd001218da003c04d0502020404386dd051655dc05f80ff05e2001c72c842108b2385c7358041010615cc042865d033a19b446040859c863d640ad845911ea379a020c007009a0a040fc828b2a8a20e42f485e7010a06dc020865d1c8652d47a94085810e0a0402680812a8a019c06481f904be172407f82f11c2e0d440be4041800e021c02682810e2e0204abb80ff036e010472c94b51ee10106210845908d62ee2003c083010e141c026828103f2097c14580812a8a1ab403385c92aee02fc19e80dd05e2018409d80071d923aa475c84750cba108422c8041093a4304042879d03823a143788eaf01320d34a67819701de05ba003c0610106021c0268281010202fc06e81b50ae6031445c8721000e3e92062c281009a020406e80bf010e15cc0da8061010611d4060c7bd0e4222e2043c0bf0502013404080ff01ba0a2c178871701820184062812f010e05a46d38f631d8a3e8c04181b50daa11d482582b1056a1bb47a14087825e0314060804d05021c5c0fc825f0516020405f833d01fe0374178813d1ae236a46c78001036a523c32e810b0fea413438980870ea61bb415882f6827b04bc06280c1017e0a04026808103f2097c19e80dd05e2020c09e8dd31d92042c23a904d03863b1a09ec12f018a0304030804d05021c5c0fc825f05160204abb80bf067a03740da813d1bfe37d46f3847508b2010438782b1056a1bb46ef413d836a020c08586ef209a11d40bf412f818a0304140804d010207e412f833d01fe0a2c17887171ec236947cd8ec302d237ec8b682b1056a1bb47a040c585020134040954503f2097c38b82f101ba03fc19e80bf2aee0304097813d0b6603146cf8d7300020f043fa87150f0e08646d740c58502)) (q (ReplayFast.packedGroup 6 0xebc15583b30aae1f8414e8675221e0604015808b1d024c0c464418184b60c8c1ca831706c2060406d87df098e12140f686271d0615ec0ae848f08ea468432f879d12f61e44106833f0fd11f8e28385130a32076c4c3853f18611f8616383170d4a096c1ae83b3075e0aac1ca86750646063488786bf12ee13c49bd87df0116024406484b508c91f7e33a825b030211c493680328aaf0b1c18b825b27090b1e1c682c70d4a1f645e6855715d21f7c36387b50d9607ac313848f039e197c29987e9085e1f5c1ca93950f651f7e1ca87db8fb6152429d893a8fb72bdc29f89368aaf1a3c35a88070dc21b1c2ab87b481a303440f542c7871a1a943ec91310a420b1a3ecc3950ad51ef63de8b568f6f1edc928844d0f7e1d943b9850d0f7b15244aa47bb929a152459447b99286152457e47b792be15245b046778cee2d5a3dac57b045308a436547b38e922d72373c52b0dcd1eae35285de8f532af42a08aac8f432a8c2a38aac8adb0a742b647738ee62d9a3cfc6a503b51e1e49b850d12711c2e3c388c70e151e763ce89910a8e26023cec5490a962ffa3cdc79b13261514625479b8a8215244d747998ca641b23cbc62b19351e566e08d5b1ad239fa3c9cb870a822d723b6c68b0ed91e465fd898c8f0f231c4c7478595ce0da454647838982471c297915b2626140a3c0d1f31556151c550477f972215045b3474f8e9e4caa3bec0cd02ad1dee3bd89970a8e26123bdc5490a9630123bcd33326591dde49987758a922b723a5c74b15f2151449b477394822c4c0398b608ee3152c48e476f969a152c4ad47578eae3614505476d8d1a1a3c5804387870e1b2a3adc6890d8118d631a818303d51d5e2a4854112191d4e2a486388ea30da448e474f8a824bd23a5c5490f551d262a4895a8e8b2d7428c8b3a8e870da454547418a9224fa39ec38d076d1cee1d995268e731aa436447378d020bca308c29929aa49843084735a76614ba399c5dd0a5d1c163828c170a8e311a397c72f1896150c600472f8a82306a396c3cb0a011ca6118822300651c9ea4893368e47059c2bb472194421504508471f8a7e152c607471d829a1c6e0f2816c8e2b12b4252913282ab055417943ad829a0eb41ad4711a75a05c2258c95d0a8a2e220f7c4b103dd1c3e0b882f102dd12ae23584a38956128c06d470d8d520ecc365470b8a8e25fa382c5410a862ff2381d00526e108f6018801f0479082610486208e0305841b046ff829a0d6a37ed18701b5090e231824308cd1bee0f0813302d917862f085028df344cc0b94193822a064a37bc87318e91bd60f684da8de30e4c08441818d5a096c191867503011bbe2a4853b13410c8e19194248ddb17740c046e7972a470c5cd46e3829200ca33ac22d01cd176656c836b13bd145e261851685030a0433a896c880f101c2ec8bb08da31b4436ec94f0a922cca36cc42f22a51b5614c92ae8da30e5431740af815e25a2367c64b01b5076656c81d9161d081e10382ac867f1f0491242af8c92164c19f86a5055d1b26a5986c88d871efc3ea937e8bb7176c36346758a7a259a338c94f0a8a2ce2334c2fd01b51916a4a857a8c7715eca4a81ea8c6f1b340e590688c5f18bc5a04635a7f21b2a2f1c69d267e178c0f5462f95b20da453f460f88e60d82006c1eb001a1b2a242c67f0d0612122f1c0d90ca502be4ba850d12d5026607b80ae802f005c04c4501802e1402077c01701dd177e00b86748bbb005c33445db802e18ba2e4c0170da1087e00b821e85f3005c17c43c3802e0f0a07ac01701e915ce00b93408553005c154414f802e053a0dcc017037115b600b918a8a9b005c89d4517802e4e42288c01727c1060600b818080ef005c03b44e3802e446a270c01720b5137e00b946289b7005c90144bf802e4f8a24fc0172325127600b90588937005ca1a41e1802e0782240c01727ed0b8e00b82e288fb005c9e24475802e4e4a239c017274d11c600b9388878b005c9254301802e0c020f1c01703c50d4600b8fce81b7005c06d4033802e00ca172c28d0cd9068e59981a307220f1214dc531274214ca0d1cb330536068c1a882e507f2005c740934503da0794a1a860e85cb0a6c1a881a308e20b92090c641088608240904471802e0e54740840301e9116635481da880f15242a38966880b464436344038c821b1c10c90ef0cf61aa4a2791d50a61068e0d18b3287f315242a0896e8347068c17243e98b021a5c9cb43c58a92253a0d1c29b05ee068a16dc4d505b50f068a685328347068c5a043a78a822f7a1c0c54912e9068e0d18b3e86fb15045ee41a383460d961728b32836f110c19f41a396660a6c0d1850703b61a9c5e641a385362c3c1a88b3b0a92068c00b8e810d0e1a2c347868d0d8e1b2c313839b036e0ecc9c98365053a19248c589730ce225aa1b2c01712e22f4446c918a836f07ac49a8af309824f920d1c5490d6a201c37081a315b206dc59e86a524ae080c0f586270396144432f41a3802e3a0435486cb07664e4c2bd81a3053a46220d1c0171d021aa436386cb07664e4c2bd86b510021f040d183df089a219c4b88be50c9a462a0d1d0030ca610ec9bd8465034645321a8cb33069b151c59842f78d3a14940ed42eb8d020c6c174c2a7289d0b962a08b3885bf0e5c4a742d98b2650ba157cfef285d020e04192248537) (ReplayFast.packedGroup 6 0x4804312488d911a33b42128f1e911b109c2108ce6911709b46784887800a187a437cfef0b9a4662430c61f0c4202440ef413d827a218466e82731dc504f6785813d1db1212e02c83f4904b53247b44095917e22c4437884b104a025445b48578b5e2062304c27104ea1822424c84904fa215a43fc87f19da106c674487f883e109c792487990f209c413a8d0290f333bc13e8f0a90e321c4677486390c60d141a08e5290c738c478b41c18382218a40cc81907e921ce4de854918bd21c679084191e4d21b613e827b04ea3b4a432ccd919b6105466b486390c633b2062c0c52449218e673841519d1182667f8d050c1233d242cc27503830704211841d1e3907060e08f2490af3c049208f0690a333ec20a8cfc90772fa441d4849964a33aa422cc73190e155465643098c560c22421d201267d20ee5f38bf08abf15242af4493892630b2418cc5528ce3182406c3e5097640ba38fcbeb17d91746357852102a21742140c281101a20ec38f884310624d4429f89849087301c29f8978907714f42a589a913324d444d1471f8e3e25fa418cc1517664d44607480f901e152c29e8916901f245429f8a5c901b1a3405d853f0a7a25e2405c80b169214fc4a847f38e1a1aa498b86c70782122c225829b0f7300bc0c647878f0e249429d89208f0f15244c54775921614ec483477392a614fc5ac476d92ca15245b346ef8dde30ec29f898c8ea71c3414e84750e9f23ac06d474b89e211ca3a2d1e50a9a12fa2edc68b0d1a2dba0c2d153238e10fc0c2803285eb0bd42ed87b90c5f176c1ca92868bb70bd43bb874b101e0bd4359862f0bb61d3c3a9876d0a921e1c31c89350d6a060440387d10e891db617a8adc8bb718bc2ed82f50d6617d41ca87750c711d3e1ca862f8bb60bd4359935b15be4cac346850d0c5e1ad440385f50fa20e240dd85eb0f0903d691580f48bb70bd43bb8395253e1d2c17a86b30b061d3c290932b0a8e14ec2a48a8125e624cc8a9934321e24ec421783890bb6123c1ac862b25ad1d3e17a86b315be1a3441841ab835602a4254857e8e971d3c17a83950e951da611791b923591d4e34686b30d8a06043b6433f867e15042a489ac8a9f1fcc2a3854118310bd617a8b610a9e15244af4749873a4aaa2a7c395250e0bd617a86b31076203442188450e9215ac290836b0ed21d4c17a883b101a210c42287490ad614841b58769030215244b08913128e25744a782990a32153a3a4c84305ea1d24417856a8ed3220c4f185db03021dcc3b487e4908b0e3441d4843872a20ea16bc54905ad20ee41d8369108324742a48a8290770bd4407874e90634caca62862e905f14849a1474f8d661d3a3c8c5210f21207e29085da8e931d24402c3950ef11d263a48805101e0bd240ec36b13c1203e0f48dce8f070e343c141d787c6075a406c03705e9202e2a5853d12ad0c06180866c900b20144bb47e18fc22d142a18b5a900b0e543fdd3290fc315042a38b4a8f57162c3d547b7a3aa1b32057c6b3130e144c057479183d246723b8c54714bd1d0e4c3898f07fa25a2347ca310a8228ca17ac6b3101a0dac17a87fb0c710bd6347880d05ea1e441c68bcd03021ad440383930fa21ef440585490e86253a3a4c3690ee22a023a1c9610376257217ac2f50bea20341b587fc869b17d49ad42f585ea2d74406874885eb1d0c406868f069a0bd42c1836b0d1e2d5c5b189e303022d7c31481a516650d363a1880d0d1e0d3417ac7b70b060bd43de434d8d1e1edc407874307260d323dbc801179a1ad21a6c5830f821f5c2d083df071a0d343f0918329710bd634784bb05ea15243db434d8f820d344024677a5aa19da3a1c68f0d660da43a1932b298a29fa408c583205d203e2b5880d872a1e42405c7e116c6153c5af479186d21a3c359935b150a29fc289880b0e8617d435a88070fa217ac3c8480b8d665314995434d9012494c1a64805900a2d72404cb5d0a8e2d32402d24d1689200e1f593ea8ffb24143fdc54913c51fe696088d3042228ba3fac62b23ea4ad4420938b0cbd1fce5ff854318911fbe24c8a5e8fcb29045b18b5f038a2c4a03ac49900e91f86589829914811f7e0d18bca8f7749ac1c547b7872a0e344a34791950a2a340dd8a908e8b251449c81bb128115b6740856c8bb71a9c2ed43878cfa0e1a39fc4a708d518c601c8630849f114412746e78f0a2e8236cc31727e106ee34b81ba8dab3e4c7ae865d1f3106061c98180870f1a0c1c38530830317ac0c04557a16e50ea0c0c5ef03022d8c2a4839512c112165c682c78a822d8a0c0c181090a0b1a27bc15b05251216356825b05df0c5c1ae836103a2031a163c1810d661b4416382ee867f31242a2899085df0e342428269179a0bbc19f84f70aae2d841f283950f6d12161c686d51736121457746d58a26146461b42c78d661b440c08269071a1b5436c82c705de0cfe1ca87b885df468c40087d70d124ad431591f50a5628ec9bf82ef1f960a6439f42c7a34620042ab833f16c214ec5bf8395238e05dc16346d9871a2e6c5b384850db22c3236ac38d0a322d9c5b086890c561d145898a41275e1b5236ccad7147214ec14c8b090db24af22abd1a30ffe3f0434486e6890b1a3c35a8801067e2ea2163c76720220b1c3dd833f8ece1f049298772858f1d2459341818d4a0b1c18b825b06ba))) (q (q (ReplayFast.packedGroup 6 0x1bba1f9cf711a0e107c7ba43f18ca203b41f288dd1f150a5e3ec85790fb2149404e421b8fb2027410d8259867619f47df421b8fb20274004838d07260e54490851f0ee60edc45d821b0412213c243859b0619086e1db851f0ee622ec0028483040e19e47df42078c3e081c7e684b3020a0a4a103c61f1f9a241414940058c2a001204ec0090fb20e341db8393072a027412c82f507e619441ab922d0bf6086c19d86830cfa0c6c18e82071e7e0a5c36f804f052211f42408d7b07d614bc40742978ca20d5c21f8924843719441ab8eeb07260e541c6832b04d20164490821a843b05949aa854c843719442fd859f06ae344401c843f07e23f6c7bf841f10e63e2c2ba8eb70c621b9439582ab0436087414b8f3e87e316ec1e5840d11360fc221fd1c126aa16ea12cc393071a09642c6843f06760c6c47e443f84b2163400487d907260e3421f91990e120c34475830b1f9a121c2488292887f016412c80090fb20e4c1c683cd07e2116c21f849182ca153221fc58d087e001430f820105263f842bd40058922001221fc58d1151096600485fa832723b4425409d80120e341db8395013a0bd43288357245a3ddc2fd85b10d02163c19d81931efe50a42e541938832105c68881691f15027600488ef0bf500262f886d100120bd42f8839504b208bc1168517013a10fc1fa409d872a0e4c2f8800904b2145c116803504b21f642f8838d00120bd491683b709f643f412c838d07261f642f8800907e60e541178553076e0bd491684fb06660ce432a809d09e211c40c984748cab1aac4d288d68aa70bd42af44fb91ce4c4c9f9846a87e70bd4069865484b31f642f8838d00120bd491683b7072a17ac12c83f3124e0fbc1ca884b087f13c42af43f387de4d541e683f310960fd419d801b009e1a0c33e857b28be10fc7f788c70a62211442c87f129da14d221fc5210aa613ea12cc5f100120bd41ca8259087e249e19d8683124b14bc2af443f84b2002417a85f107260e5421f8137002211a42e5443f88c6172a12cc5f100120bd41c983950122096436f89250676249c24180ff096601f421f847c924f0bd423585ca924b09643ec892182ca05a42bc454d82d215fa12cc0910fb217c41c6800905ea48b41db839504b20cec18e854d29ca017423e8517087f10fc2af454d912e3fec2a98fee84b302442f8838d00120bd41c98395066a04c409b854d0a2e157c278803304b21c6e155820a8a2f0bd42e54193828e1c6a004c38d0be217ac0048333044244741168517072624841ca8339013a248422182d681db109420b8d08813b1b443b98fef076e0fbc4739495090612cc85880ff02da456c0ab9493005e52b2004c38d0fb2164c88e839300120cec341867d0636043c4028319087a110c03e809d1fa615ec0f281ed01b500262f5838d0fb217c43688593223a159c1db8393072a1dcc40288a5109604c409b803304b2241414986df02b605940b4924708d6064c23a80ed01560022491c3e307ca2d12490c59323f6188a48bc39507b522e61fa86791149189692386be8813230c20485990c49027621e805d013a22e406d4915a61211a2485c2f507b52416554830b020a11aa45dc8970822103c06780311175240e98889031ee6106c7b84903882e10847bc48ff82ae05b247ec5eb115123e61ca89768813470446183d708120c3247bc0cf110e0c2c100829290ef384c1a28e9e909f23ac45d46558caa213a29acc890a76319a263c187098e111c29a44c38986248a427c08f076e23ec427887711fe23f49168fc28b773dfc7c3841d1a21168e2c085bb2396168a450c8a1178d237646e8c5725a122864508a5291eb51ac95548ef845e0b72476c599114b048c45248eb819e195a474c5992799239e147889691cb307c38289890a9d237e46f8b7691c70a3c04448df95be0e7458a48dd98ca4aec63048d1888e0f72463cd0f1efa10747c240ed9d2a3acc7298f5510c603b2418c8c711a231423eac7730faa152441892250f7e3f04a794831937e26eca3389b48fab20c491287bf0faa1f92418c83118b91dce02f854911a5157e2af8c410a7e265216bc2d70ee5235e29084fc91ab48b428c88d3a75e2d9a15bc6510e3e28f47758f3f056e366a468c3e107ca308a463c3e307ca300a24bcfb5092d231616e8481021d22c606688ba86330c6423e81231161230e89c91c104112306066830a917f343420c8f7a917b03341538c4f0c3e099c8ab829291770c2ca7048b981b20a9c185861f0526173c32b48b78c3e3f341494625854e1892459c6a7225922c634088a508f922be2788e81006522a61538886914b110431147978c521e5a451c0c11f960cfa450caf10fbe2f149188b20911b0f8c1f28a5a90930f8c1f28bf8904b48a40ef47f1936214fc63e46098c122122137c26f04e22232137c26f0fe210942138f5a8fe334042108cfa84df209468140e584de1fc201fccc91a1a348465a8cf719ba3344072819b007d206602d8818912f228444b841908463de2450cf731a0e10747b845178b26313428b8032913b108c20e8f58813f027c25a449797de2eec24b8bde9137033c2df426f810e09bc3ca48979a12105468548938b9e0a4a312cfef0c4921664de853f190920ee0e0827110b233f49f3841519f51c7e41d871e912333a420b8ce6911f0b7424087088c4b) (ReplayFast.packedGroup 6 0x218430f86790645140e0e6838d04420a9a0efc6670c3d073606f91a1062e0e541c682e9018e19d40988445039a13ec0ef84f7114a095c1058503094e1afa281c50325c60fd423145038cda2aa410d846a89f700ac1fa942c89ef077c452803289e719d418b91a7017a1b5c12b81df0b910736174838d018e037c18b91a1072a19d4098844509ee00c42cd84f3039a46ba27bc38d018e037c8d083950cea04c415388610cca13ce4bb84478e4615ea222c43103be10fc33d852f088e1114019825709a20d6c0ad814d0ae60a4a268d2f90a610aa6019844705510ba606380df0d52115a0edd1a10d52357c320838d062e19d4098886105b23f34a4d8031270a100c26540df81be031c00284f905e9037e06f80c705ea0e340d5c0050442060622b867905d1037e063800505ea1904359838d072a076c06f801d00620c6c2cd833b0c3a100c0c0821b0d7e06ac39f418188921b3406c906881bf0e541c680051abe19040c0833b026e04c40ef80de83b70e3432081db003a00b418d886106763f340b38169052619ac2bd852683b70e343208181067604dc09882a710c1060634082e8818f076c8d8818104b61ab418b835d125a07449c284d1062e031c1ae44d18b26096c356864925ce451c279449da8ce51b4786449189e2167492a444191820aac1dc800f0415108e18b813108460cea21fc5df04ae4efa211c1490646001c0b843f189ee0d8216cc1df006626949e642d38d6a3f2c40087c1239e31fc29d8c54830b43c40c242b78b0216f215ad2e5277624b2156c59329d1081e1038294852f1f945b042958e1a45248c083c084f3088433a82178bba465a103c6a9062e1c348a48e8104320f042ef883d0442507a0edc39505ae001417a817d0ef106861c3857903b60cec33d81a10a6107767e694d083273fbc16c417d8432465c13c85a482ef2c5c2a08b12828f38845c84123852a05dc15e409da78e185a036c8f1116a108c03640998c4e05f2023cf5109a6378a021cc0b0a8e30d2002c0050bea001404e83950726011c36f807d00fe010c03cc4a708d638cc2df4043808e0a44144828f07260e5436f838d000a02742fc87730da2196c1db826907de01e417a88311242365c7738f111ea237bc0f982d50572010c3a6873080f30fbc023828f00fa0e4c1ca8005013a17e404c838d0ee61b4405880790cca248419d868106360c7467080df8c3a00cc22382d680f30edc481816b0af5011e002809d0bf2026402386b1071a0e541c987730da20edc06f84a7024601e433693c70b7e4afc32c4079800a02742fc8099008e1ac41c683b70da20e543b980df00f2051c253812305ea0a3419d8683063a15eca2f85310abd048e1c9838d0162225c0a38123045a0ccc10d4147866a093206fc395000a17e428b8395071a0edc1c98005013a17e43b986d101320fbc02380b101da225c2ba84a50cca19ac06f8339045a05b48ad8147292614c416b4147828e3ff443040df85263eec30f86210d02166410280910676112409881370471011e1ca838d076e0e4c002809d015620bc2fc87730132148402386df07de1b44147829101be0bd43c188311b2e3b9c7a882b9123214fc53540df8162037c19d86830cfa4b8206fc52102b6140a023c6d10cb609a41f7804701da02c40ee82f5252e20c4018802b1b2e341c15685730b2e037c79d8f510dd60b4c15a906a813b02742fc8004813b0e54485838d072a0e4c002809d0bea1dcc36888f9076e17bc0588123044208b4199821b285a239c0088469088200cc14780ed0a4e052c26293c9093a0492091c33b0d0619f4340831b063a2294670810f006610f403e88bd0ae6538204ec0050bea0e54485838d013a0e4c1ca86df026e0cd447c821b0c49027600285f501320e341ca8393000a0ce43b9813702620cd447c83b70da2242c058821b01da50b404e852681634704461803111d102760ef93c1112e199433588b6813317bc0024079894e52e48e08896808f026494080b10cda225c00f91388013085c3724005871a0edc3ec8009013a076400282970bee147c02380790a4a1ae433e833b045a0a3c0b8817507ea0724a55407987260e541c6833900b214941f7884b0356048c15b40478bee0e4c1c681930a4a1ae433e833b045a086a002c38d013a076400487d9076e0e4c14b85f7000a0ce411085250d7219e4454865127f61c7c4508f771be6134c7c54005813a0e4c14b86b3071a076400487d90ace0edc1ca8269000a194438f8eeb1eee011c2928f8b147a01e468886df0522366c15c8f5680f301e437487b109a21472002c393052e0e3400487d9072a0fc435c867d067600140b28578800b1ae433c88a911ee0c34002861f040e3f342bf84099fc20a4a1f8c7d90a4a0a5e368809d80120e341c98395013a0834117822d07e20a5c1f783f509e21f543774297871a0e54004809d045e1f642fd851f0ee60edc14b828f01da0fce0ee841087e30274199822d045e0884004838d076e0e4c1ca840904361dcc14b828f01db0fcc07688be852f0274004822f0fb2096629285fa8437443c45c83ee813b1f6404e8259013a086c2fb839507de212c27882d6832717dc1c9838d03260fba10dc7d9013a09643ec8921071a0e541c98009013a17dc3ec851f0ee6086c1db88bb29620a5c2ba81a10d7219ec29883f307e2)) (q (ReplayFast.packedGroup 6 0x167427d85de80f3007c8d0822d0442081c2fa86a9062e0c0c0c080790a4e443c0d1815311c6004498181ab934a11a203cc1d10605007e26f8303040e129c2fa801f070e15ec223833b03da08b41b18078803f129c22384a7035606b4a5c873f043a007c495857a843b113c9a286470c6d06b62fa84a7043a0f340d68466843b0fd41d4822d089e2bd419d42078726081a01ac5c9006613dc99083d10069081e10e8675040e13ca18dc10f0b6108762fd8303012a08bc10e84f307b60686098813703423a040b3849f0af616c422d852f07824614299421d860608bc8d687690d0619f4340831b063a0fac1f688c5043913ce04a855e89bf02541ed44c588ae0aaa25cca690a7629aa181c395060512461fe85a288ef2eec2a5897486070c0c002846f288225da237c0950b95092e418824a88db4eac32283b88883095c454443f8cf619e42d8852f18721202211c4df00650c0e181897687af0e4c19d867d0636099c174830b05250c0e04a94390b9506ae1c982eb03560cea174c0cd03d508a6114863a800335846e28000843b00cc86d86c883ff4c342bd41cd803e007432682a70892188a0dccf150321049e3db8530818f0a9c1da80310c3102561c98094815f00cc0dc811309fd025605785eb015e08bc063831723420e341ca81cd012a07fc09385b1285a19fc33c858f00a213441af811301ce127a093c1ff015e08bc04a81cd018e0c5c1ca838d234204c410e85f507d6016416b81270cfe50ac24f421d8262131405e412780b21acc16b81270fee087433d8e81087d049e09383df05ae11bc02c86b510021e8c2b5821d097219ec26b8883087d087602c942b0a5e00cc10e825708820a4a0ffc0af045e025406391a103fe16c4952942d0b1e19d4098803280a34c0c02880110152118c06792ee83ff02bc2fa80af045e031c8d081cd012a0e3418b813107d601641ca81ff0b521aa43428295099507fe11791a1026202f412b81ff0f3102560e680af018e08bc18b8395071a468417483030bea16c4952867f0cf2163c33a813100660bbc23681ff01921b5ca15828909660d7c04a815d01110c0e057822f018e468418b8395026201648a08c390cf61204297880a85d30734057822f018e46841c686a905d217d42d886c9076621d42b286750262232424f42e9818e1aa4057822f23420c5c2ab41cd815e08bc06391a1062e0e541c694eb11de16342fa8059039a0fac160867b0d5204c427b825705d2056c0b4835b07721344a6f86be85d3095c47b82930cae0c2c7f08105107e15ec35f42c180b21a149d684f704ae4e141f8820b09960c2c1608105201d073611791a111de01641c681311872037a063c395018d04966da8d93196a36b46d395171afd031e17a80c7000a05f416b40c7871a031a087d0b71985031e05782f50b1a08bc4778005072a031c353810f00b21634a758c39200206e4462410f8d4e0cec3418559021e22cc8fc40c7815e08bc17a88ef18724004063833b00b2037e153888e818f0bd4057822f11de30e413390010bea1634341867d118a016402788b10526055c7f0816c815f031c2f7838d015d02ee00c84fa815f073409280df017a095c05780bb234204c41eb40af81be0c5c09280af039a02f412b84910cea1abc063847701ba2b4c88784fb0946118a0e6c0c7015e037c35981cd0a0e1fdc8ce81e903da19d4054807885a71c3424d41cd818e02bc09280df072a19d40e681d1050303dc03c809d8606027207bc0a901ee02720e8d22b094e1aa4386913d0e9d073606f83950cea02bc0928317018e073423786b51146200419f86bf018208343eb8583234204c4457825705de19ec33c852f0c26082a0e6c6b30a4e19d41ca83170d52108c0e688010f82209c19f86bf01824894278913d041a00cc8d0825707e20d841ae81d10ae5073635a90130d1a31b42a08c32815f037c14080ae817708848d380bd02a2001c9d5816d0e060f5a057c395017604940e6822d0442037c0638283051a0a3c19c8977015e0b4c2178091257e0ba4283817502e207b487242d3a3220c5c1ae86d70e6502ee06f80bb05030c5c0e68283270902ee1ca81a301be1aa435980bb0fc61fda05dc0df024a07343f9820d12ee0a04346868b017614ec619428185a61bba0e6c1cd01be468409282810d5e1c0c17784c584ae0f5e35783170cea469c0a886d70b9206e401983d70a090a0609281cd072a25dc26280af85022efc20385190a7e02ba140c46f0f3a0a042e186b4898b0e5426284070a32144c4c3854b17e9131606380df0cea073418b8395024a0ba4217852f0cf619fc413843e85d31e7438589290ef5073606f8395018e073423b897703df14849db41cd818e037c18b91a1072a1acc354815303460fbc0e6836107e205740ad866b01110736354815303460fbc14481cd0d524c3422341cd8a4e022433281ef19020d4c0b94125824a0ba406f81cd018e0e34116822105060ce4262400f8dae003a262c4fb09ee052419193dd06b619e446781cf23a60fde271861e824b037c17483f7062e469c0a884f302621314092838d25f1137e2ee88d087ef0ba406f8395039a08b411080c7071a140c28e83f701620a3c31386650d66101c04485070a4e1dec80e839b0af605841ad43f7a1d20fdc26f88e88a3b0a0c0e6450381be073411682830a06) (q (ReplayFast.packedGroup 6 0x54c3bc8221888620fc18688eb090e16fa10ec00f0ff5073617a800f0ef205f40a9c6b30b71037e16e858d187240040a981cd01bd07763598b0b100e1b843c2838915020d643169237080d03be46a81d8801f0e54359802903ba0c5c00786ad0b1646840738131071a16c48f190b7041606b407784810dae469c299831a84170974496941d2765003e359802903ba003c2d891a10262039c10586b3000a180c2b584a7088d082e0ee83170aae10fc4054205a7fa19b2007c5910b1e00148d081ad040a003a0ffc6651fa646620eec6b30301068615385b48303001431c8549021d054e1539450821f278c1b58adc812b27242a089c480ef02544f94029872a0e340149259000a004c03b86d9062e0544354820a80ef00a492c83930302004c354800503421fb4191807700260c5c3548237044e07f40488153078101de03b8013062e068411382370d5200143f6832303ba1b1c9bc8527021e0ce410e86df03fd08760ba836303ff11a4405407780260c5c01481a10d52054c0ff807708b2009c884421ba68a0a6a0ffc013000a00a40d087ed03fd081e34683c683ff1aa418b870103fd06862b580132342001410d8261040e06849fa421b80260c5c8d086a906c205740ac857880530344009831700a200a405e81510436478c26086be843741b429085e080530014302801300a2086c0148079062e478c0a7922912ed00a6014801300a2173c8a44029843601440098317000a08740148019004e478c41c421d800a18140288013062e1aa41ae83230436054c1a8914725d6193c35f86f50af611d4405421b80260c5c02880e7234204c41c980d10d52162c18d85b10386450403c82ab245210043d5420b85e600a4260881f0d7d081e354800504c20a1c80b4205840a09820fec49f0bbd043e2d6810e83bb53ac16c41db800a07f2013c0270056132a0e8d4eb02f106e64348ce904d633f2009c38d0025025604a8baa835b04c409b803283271b0c91241798c9a036a063c5430a82296a009c395002502561768a4e803f1924a4494d28027025400f80130abd0256002801f0026025200fc393003d02560d5836b0fb5007e04a9259003e031c485401f800a0254352819302f23a043da801f040607ac0e785310a66116c302867f029e16c20bcc6a503260aac17a8307037227cc5d58a4f05da258c58f8ba702f22e0a0c9c6a50b2619240ee860510de17920bcc29902f23a32063c0950c921a9406380d1800a1812063c193233102561c98095070e154c04a80c7000a0bac2fe40c7812a031c19986810cfa16c41f683eb01a211f2063c095070e202a04ac56b03020254063833903420b5a063c5170b1a014420181ad289e031c87741ab8eea14fc2a48a08812b060419d81ab00a2025448541ab83020cec02881ab094e07420d5c00510163a040a784030a6214bc8eb81ab005e517c0c6816d019a3f8a0e8c57b06c616bc23541ad8c82449c30e8679098906ae965844a83030014300412788864922075c12728a10256113818080a3180c002c38d0009004e89891c7039e0ed2002c0130be20e5404a83db00260014356825b00a20e5417780799d0245243a986490fe5014604a83950abd00161ca8051002600141c980950d4a157c3cf83870f6a3a0436384f10016080c0f581cf0a621324238833b02d2224a028c39508dd007e14e86a50536158c1014013871a0e5403c81ad03a2004c0758131003e1a8c33a8393062e0aac2fc85f70606014400f86a305dd03ae00981d1003e06b43518317072617dc18191a1045a0a0c1ae93d1221e076c05481aa8027074403c801f035a0e4c3518317055617e42fb83031fd2004c33a813102ba0d84028c257050648a402884f10065004e00f86a30bf20c5c1c985f7060646841169229221e004c07541d1803e51040d6c079003e00142fc85e280f307440d6830300f20e4c476801f0d4617e40ed86750262209422082ee83b7007c35185f90606468491480ea83a301e4a20801e835b0c0c03c839311da007c35183170bee3fa433a821b285a03ac8d0813102ba0f2427b40eb85060c8c23840cba7ce227442840798726007c00285f9060650e49148079066a0ccc18c807d07ad01e6002801f28721a742fc85f7060601e411680ca80f3086c17480a928dd007e1c6801e806b1304985401f872a03ac01a8079003e02540d683db07260c0c09b8280835b17d403c40eb806a0c0c03c801f000a0e4c04a91a10bea08b414083da806b00d419c803500f2007c0028317012a04c409b84450abd037663b8bf280f3037419c85fb003e001406e809500f20e4c18b830309e613c4098813701d600cc416854911b503ae12b85910e35037600f8005234208bc2fd40798bf6007c01a8303000a0c5c1c98095045e23bc2c694eb07d60b0433d91970abd00d600f800507260c0c8d0822109e6110c9e6867f285609e200fc393006a007c18b86a90606081c03c84f1227a0ce406e8131026e054c27d85730066095c1f84079840e007c01a830300f20aac06e8131026e0ce407541538d521cea075c6a9062e13ec028d10f00a200cc009c9a50026090a028c03104ae014410540dd8bea081a03cc6a901d60ecc0d681da806b007c18b86a90606081c8d085f5044208b40a9807901ba06b438184fb006906b63208d5f09460b920a9c12109e2) (ReplayFast.packedGroup 6 0x189c9a6875b16b20e6c2218734856b101c2d342b388860e449e683210569081e07a809d040e0aca192c3ab15050ace5e685db0d6a20043e0832908821f0415783e50f5a5002157cb5f26ea2902103c5ef04b60abc2b58bcd273a1ffc7e0809d0d5a0c941e88677079e2bec159820716ae14ec5b442b396b6291459c821528e9081e847855107364e3410342af813a2f342cf81a325220abc159844596ae15045b542b38d1a500422283e515062d6c5b082150565111635a88010f8211343d68a8e864b2f349ce88010f820f3c2228fcb0b4e0f7c192844796c215045c54445a8020854220ca890a822a0a203c4070b410c961569003248e0c9404f431f8b3e1fe2145c14d224903d64028779281a02743f08bcd01ea0c7c220820d0b4e1f143e088070fd24e7435a85ef05161bda18fc0f5179a176c35a88010f821e8c18f88670b421e84203c673080d11069dc940d0fc21ab4220870d0bde0a742b686c701b604141798892888303d45e6940d013a1f849ce8801100e1f043d186e10b4e49442d08673080e2a3c12d86ad07220ab42f786270c9611b41ad814d01b601fc14982e70cc22a42203c215065e135c52043ad8d6600a41e7435f8d5a11cc1ae835f04ba1b8a1a6c24527190cc638b911101fe11aa116c22d02e10bf6167846a820f1c3423a40a18952028417e8106863f473c5a7854716bd027601b8393075a027435993d70d1a4d64198831f282653141d1834d0803151c11443ad87260eb21e7c68926450eb604e821c8663167c359809d0c010c7e04e86b305ff167c302424387364eca0ebd3bd125905063578521028102761cb809c81eb248c0eb8b30814b1c542bf409d8b3e0274356825b0ad61de405d80f505ae0bfc2cf80bb014a11d40678331063e10ec121433187724ecc20042ff875a05341ad845309a20b5a07ac25b07660a74052c47501b619a40508106813b0014359859f0bf61de405d80f50ad60ebc10f828304ae101c2cf86b3075e0bfc04e843f066202e405294b907ea0f3c200c40105ad087e25382ff080e10fc1c783b906b6052410f829302c6057c8ce443f81b2196210fc21f059e383c233440784d64d1207ac6a908ae03d42b543b387661bfa059c3b901651006a15943301b50786046802b01a60784a1643f1898e23b20f0c1e107e90f5e5ac853916b50f46806891f15550f269d28238841310f41048325887a121c23141d5888620fc0c086cf0619060622181830a65004e3598181037e00a419281d506d20bd40be92f30a7e004a0eac6b3030206fc014832505ea05f40ea41bf8d6606fc00283588303060416b41d583aa4bca0d5c78706da06aa0c0c18107920e3498f43c9800a1acc99582f503020c948d9831d071e14348d188010a921d441e48a36879b09c478641818d66060417a86bb064a1acc99591b3063a14343b983c687931f042a4891b05b61eb21e3c09920390ebe2539304869b129c31f92b9189d025e2218096864b0d3419280050753207456d434d8d660c94002854b0c710c96540854b25650a9619282a4866b095c9c241798e1a1aa40bc86c686532cf453f93751479004e48e801312c90c76542836915bd0c6e2c087c30f9e4ba48e7431987c62f0a181c5812559069631681a485e703fc25940df8b3e037a152c59b05490bbe00286d885d70014a0442e9a87200a216cc08d0df90a8600c86fa83b7076c86f42399d0208e2114d31d16a5069634681a482a71ee498c40eb8c5a48da06fc3e707c61f7a00fc01f001e17aca06401f81d6037c00f8bcd04524d82075c779072e1f8407580df05ba1de400f822905de037c16e933b0bb61ad440387d110021f5c17585db05b20a8206fc779072e037c3bc801f01d61f841748bcd03d2054a174c2e905df07a416042e9872207a40a985db03d2054c35a88070dc21f4440087d7282a123c17482eb8a8e0a5a174c2a116aa4d2432f862b18490b96240873282a730e42908151290205bc027943b00561cb2075c0eb0ef1037e3f08779267653ac00f86b3200230e4079860302a61aa438680df0d8e4c543268179282a08e403f81050df6175c14941538d661de4079933b0b1a054a0f0c01903c250c216ccb51162228fc0e28b4e85570aac36342c1a2920aae8ae857a854330246178c2b17724d44613428793da0db4546428190aa0db441a4279875e1ce2117d3a9152108a60bf85b0843b1acca03421782a214840b841dd86da28ba0ecd3590a1a4f5a0dcc869037233620e6c67f0e6d05fe0a885211fd5007e00f8397043a007c317822f003e003ca7582dd263e07a461c9001072205fc06f857b0472118402c804f283505fe16e83910b1a17ac0a9cc39115103ae35980f280e3110c038830d01b20f0200fc2f50b1a007c0e6823529d6003c0a9803b0542085a00fc1cd006e2f3400f403591be07641fe94b6803f1acc007935b001e007c2fa85eb03b9007e0e6838f04f20bd416e858d001e30e48008329006a03ac43785eb003e05fa075c2f50b1a0b740e694eb0d6603aca288709289e19348de860305a20bf4334897703ca4742075c00f0d660d3417a82dd187209e44bb82290cf614bc1de80ea84f3003c0a941cd801e1acc0e685eb26b509ae0f281ed09c507360e6822f8bea003c98f417582ea05c40e48156845b3c6407d816e839b0bd42c6800f039a))))) (q (q (q (ReplayFast.packedGroup 6 0x2740249441002a2d942a4839112c501b614a855e80c30e5c2e54015813a012400a806d0092510404e80438a9211e200ac0492882001404e859f002a068c0308043155e15242a3892f01762a92021c049103e027403683e5288202742a4854701be1eb43e48759163e08542a3854928820c4c17d84cf014e010c05d899c81bf510448c8a610177041ca0a40a78e1a510410a83e9136e30a423a941480eb12ec1f4406da8822d92030c049002a510404e8b65013a151ca20875316a500560249441000a0274549809d009251042cf8269067a01845b280150ba2510460982b50abd00565d78b1f08f62d045ba84bb06260f94285902f0b0a161c2c0801514e5018604e8049288205045ba809d009251045b28269067a2ebc58f806107020c4c34984bb07ca142c81785490b0a161c00a891880c30274024944116820c4c04e8049288212ec5d7869304d2167c19e83e50a16204481785470a7616142c38015148629d453083f1012e08749f28474802b12ec3d687bf0f8e1d943d28e4f09ae04b40948373114e0052024c0490bf201fa024c06d244203ac03083df0092167c03a80bb01be0f940d1854117b22f842c0862d0a760fe45e980a7133e20dc923842f091e4b5c5ed40df96b60f7c2cf80df032a2ef43ef86710aa20fec41b419581be15140ca8397130d065602e8397071e0cfc35f8443200642e41e040bb817601d603080eb00da065435180050b3e01d41f281a30a822f645e78a9b14ae2f8425d8697042a1274187907a80eb012403080eb16b606541ef8b5f16ae15ac1578b3300ba2d841c8809e80bb017403a409fa48e082404f9002832b2d8c1f2837c828b0e5c4db40eb8be201b6030809d16ca0f941d3406180fe488403f80610be201b4002854101be16042a48397071e15bc4a4899b062612ec34b902e81bf0e5c258406da44200142a0806d0f7e2e242c0856b15122dac1c884bb0d2e031e36d8b1680f715045c4406d90ce169c3d4821514dd018603f8049018e01b405d8b5b00da167c2a280611fd2068c283852309320e5c258874309ea219a030c0370b3e01843ef8bbd17864d9c83e886680c3126406f807b064e30cc0308c550d26154404c84b681bf126462d8c3710ce143c9c08fb281770e5c3cd406d800a2d8c5ad922100da2a645568aa7152e219c1fe849909e901b62cf806d0f8e1e3c05d8fe90346141c24c8b5f1f662d5a05dcb330efe02ec5af406d90ce01b2063c5f100ff02749ef405da6ca06ea024c049072e25da024c09d0092167c02e807e816f12642a894ba80ff167c80585fa80bb12bc1f781450be2092c3fb82b31f25012604e80490352167c02e81a304b6149c42182890506248c2cf81a3095e0fbc002807f0f020854063877114c9017604e81a904b60914002805d053e0c645da888d07ca0f8c60280b7153d01fe7768eef083a219202ecbb500ba03aa036c7ad14cd017660f872f0f021c14316807b042a1604a3b87ee809302740d480490b3e0fbc29385f1108601b402e897680db0ecc354807d00fe058c229914b06c211cc06d8ab107b9017629385f11086167c0d1805d1246167c0d183ef095e149c421820d0722169c3df8765041a070400286a90b3e0274134833d17ee1e0438285290b0201b438081610d06076c1508ab10a5d01b6036837302ee1d7c3ae8313074a1c64820848921aa0dfa02ec4af0b3e068c1f781c10d76001414982e71fc201b402e829f0632037c44683e510922a7c5fa8499042a0ff477a405d8b3e068c1f780050e5e1e0438288670f821fa433186610ae212542db8a5f042a3bb2024c977013a017403e8169009205ac0b181950353148c60e419586b60e6c0d781cf2296114c29386b70be224f41918361032a0c842978239085e239202ec09d00ba0a4c1068c1d0a4617c418580eb8b4e1f043f487bf0f962ed460f872f0e0a0c0c0758b4680bb230414682f30a4e1adc2f8805d224a4eca02ecbf711820e4429883b906b60d740ae8321054e017423981a90617248c5da41a9861623ac2e3852f085e307c39791bf0a9d01762cf83ef0352017218cc59f0c0e0f9c18c42f3a76a4da41dc42db82ca0bcc2bf42c5893251e2159c4971926124c5f740dd81ba329a10ec6831f92507484841d984ae4ecca0e84528177126403d409d813a220c2cf80bb0a8e21f2055c8950a82220a04ec09d0d66076401491a7071a0ee405587d903b3076410e809d0ba24d6429d89e6843b076410e41dd83ba27020ecc09d03b20acc2e882d6856715ac0ecc09d03b2167c35982b3056b05043c885fa856702740ec80f502a206160c282afa5520f5a0c2c8d9030a01f415041d9813a1f842e893b881eb0c8419a409d81ea07641d68395179a00143fe86b510021f0404e82d7055e1524489930f24710abe35a88010f82001404e859f14824a3c9c7923916be2d841ef8593248e400c15780f9240e4682157d247058a00ea103c20b0e89076610393d703b202749ac868d0d6a20043e0831f0b4e0f94a094207813a2f3410385db0d6a20043e087a306520abc1928a8c855f0abc1f282b4840f081c07a875304b602741e782db14fe2a0ca62853b0a922a3c543891d0b260aca16dc09d179a4e7440087a30f820ad41d583e505b628f21d5c3cf179a4e743ff8fc10d5a02745b38a4116ae08547e58b61055a) (ReplayFast.packedGroup 6 0x1ad43ff87a7100e1f441fe92df0c5a13ac0d785c0817300543d9407d80fa0134a208b650802013405c80bb009a5104a08807d009a510407580b901e6180c14584a1095201dc5d58a4f16ca123c29d8b8303aa198c3f4874707224e94146886b041a04b2146c3ed017e081c17241d58b160752145c04d288201f407580b916ca03cc301858b0d5a028c29d8b83100611cc25f85df04ba114c145835c8497510430142178bce054443583ed017e4e1412e85d50a0103d6a25822c81730134a20813e816b07b418281ed0b7e079433692bf09b602e41ad81610aed01f607585f5009a03ac05a80f50a4205440bf81bd050601f40d9c1e9290205bc0d982da80fb0544290861b042e01f401985010796092a141c0f50a420a0ca60948103d2186a141c07d00660fac125c28f0b6102d607585f501d617ac05a804d01d617dc12580bb16ca17dca07424b816a084698b8398816b013407585f7175617dc5d085f716ea17dc05a94108413521c20783d50a5d02d62b385f7027e07a40f0819704d20cf45a08b6506e62ebc1fe87610c5a1c9429d80b517063b2401d865083b315244b1403b8b1a110c01d91972526076415341e1a90e52c410840eb81d607820e0c1070af503aea20804c812b1634110404d812a013459c40958382013602680eb264e03ac04a8015170e17d45c640eb81d64f64104421d8b1a221a109c9eb06da2a2a075c2130bea03aa109c095058d08469cc846284130824026809519264c9c02680150bea322a107c0531255082602680950a82318c026820901e60f6a104c04d03c300545cc41a3887e02e20c2c4111f410256026809504d24c9c04a818504d24f620c2c09504d20134993804d27b502560268095030a4c9a0cad1a310021f5c3b38194830b025400a8185170e17ac92782ae830b061404a8015170e15ac15783910bd61f845c48fb90bb61ad43ff87a7100e1f4400a8b8716d62d6c1fe81bb24462e2c09d858d0076465c7e68452832b18ac3084185812a01345c7413187be3eca056d451151d025602680ad0a824d6404a40ad815a15ac0a880f5030a1f82056c7e101d602b42f5856b0a36150424c865b0bb61ad440088070fae1b8432f8627055e0e4402e829681d71504073c01516b902b69ef804d86ca00540268195009a00542a08b630be62d7202ec58d107d013609880ad24423fa402e8015170e17a442189e90cb60c1c3518a89171229145b583fd26c6083c770901b0fda3c14026927c80bb196c18380eb0bd2210c0c985410a860abc2b58b5f16ae0e4402e83fd16c250045418b4505da083c0938ee0815b02b459c81c1015b005405680e7032b2e1c2f98b8c81cf02b407585f3058d02b6098801501ce2e445c385e916b6064c5448b89280215ac157820f0d2218b49b587e90fd61d543c587cf0722493c58b8b6b05f60ff428580ad09aa09d421540e78d464adc07581310a82196c183819328021dfc54182ed041e039c29182f91dc5039e2f4819501ce2d7a098c5f701d700543c940e7893218b425b855116ad013602681630c1d032e065827704fa2192043c08704da1e5206bc0eb01ae222a03fc9b300fe2b0a05fc3eb07da11ca04ec62d193d01fe0958c528033030400ac09d003222b405f8393034601fc05f8019002a027407382ff0b3e00a41ca85cb06720e34253823d258a11ac19880530e3a0ee41af40e7803202fc1ca809d03460c5c014838d2342039c09882070dda157a0e6d3450891068e00c80150b3e1802096cb1f05762e9a063c353178102fe04e801500322d94200807f018e07a49a280be818f027400c813e80ff006403f40bf8032167c00a8604812b288c2a08a12803351042ca80188107068c5a1407b8d2218b418d87eb0cc209dc1e6407580f62d7a00cc7d9002a167c05f80830bda488400c81a3012a01d45448b8916b615aca008b6b0b024a3c1c884bb0d2e031c3df40758eae27445058a17143e0e4403a40958a822d7c5ab869703c2124200cc6a30d72141c00a8095025a2a245c48b5b0ad650043bf8b6b0b024a3c34884bb00321efa096c0150a82150c35182af28021dfc5998b4516be2d5c0ca928f07fa154424887bf0c4e15a43d3883f09da04ec0e640958eae0e4409689d11416285c50f807580ea276a041c0150b3e02540d1819301062d6ca008b8d07ca0bb490e81e18c4e4cfa041c015032615042a1859f03460abc2b59401168a2d8c1c882ed09322c4c9be808307be027c5b0419393d204b62a089e2812b0054910809513d2064c59c8b5b055e50043bf8b8d07ca151c176921d1696189c31584ef1715025604a85410a860abc2b594010efe2d8c5a28b3305da0b141c8849916c204b404f4095860e167c11d80950a821c8450a8a0726da154477241db93c60f944ef41938b3e17fa05fc0150b3e02fc2a081db0422064a0edc09504261a3a0e0c541166506be1cd834c835324542574075862601d20cac6910d2630ca0c9c215139d04b61ef937c825314c435f40eb81ae337a012c0eb10da009466940eb84ee09b413d8ce281bf23d41a440c98c52064a053c74b0bbd012621d83c08057033c21e84a10b7d00661c880c6802b006400a809d2882167c46d85490a8e20b40f088cc8033005406480d3009217e425a8091011600ac00c859f07ea11944154049802a027491d88f2802b)) (q (ReplayFast.packedGroup 6 0xdc01983170676162c342814f072a0b5a01bc03701a200ca01bc033288200541ca80c0805700cc1ca802b00660ce401980b9001e00dc09f402b806602e401b8029007601040158778808752c42089201040900ae18b833b046e0e341c985af29721cfc07b820f024e00ac47681cc808300cc01b8050807700ec01980b9062e0cec1c680050e1e456c020867b025101060198317067600143878149046e089c0fe86be8077149c01bd4410ad500ce01d8397006e01f4019803b002a510405a8049008608a403e9441006e1744020404382a214842c586ad288208d410b82250e1e3fc40574033802a01f4a208037016a01242f38032808314f404b4033806e01f4a208049014200cc03c853b012d00ce01d838f006e01f4a2080490142151c1148041002a02d42c5803b046a00cc00a807d288200dc05a80490b1600ec0508547045208d435680430a76029c04b40338b160fac05f835f097e4f4410585dd1fda020421b8032808300dc03e81ed002a510405a80490b1600ec11a808125ee010405180a10a161ab42d9806100da186ca2f817100c6010c4358033059e017416183bf06aa0f6404b8f2d0aaa0112031c58b0d5a02fc103809480c30794a2081610aea02cc8f180bf05fa21aa024c01500fa510401b80b5009214840a8817f037a186c1168060809302ec01b807d2882028402486a90e1a44f406d81ed00c5012605d807d288200dc02080a3014200ec1c7804900c74d14200404980fa510401b840100fa142c9a1807d03ca00eca208037094e0ee40f692f700c61a5c0b0942106b6487c1fb83a326a21f4c3d784e7012e0f0402481a3060102ee01b824b00f902d61098b9881474f5c5ba40a1a6b22d9204bc9e7170502561f5803302924eb4116406d82921c42031c287174100060008829082e217a030c70f0b6101761678468809b19fc2c7804c808b381c74d8d251f2e3d347978045021a09d40fb404d8d5e11cc0aa80328087164411285b0806f00ec01b80430bea0054404804d002a010c2fc8b6d0076017459d85130d1a17bc05083af1726189c16983fd1736468c40387d10b82091410f405d808617d401d8015170e15141cb895a809b010c2fa8043007617e400a839713621524628404384d200ec158804d0bd6010c2ed8bcd00c21ad440088070ffe1f5c3e886e11f820254036809700ba2dc45b786290692463403187f4812f00ec5b18549072e258204ac279072e0a5416b406d80760e5c3b6405d807601342f580430bb62f3435a88070fa2018402e8b5f167a15241cb81ae80bb017425d854901d60b7a030c03b009a08ac021801f00fa02842f5858d02f20e5c03882d6808700ec03e9441009a17ac1158061008630d42a48094808701b4a208043012e329a036d44104f20e5c03640978d2e319c1ab8651159a0374655853509761624104809722ed010ea2086bb06ee1944a208043014631642a4814481470ff405180b50b61028e23d8439014502d623d93990169010e0218bc8816b0ff4051cef915262e9c5b2832d0b1212ec8bb4097865a3be2030c07d288200ec02685eb00c205e41cb80a10b950186030858d072e01c42af4095872e267203ec5950075017659981bb16c1013605c839700770054026807d0d6600ec290815100ba084c17c817f003e085c0de86030b6203cc07a405d807601342e8807d0d66005402e809501e604b40734095905e1de202ec04d00760544290805d03661de402ec04d00761744290807d0d6600540de805d056a1bba02ec17f050500ee01d807d281a013402e84a7282a00ec02e804d094e02d49a2405d80fa00eca06807d0076013404a81e903824f5c9ac84bb045e1a3435980410a261ad440386e110021f5c3b381dd002a084c97b80eb050e14ec4f3805d074618ac9b589cd0c220e444ec40958076013404a87530495025603e803b045e4f5c34686b30082144c35a81dd002a084c97b9359035602542c580970c4e18ac41f83a2812f201c370936b0ff901768cb805d078e173c121403b807617d400a8809007601342539415017100ee04b807d0076007c1118231009a07540f480a301764e9411c85eb058102ee01d93b88147025c03e803b003e088c11881d5179a4e7440087d7277217742f581a50146151c5a78b550e4e2d42051c22304620f2201dc04d03aa02ec03e809703aa2f349ce88070fa217ac0d282110076028c547819517462b2c55a81bb1539065640387d110021f5c2ed8391032a2dcc59f93511589065653d8a8d038a28ba051c0970bd6075403e81a5179a084401d939d100e1f440518ba3175a2ddc5a181bb1751028e03e80970bd6075402681a5179a084401d939d100e1b843e885db01462dcc59f8b9f26a22e92051c1e9032a4b7c3168c0d0736198424793a50afa0b9c051880300661ca412b9306832b29245ce819507222c6a108c53b170a2e0496a8b7d16d203ac59b41d58ef2025c03e85eb0422069404acbcd273a201c3e8854905ae02544b0894f035f25743de81bb12bd06965b18b6716be2ccc5ab81a50ce603aa04bc015172e02e4404804d03d201f40e08096825b14ec5bd4097802a2db45ae84bb16762e6c29d80eb17261ab412d839116f62db43468b3b0a261ad440386e1148e025c5458b19032a2e5204bc2ad11da189c32f848f012e2dea075c68d0a26) (ReplayFast.packedGroup 6 0x4664336812d21de022c0ff844927da16c4161901b0666018c342408b8b1a04843219451233204b487785e70bea487c2f980b1082253ac9f4812f0b5e07ec16190a108461774045853103ce1ac2097c58d27d225f2096cd1d025904a6135866c82430484094801d071a0e4c0d04129871a199ca2881290b1a47f4096d1bb0b6104a63339198816302c4090c5f301df17d404640b18242001429080b121fa0bc42bf40b189f200141c685e7024208cc2c694eb05c602c41db85af0a4203bc01b80ed13bd03be27c85f3000a0e3409082330b1a53ac17185e70fda02c42d78227034214841db887901de03b405d8b40824314842c685b1071a0e542bb866503fe4fa427e4111974228641fe89fe818f031c2fa80c7071a17cc04640c7824204a42218431057a044431080c70312138c251827e825304a4096846708c601546e183f521ce00c4172412d894e01d2090c121088604a61c6834682430e1429940f78d6603d600a838880db26741fe8974807304d43fe80390012048403680f502b203da064c393060d01b60048039024203241c6806d026a074c43c805f025233bc13d8ed9059605cc6bf915b03363a2a094c26d068209d45678cdd23fa33dc1bc8cc922b605ca090c0390012056c07bc863072a1dda07acea104ea3342064cf1704ea343204fc0c9145100e603683b7071a01b49cd808d0072027c8da80810036012c426816e813f01b40e583ba807f46d40ba403980da0eec79493d2801303d480f806d007e52249ad873d071a00dc9af8395025218e407b8d0d0012097c0168393059a426c803809f244d002601c8f3d03ea3d546218009198d03de9ad806d007e522439e838d006e03dc6218393138103de07e8dc6807f522403680f526b61cf41c680f72506097c094802d04f60e4c166909b060a4cd4803809f01fa00fa07bc06d01ea4d6c39e838d01ee4a34094827b04ee048207bc06d01ea4d6c39e838d01ee048413b901f02534d6c0368ee9025248b4007863c82530e54774801324590486036935b0e7a0e346818f55000e48b41ca800f002618f207bd48900da03d49ad873d071a09f47aa95a9245a534c17a40f59fca0992036cfe900d903ae17689cc819318b43158a26814f0cdc93c409f872a0e340c640758ad60e5403a809f01ee0cf417a844127be0d9c2fc819280eb1f642b580f5013e0e4407b833d05ea05dc2428441088e4f7c1b38299032617dc2f8879300ea0854064409f8ad6027c1ca80f708820da41b393df0bee064a04fc56b0fc203ac07a82b1055e0e4409084850ad61f8407580f505620abc1c88121072a46cc0db86bb01ee05dc03a8793062a1a642c08441042a0e941b491cf20f6133c9ef87c716b62d5c7f4878f014e141c04f8499026103ae2b58391055e03dc3f081770efe026604c80ea81ef005407b4127888620fc1868533090e10d2091c2990c560dec0c7876b0cde206c8e1410d802a4cac002810e81ef2b742a08ae281eb15ac1cb940081d71a541ce86c110261d9ca6181232021039e23c80150a924caa06ec38f002a0ed2069c5f301e50346151821c818f062c15440738d2a01ca060c0150c7902be22d83ee806702bc01940bf9e563da41398d20817b173c3f640bb802a176205cc015265500ee01d812e816b005494f40b3802a0c745ba40af884e107c7bc40a78a821f7a041cb3f014629fc041801515b20da45a0408394fe005456c831106ce277c2fb85f11676020c59e8581015e02ac3df80a710cd02ae31686951f821f2c05592aa815f18b434a87dd22f220541a092aa81570d0415b40a7899a2cca052cf0304ea33e2051c3950db9028634f85fe80e701cc1ce9094812f0e5c183409581f63c62048c015263d023600a935a8117053c288407d9a36137466040798a12051a038c01500db00a49ad40698b6e11fc9374063802a1ac2030c01505e9017600a86e680a707ec120800522c501460388220809b03341da40498b9a4802022c1cb253501065b182ed148100ee2e28068806f4f0c4fa40339a12106c6854027934a4c62010c1db13d500662438656802b006401080152442469c01486d6802b0064010801511320c5c048808d0066478c29980268057024404788470c1223ea010c03700420064910802b0282034c0f7403780320084a20802b002a22642f5803380420064a2088ad0122022c5e685db10f6222444186b5100e1e342a3887d1b8611a424783df1f66227a015c281115900860558019803200cc18b802b2706469c05e825d244206b41c6802900420cea015c0190d5e13640198317000a0cac19e802b072600dc1ca82ef05d6469c05e81510b2208041c6800f24aa488480b8029097202cc9ff81b12042024c0a187130ec60dc201bc317000a0cec1138237009a1722015c019006600149108600803300ac00c85e7006d008600380c6803300dc0158033072a1ab418b80210032093401d825d125a0d740ae8159014900ee019802b006e0e5400c81ad08aa52e43bc4021806e00ac01985ed00521ab418b838d03ae00540198005005600dc2f68393062e0cec08486ad071a00a41ca952f000e008402980c70d360534255876e806f00ac0198037007617a4014403b805600cc18b803723c600ec18b838d041500ee019802b0d5a00dc01d83170bd206b485b8339000a21aa01dc02b0d5a))) (q (q (ReplayFast.packedGroup 6 0x42c070819f007a1c1a019c10f06d600cc08c8b65021e0dac1ca81d881b7031c39e40a381b60d04076403381f21adc08c801504d2044433e86a1024200e409b80a30bda031c0878393071a0ce402183b7024e0994012866b006621fa093c5ed021e09a400a808102b63f5c07e8265033a066420d826d04ee3c22090c015067604843878393222204243be40a381460462090c01506761bc40ba4119821e02ec088836b15162a4c53f85ed24422a3454284130f9a1f041924111821e0dac05d81110be62a4a088c10f0be60dac0078916821f005403a8567022204640878a768233044408bc269011904461ca80150eed041e7df867d23920bc40b2833a8177041c08785410175043e1958269001a47240f4801506ce1dda083c26900a90416292807481f33efc03a40d18ca2195c0689080811f023c1e286f881ef031c04680f3a87201d2077c6b301710146005805081d303a400a80ef10b6214c1b58005106503be074801506d2216a074c0e91042152444040e991564a6403a4061816a018456040e79f4252c47d54033868200ca072c34504ce3c9a06dc8711122109420f8f1c81a726e40958c5a8117001404540c785d201d2062c0c504e209d465e40c5997609f471440c39c6a09d466240a181423efa05ec01f255502ee00a83d2816300541d440a7802a043a045c0150d8901c600a863880db00541ac406b802a4bca031c01528c1018600a9300800703e4001405b822e029a02cc015037d015600a935e809b03dc5644045802a117a015c50704dd00a602d8856804f17e4041401f8b0218b44098815102e1f043e786e110ce238420a865e802f0e74091400d93d200549ab8ae28017005c0e1806105ee00a4073801f002e080c14e8e8100160ec423a800c8017002c17b80290731007e00b829d03860a6c10186a500161fcc015400d8dea15ea005c00b002e080c14e86a51d024e942b681e307220034341853127ca18d406d834f0161003600580170d4a3a041c8856d003e009c083845d0019009e00f80170ada070c3528026803f005c3528391274a007c299400b802e002c17b85eb00e1002e00a801704061a9400585330057073c036400b802e1e7c0b3857b02d23a040e1801505ea0bdc01492570c4e1a94217802b0d06009c23a83b1008a015403880630016224c10682f5260203145d3404585ea039c1cc402b85ee00a400b81c304061a947408531039e07ac23a91950175007e00a8634802f007c00b91c8803f02f400b857b009a00ac00f94950ca6060402c401f80560ec400b857b009a100c9a2808b0306007a015c0bd002e15ec740802b1d02005c2bd881f008a01ac061867b0d5214bc29891d70bf605b487e80ff04a216c2061ce81002e15ec40f8045009a1b2c06d80ff002a0ed498d88fe80d7005c2bd804d0cf2086403540bd808a005c36691490d8e19ec29881cf20da475c297857b09c202c607f816c809b120c2438404808b005c2bd80bd090e005c2bc85250052030c05e804d002e15ec058817d02f6100ca5e91d1027249e4a4a8105003a0f041de8044818702c4026801702fa100c1c38579018619ec2ab82e90a4a046416e85fa818702c410c804d070e030c34e8684818702c41c6804d08060864a5e861b0bf502f6058821922921b1c366867b0a62475430f40b1809a005c2bd80b1268a1284035867b0a6202f436681cf0706471205ec0170af602c4250804d00b102c602680170af602f4363848701620a6a05ec57b0cf61a74297802901773fc498c40b1802e1b2c36381cf05b2194a026c04d0cf6069c298404d8d9601340e78187002a07aa026c6cb072202c400a804c816314cc36380170af6121c04582ab08864742045c4030435018e0148a92808b0b441cc4017802a018c20180170d3a4b2494d804503d6031c1c1829a802f018c00b80b1002e022c03140b1839600a420186c70cf614bc1a383b481173a0432386f4802f018c36586cd0cf6191c29881ed002d018e031808b253617ea045c0631d02022c1e182590aed022e031933f0bf5018e03185330a5e071c33d86cb00db0e0c0f5406380c61b1c366867b0a620e0c31b4063801e122c32981ed03ca074202cc17d268a194a02ac19708f101460938050803f129414d801f039e1994366401f82a64532007c01f0be6034c00785ca80930e54046402b895a126a00fc01f00c1003e9a2800f0b5e00ac1b1873e805717d400782f10bce17cc00f8049094a12b43358665002a4a3417a81e50056036a024c5f50be601c42fa85f3011a17cc02a80590bce19b400f843f071a0ee42fa800f017a0bc42d78049112e20ec00a803680b303cc05d40498186012202ac5f5001e0b24803400f8be603bc002800f002a07a40748638809f00542b0401fa9d6007c253804f0252015402785f5200d01562c682bf03bd013e9a2801f80c6007c2f98231046e023200fc12129d6007c336826b0af6007e031858d0b62015402c804f0be604842f3801f174200742fa8261011602c432184110cca514408880f300da03941c282a6822316342d881ff00c601642f985f50116006c079812d28be51c4088412d871a0232088c33b07310396072811110bd02ee2fa80bb08ed022e2f985f507260232036c90f00da06e2031d4eb00c61994135857a80c717d42f981210bce02c42c6864328a2) (ReplayFast.packedGroup 6 0xfe34e80c7017100f629d806a8067005400089e3000a02e459980330bee2d72019c00113c6001405c80330be22d7a019c03316c600f45b3800113c600145418add28e602f410a88d3071e290201ec00113c6001407980b8806700cc5b28001267900ce0778005014d00ae0748068804703a4a324011802a1b42000c269002a000400886830cfa30fa008c00104d2005412f802b072609a400a80012912008c1c6803d021e0dac00e803103f20cec0208033068648b44698a3b2442237c008809302ba056400491c900f100460158393072a00041348015240e0044067804904c900ce00081f9008200ac1c98031003a0e54011801504d21cf401e8033021e0dac01f80471af6481c00880cf04ca012403b8254809300f401992210bd20fd4041840b0195011e0158023002a0004134873d03f200fc1c9802d003a0e54a44838d048a00cc087836b149e294452689130a8a29147df95a90ba62184a6380df149501060158393072a008c00a800104d21cf401e9489021e0dac0b281690dbe056c004804101260d0c6bd803e8083293c8e4805e807f00f413480150002522479882771db900f6015803304d20322015c269002a00040158264804709a407b40018002005406d810f06d602ec5498023007a02ec019810f15220dac5498001073609a400a8a8d049200fc7f4939b152a3c6403d80df15162a3c88882dc807f043c05d8040807b02ec087836b1526041408780bb00562a34124803315220dac5498001073600547f492ff27362a54047865700f6037c0568a8a805702ec087836b00462a4a000c10f06d602ec01f8a9300022a34011c69f1f7e0212000c03d04d2011c01181650056040485180f7021e02ec01f8a9500662a44000805a808f02ec01f810f00830dac54985250109008e13480f7021e02ec01f8a9500662a441b58a93007a00040b880fb0082428c7f2802315190106087836b017600fc5498fe5007a09a404a80f7021e02ec01f8a9500662a440008a8d049201ec3168a8b05e2066416e82770ca23c3a01fc393008e00f413480490002021c0b88095071a043c4318033060e017c01f804104e20d1471f404184d20c1c7818dd91e22134c020403f800209a407b8033021e0d041a1803f05da38a2023c0490002021c0b8804704d2041a024c03d04d200cc0b28048810f09a4019803d02d60122023c10f06d609a407b803316ca00f40008015010e218c0468165012a0e341c9922d060e01dc023408d806609a40244087807a05ac1c6839301490126064802a807b0124087836b007a04fa011c2490c5a008c78d403d806609a401e80a100e9021605d8440807b012405d88410066020c000826901ee043c064802b020e00f45c68bad16c61454431852316e615446e5403d84d203dc2f48393021e00f45d18249010900f6134803301ee17a4064802b01060004087803d026e17a41348169020e020443180fd11d60e4c02f82ed010e09243168f0e810f2d7c28a8b88807b0124000826902da05bc38b81070a4612c41c6810f0d2a00cc041800101760924043839d01da21dc6ec803d1af9021e58b80b716290216000826901ee00cc087830714a20bb471483431e05012601982690092025c01540498066020c1348001021e012405d808502de14941ca8440810b04d4099816915063f5c43183ff0a2a2a22024c2690091016e124862d01860d0c78d402b8002043c0628345068600aa000c0850726000201fc6d3175900ae672827d1e050006000802b02ba00cc1348fe6800309a40158085010e00cc183808d047a000400a805b007e148c29281570106206406c90b9081620ea01fc015007d017e1708a4480b709a40158085010e00cc183808d071a057c0b190fd22a2456c36f91c900bd00ae1348033060e021c042802b011a16ac02d408d8676009433e81630d71016e00a808504d200cc1838823010e17a400085af046e0d44199805a80bf09a407b810f00be2174758895880bf00541a0879500bd016e00a82690066020c1ca84c302ae033406c81c9222202a420891c9035220ea015c033010e020c2f48085000209a4087801502b604dc0ae81350072009402d85af0b56089c051802b24be130ca584087810a043c1b58395027d02160428001027609a407b8033021e02ec00a8083022e1a8434f810b02ae2a14546838f060e28bc54880d907fa092407584111e09021613480bb011a1102000c13b04d203dc087836b0176047408980010676052c042811915262a5453d8a851f7e0e740708a88810b0214089811d00020cec08d8033017609a41c88307123a00940af86df010d021608780bb02260474000833b027609a407b8033071e044408d811d071e043c05d811300020cec0a5811f003609a407b808d151214c404280d71fae057c0b18eb126ba2a52046cfbf0119000608f811d003600b409d826900020e3c1c9823f2212046608780bb04d203dc0198111811a042e343869f15222a3454a8a7b049203b63a48315073a0d2a000c269023e04740178033021e45ec084838d0b5616bc3428001014a17a435b86a1081e028c04140a584d200cc18380f7021e0dac00a922d00ee0292000c26922f604242d78395071a03dc01990fd02be1b7c7f180cf0226046c08f811d005e00540b180831f6e000402f890281c313a4541403d836a)) (q (ReplayFast.packedGroup 6 0x17dc00740558d72003a026c00f00ea15241ff891a8043003c082800f1fca003c01991b5001e01540288fe90042005400f80591f36027c5738063009a195c7d6404d802a2b9c5cf801f0c562e7403280671e560d14274804c80cf3eec133859b110d019635e8faa80c7005497f8f83296e0d0c1a08e711e56475c2198fbb0715016690084111f5a3eac97f806480ab003c02a80511fd22e8c2fb8b9b0016007c04f8f9b27323e4c024803280ab003c0288fe9000200544e980091e560d141a08e711e523e0a028c00f2442012c00f404d8aee2e22010c00f000217cc2f6800b003e01042fc80210097022c0194021803e27b404f8f9b273200847c94041820a003a013c0270092237200cc00f0bd217cc8cc80190aed00f60028062807302840074029816a06e200dc51f001d002e910800e800f1a443498b6e800b01d400d800f002a002c28f80c70a4a3efc34f838d000e0edc00285af07e6008e01180291a1201a47bd4029816202cc68640239eea341c0358f70800b003c28f80071f7e1a7c2928015018e0e341db80010016001405080390726129c014802280730fbc1238f751a0e01ac02f8f7129623dca01ac00100fa3304674834513ad002e00780150a3e002c2928039000a000400f808b13c5002e01a800e800f003c0028007001603fc888808100960cec33e8fbf06dd001e1ca800f000a001c8888081009600d619d867d01f1001e007922101f6001c00bc57d00e9001e00780fb000a03341c686b702d2149400b803d06760e4c0038035010a06340399109021100d600780c70a4a05a400a800502c603ec38b838d076e00d201ec00f0a4a05a400a800502c61c5c063838d076e1a0c8aa8c3f006b006c42e80351b96019c0008909120e243448884e509d100d600a80050002240200dc38d002a031c0028086802f003c0638015000a058c35b80fb0e2e033c066838d076e182c7f782530822443434191550bd201ec00d80170a72051a00dc465002a031c1c683b7000a372c717852d000200dc1238e92802f21744994013801e17b48da8410801f006c00a839100260cac05c800f002602ac00b8397007a02b419580a90132024c04b8123011e026a00bc013065602e402c80748027004c1c880170149004e1ca8375001e0274051853b00ea014402a808d009a023c01a400f8082029c03a800f0025005e0028016817b0454a4e40138026006a020c395003500d60208034802310a400840bb885a004205bc415002102d620d80108167106400840b1882e004204fc3fd0021024628780108113145400840858a520642022c531008901ee29b804480f3110c02240738992011201cc0050071002600a800880db1aec04f4055872e006a027c499002100d604d80a5011a01cc00a80a2803700cc2a48084802f0004036400ba032005400585ed01e219ac87e8fd7003a041413187170be6006c00080110cb600d41fe804f0a16271403a84a7048e005a027cef71f1e3c9c7b18da7049e01e201aca251396283c1f2850b1de1006e0828075094e000400d91b50a8e280a00dd221140d002e2f686650cd63f5c87e80f1003a006c130838f072e002a015c01111be00d44698cb10a55002e0058015076e1c5c80c85f3000200dc03a84a72392091c03d945f02be3ddc7738f111ee2365c0718e0b03e600aa01ec31306220242005c00b00e9005e0448f58801750e406380170016011429d809c802f002c01e9439001e005c058403da87202cc063804f268a015401e86ca8167002c29e804480ab072c06e40138026015200bc013002d02c6009855e815b004c91640ab80262c7a054c0131755029e0098a92814b004c53e40a3802629e204ec013155d026e0098ba68133004c57640978026293a049c013175d02460098ad4811b004c56640858026258a036c01313b901360098a348083004c56680850099009e01380408027005400940618a5e011202ec3e1002101561cb801786560054030839100aa02e4046806d149e085458f8aed06261a5400b8011012217bc02e40918172160483d880d097a02cc02285212805005e195806d002a2bb458f8313149e03d400b8ba7011f151c027853b01320112046c32b0172016600580588117142c00840618182001403040899dda0ae46ce407181120042011c01107e6022200fc88500e200540008adf13ca0014542808b16e61114a1c85f716ee00442f88b6d16de02aca39862d017a007c3f3821507420e7c32f80230cc1022e03880010bf22792038c08b016501460058044802701c400985f505ea1acc02880930a8e0432028c01300ea01c4047858d0bd60142038c091000a1acc08683950a9201c202cc53b0089004e0468075011e002c008801305ea00cc28c83e5000201642a391a310021f040498391078e4f0c00293a30f5a0e5c51d40938d66013c00280b0811f011429d8032811b1acc05a80050181021e0008036808b011416b808725322de2043c5410065007e00f92d2810b18ac547404585ae0e540224083892a004203dc3ef048e3d4203cc2d5013501de210801080d7107c0084069884a004202fc4270021016e20e801080930f9400840479fe2212a013c0270c6618a46504041992e1e5c64c4027813a3272008c0110002009c4ef403f926604ac53b403d807e01d400580c7007a01d434e800b2672) (q (ReplayFast.packedGroup 5 0x12402e80170512057c4318ae4802f002c02c8065003a01c42508b4c802307a4008808d00ca016400d801f009600cc02a86790cfa002c97f80d91eea005c0af91d702ae007401680710056121c241861d0f75005e6fb80051cbe0d0c01f4011800a016400b801b02b2059402a867d0cf6023400592ff01b201940f4801d00e2008c241802b00c202f40084017a1ce07a4a254011811a002c97f805900ca019c1c5838f1f7600bc204400b8016014400a805900ca019c0468005082200c4008801725b607a40f2808f0cf6007c019809f008e1d040248f8f015e14ec03040479cce0d0c1dd8f7a802f0044002808d00ce019402c801500a200c42088017009e399c0728005011a019c0328059002a004402780510062104403a81e9008e00cc0b2828f0099013e04f801e809b37f477b832f0099004603a806516de0014046806700b200540288031002215da023c00502e2011c0384011811e19ec0f4800500ce019402c803317260124028848f2162013c3c480bb00de05c47f8884b1cbe3e5c2728010809f1f0492885490a7626d403c8060806310440af81590392524c8eb815721ce01c424792db03d201140188df7003e3e3c7cb809f0aaa034c5634031803e00cc0248031013e2e4a018c0e71bfa155403f402f858600ba00bc031081a005a017c05700a500a6000804e804b03ec02a8059012a3f8c8c7401d80e60214002840f005e3fc40ba4017804a232c2d7801d004a232c61c805b002e0e3c5978059001e0c1c02f84510b3e099400b801d010207c415280290ca200f403681251ede1bcc77f405f8066022c039801e80b7016c012402780d2009c02f80b51a11016e4658017003a0164040805a80d3342c7bc806b1f05016e1db802100b6017c05a80871a11016e1db8001006e009e686805b1ef5009600b801d00e202047f180590512009415283b7012601cc015402580e2008414480670522194401280270daa3e647c78f210b6e2e7a013c651016a3d647c8865d11ba022c044860d0036007a012c651016e01dc0138fa2802f01a401280ff002d024e0498f7b1f0602dc7ba409381263de40588f72812701dc05a8f7080d300540668073004a4462031c06900a9009601880cf004a01cc205402583da018c08180fb00e2232c00785af012e005400280fb0206040413280250042013e4f8804f0019018e08180fb00e2018c4654029812600a409e4097820603ec067803100b2232c03880650819024e05f81b900d60352007c5f3001d023e7df800e811b3fa40074085a016003a03ed299001d01ce8da800e80d31a7c00740678bf2003a032c5f1001d018e2f4800e80b3) (ReplayFast.packedGroup 4 0x20800f00c601cca588015000e005c005808d000a007c00c809f001a023c33d933500fa00044e0801f009600040048f271ec60b547d0855b0aaa157403080450006475c6d38285057200d487e8ef6801b007c00c809f000252c400680910aa200240088f7b1e4e0d044e9400f80c60084003807300160014000801f1382006404f85770052003400780910476006c0218ef7042a2732003c01500e6002c04680630002007c0038019003a004c04f803301160e3c1db80371ef5007600580630032001c039801f0002005c04689f100be18b4208809f1f4617fc0688f7b071e00da00cc00113d9001e1c7808d25fe033c039800b003e00040318037000e431c007801b0cd600649cc8033011601247ba4019804e3c640494007811a0004005803725fe0364039801f002e001c243848d0916008401d91d7292601ec2aa8f89016a3df2003c0070cda129403a4007811a0004005803725fe005c0398063000e27c400e80390032008404189e100e615fc0f08025004d006606c80cf091e1384184801913dd007600280730016007c00b800d012215447c4401b800227aa00bc00b011a00f2005c075001615e2008d2ff0309002e00a80750016016400883ef094215da008c1e9011a016400d801f009600cc00592ff0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33387 : (runProg 6 (evenMask 217) (s33387,get4 s33387 0) p33387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h87 h94 h96 h100 h106 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s33387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5138 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5714 u106 106),Z1788,Z1788⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7158,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z999,(R (R Z5341 u32 32) u96 96),Z999,Z999⟩,⟨(R u7 Z1997 7),Z5829,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7298,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4906,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,Z5476,Z1224,Z1224⟩,⟨Z2239,Z6834,Z2239,Z2239⟩,⟨Z3388,Z7567,Z3388,Z3388⟩⟩,⟨⟨Z625,Z5008,Z625,Z625⟩,⟨(R u94 Z1475 94),(R (R Z5629 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7783,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4071 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z5175,Z892,Z892⟩,⟨Z1829,Z5738,Z1829,Z1829⟩,⟨(R (R Z2769 u118 118) u125 125),Z7204,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4454 u32 32) u96 96),Z289,Z289⟩,⟨Z1056,Z5366,Z1056,Z1056⟩,⟨Z2058,Z5861,Z2058,Z2058⟩,⟨(R u121 Z3047 121),Z7419,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4942 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5522 u100 100) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2275 76),Z6874,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3469,Z7608,Z3469,Z3469⟩⟩,⟨⟨Z679,Z5030,Z679,Z679⟩,⟨Z1572,(R (R Z5645 u32 32) u96 96),Z1572,Z1572⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7012,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7827 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R (R Z5237 u32 32) u96 96) u106 106),Z915,Z915⟩,⟨Z1903,(R Z5766 u106 106),Z1903,Z1903⟩,⟨Z2853,Z7240,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z314 7),(R Z4501 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z5406,Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z6757,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7467,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4961,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1346 28),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6898 u111 111),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3521,Z7668,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5060 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5665 u100 100) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),Z7055,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4330 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u87 87),Z5266,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,(R Z5785 u106 106),Z1963,Z1963⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7269 u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4610,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z6806,Z2200,Z2200⟩,⟨Z3335,Z7515,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4988 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1391 u92 92),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2425,Z6924,Z2425,Z2425⟩,⟨Z3583,Z7713,Z3583,Z3583⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5116 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,(R Z5692 u100 100),Z1723,Z1723⟩,⟨Z2658,Z7117,Z2658,Z2658⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5149 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z5722,Z1802,Z1802⟩,⟨Z2735,Z7169,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4436 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1006 116),(R (R Z5345 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2016 71),Z5837,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z7316,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,Z4912,Z387,Z387⟩,⟨(R Z1231 u87 87),Z5487,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2243,Z6849,Z2243,Z2243⟩,⟨Z3415,Z7583,Z3415,Z3415⟩⟩,⟨⟨Z641,(R Z5013 u106 106),Z641,Z641⟩,⟨Z1487,(R (R Z5633 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6981,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R Z7791 u111 111),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4084 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z902,Z5184,Z902,Z902⟩,⟨(R Z1839 u52 52),Z5745,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨Z294,(R (R Z4462 u32 32) u96 96),Z294,Z294⟩,⟨(R Z1072 u87 87),(R Z5374 u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2071,Z5869,Z2071,Z2071⟩,⟨(R u121 Z3057 121),Z7437,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z450,Z4946,Z450,Z450⟩,⟨Z1282,(R Z5547 u106 106),Z1282,Z1282⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3473,(R Z7615 u111 111),Z3473,Z3473⟩⟩,⟨⟨(R u94 Z686 94),Z5035,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1578 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 Z2589 116),Z7021,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3718,(R Z7837 u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4202 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5242 u32 32) u96 96),Z926,Z926⟩,⟨Z1919,(R Z5770 u106 106),Z1919,Z1919⟩,⟨Z2862,Z7247,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z318 71),Z4524,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1113 94),Z5415,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2128 121),Z6775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7473,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4969 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R (R Z5600 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6905,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3534,Z7674,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),Z5066,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),(R (R Z5670 u100 100) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2643 116),Z7064,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,(R Z5275 u106 106),Z970,Z970⟩,⟨(R (R Z1975 u110 110) u118 118),Z5791,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2914,(R Z7275 u111 111),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),Z4638,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1183,(R (R Z5439 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3355,Z7535,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4992 u100 100) u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1398 28),(R (R Z5617 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u46 Z2458 46),Z6933,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,Z7723,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5120 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,(R Z5701 u100 100),Z1735,Z1735⟩,⟨(R u116 Z2694 116),Z7123,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z5154 u106 106),Z877,Z877⟩,⟨(R Z1816 u100 100),Z5729,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7191,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4442 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1015 116),(R (R Z5349 u32 32) u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2038,Z5847,Z2038,Z2038⟩,⟨(R u57 Z3029 57),Z7349,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z410,Z4920,Z410,Z410⟩,⟨(R u57 Z1239 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6855,Z2248,Z2248⟩,⟨Z3427,Z7597,Z3427,Z3427⟩⟩,⟨⟨Z649,(R Z5017 u106 106),Z649,Z649⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5637 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2542 121),Z6987,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7802,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z906,(R Z5198 u106 106),Z906,Z906⟩,⟨Z1879,(R Z5753 u106 106),Z1879,Z1879⟩,⟨Z2834,Z7223,Z2834,Z2834⟩⟩,⟨⟨Z298,(R Z4472 u100 100),Z298,Z298⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z6715,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3069,Z7456,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z469 76),Z4951,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6889,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3498,Z7634,Z3498,Z3498⟩⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨Z1595,(R (R Z5653 u100 100) u106 106),Z1595,Z1595⟩,⟨(R (R Z2611 u118 118) u122 122),Z7030,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3729,(R Z7850 u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4262 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5246 u32 32) u96 96),Z941,Z941⟩,⟨Z1924,(R Z5777 u106 106),Z1924,Z1924⟩,⟨(R Z2873 u87 87),Z7260,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4562 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),Z5427,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u46 Z2147 46),Z6789,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3317,Z7485,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4980 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,(R (R Z5604 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,⟨Z3548,Z7697,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z5081,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5675 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2647 116),Z7074,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3789⟩⟩,⟨⟨⟨Z160,Z4408,Z160,Z160⟩,⟨(R u28 Z975 28),Z5296,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),Z5810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z7283,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4662,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),(R (R Z5444 u100 100) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,(R Z6815 u111 111),Z2219,Z2219⟩,⟨Z3373,Z7542,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4997 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5621 u32 32) u96 96),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u46 Z2469 46),Z6939,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3610,Z7769,Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R Z5124 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5706 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2701 116),Z7141,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,Z5163,Z887,Z887⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,⟨Z2761,Z7197,Z2761,Z2761⟩⟩,⟨⟨Z269,(R (R Z4448 u32 32) u96 96),Z269,Z269⟩,⟨Z1032,(R Z5354 u100 100),Z1032,Z1032⟩,⟨Z2047,Z5854,Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z7379,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4935,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,Z6864,Z2256,Z2256⟩,⟨Z3443,(R Z7602 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z653,Z5021,Z653,Z653⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5641 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u121 Z2550 121),Z7005,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7814,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4150 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z5221,Z911,Z911⟩,⟨Z1897,(R Z5761 u106 106),Z1897,Z1897⟩,⟨Z2849,Z7231,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5396,Z1088,Z1088⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7461,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z491 u106 106),Z4957,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u94 Z1331 94),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6894,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3505,Z7639,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),Z5050,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5660 u100 100),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2633,Z7045,Z2633,Z2633⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4318 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z947,(R Z5256 u100 100),Z947,Z947⟩,⟨Z1937,(R Z5781 u106 106),Z1937,Z1937⟩,⟨(R Z2877 u87 87),Z7265,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4580 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨Z3322,Z7497,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4984 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1387,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1387,Z1387⟩,⟨Z2417,Z6918,Z2417,Z2417⟩,⟨Z3570,Z7705,Z3570,Z3570⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5102 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5688 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7098,Z2652,Z2652⟩,Z3805⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4422 u32 32) u96 96) u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z982,Z5325,Z982,Z982⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7289,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4698,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u32 32),(R Z5466 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,Z6830,Z2235,Z2235⟩,⟨Z3382,Z7551,Z3382,Z3382⟩⟩,⟨⟨Z609,Z5003,Z609,Z609⟩,⟨Z1461,(R (R Z5625 u32 32) u96 96),Z1461,Z1461⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6945,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3632,Z7777,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5128 u100 100) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5710 u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u116 Z2710 116),(R Z7149 u111 111),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5139,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5715 u106 106),Z1789,Z1789⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7163,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1000 116),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2007 71),Z5831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7299,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4907,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1227,Z5480,Z1227,Z1227⟩,⟨(R Z2240 u111 111),Z6835,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3390,Z7579,Z3390,Z3390⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨(R u94 Z1476 94),(R (R Z5630 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2512 57),Z6975,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7787,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4072 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z5176,Z894,Z894⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),Z7206,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z291,(R (R Z4458 u32 32) u96 96),Z291,Z291⟩,⟨Z1058,Z5368,Z1058,Z1058⟩,⟨Z2059,Z5864,Z2059,Z2059⟩,⟨(R u121 Z3048 121),Z7423,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4943,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5539,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2278 76),(R Z6875 u111 111),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3470,(R Z7609 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z680,Z5031,Z680,Z680⟩,⟨(R Z1574 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7015,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z7829,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z916,(R (R Z5239 u32 32) u96 96),Z916,Z916⟩,⟨Z1905,(R Z5767 u106 106),Z1905,Z1905⟩,⟨Z2854,Z7241,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z315 7),(R Z4502 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1107 94),Z5407,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2123 121),(R Z6761 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7469,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4962,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1347 28),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6900,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3522,Z7669,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z5061 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5667 u100 100) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2639,Z7059,Z2639,Z2639⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z967,(R Z5268 u106 106),Z967,Z967⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5786 u106 106),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7271,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2206,Z6807,Z2206,Z2206⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4989 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1392 u92 92),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2426,Z6925,Z2426,Z2426⟩,⟨Z3586,Z7714,Z3586,Z3586⟩⟩,⟨⟨Z788,(R (R (R Z5117 u32 32) u96 96) u106 106),Z788,Z788⟩,⟨Z1724,(R Z5696 u100 100),Z1724,Z1724⟩,⟨Z2659,Z7119,Z2659,Z2659⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5150 u106 106),Z859,Z859⟩,⟨(R Z1813 u100 100),Z5723,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2738,Z7179,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4438 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1008,(R (R Z5346 u32 32) u96 96),Z1008,Z1008⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7328,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4913,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5502,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2244,Z6851,Z2244,Z2244⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨Z644,(R Z5014 u106 106),Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5634 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z6983,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3654,Z7793,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z903,Z5187,Z903,Z903⟩,⟨(R Z1842 u52 52),Z5747,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2827,Z7218,Z2827,Z2827⟩⟩,⟨⟨Z295,(R (R Z4463 u32 32) u96 96),Z295,Z295⟩,⟨(R Z1073 u87 87),(R Z5375 u106 106),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2072,Z5871,Z2072,Z2072⟩,⟨(R u121 Z3058 121),Z7440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,Z4947,Z459,Z459⟩,⟨Z1288,(R Z5548 u106 106),Z1288,Z1288⟩,⟨(R u46 Z2297 46),Z6886,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3489,Z7623,Z3489,Z3489⟩⟩,⟨⟨Z689,Z5036,Z689,Z689⟩,⟨Z1579,(R (R Z5650 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u116 Z2590 116),Z7023,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3719,(R Z7843 u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4208 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5243 u32 32) u96 96),Z935,Z935⟩,⟨Z1920,(R Z5771 u106 106),Z1920,Z1920⟩,⟨Z2863,Z7257,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4528,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5416,Z1114,Z1114⟩,⟨(R Z2131 u106 106),Z6785,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7479,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),Z4972,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1367,(R (R Z5601 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6906,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3545,Z7681,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),Z5068,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R Z5671 u100 100) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2644 116),Z7068,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4358,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨(R (R Z1976 u110 110) u118 118),Z5795,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2923 116),Z7277,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4640,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1186,(R (R Z5440 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,⟨Z3357,Z7538,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z590 76),(R Z4993 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1403 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2459,Z6935,Z2459,Z2459⟩,⟨Z3596,Z7726,Z3596,Z3596⟩⟩,⟨⟨Z799,(R (R Z5121 u32 32) u96 96),Z799,Z799⟩,⟨Z1744,(R Z5702 u100 100),Z1744,Z1744⟩,⟨(R u116 Z2696 116),Z7124,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z5155 u106 106),Z879,Z879⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z7193,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4443 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1017 u92 92),(R (R Z5350 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2041,Z5850,Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z7362,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4924 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,Z6856,Z2250,Z2250⟩,⟨Z3428,Z7598,Z3428,Z3428⟩⟩,⟨⟨Z650,(R Z5018 u106 106),Z650,Z650⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5638 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2544 121),Z6988,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,Z7808,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4139 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z5201,Z908,Z908⟩,⟨Z1893,(R Z5756 u106 106),Z1893,Z1893⟩,⟨Z2836,(R Z7224 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4474 u100 100) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,Z5383,Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6716,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3071,Z7457,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4953 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u94 Z1319 94),(R (R (R (R Z5588 u32 32) u96 96) u100 100) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6890,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3500,Z7635,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),Z5046,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R Z5655 u100 100),Z1598,Z1598⟩,⟨Z2613,(R Z7031 u111 111),Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4263 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5248 u100 100) u106 106),Z942,Z942⟩,⟨Z1925,(R Z5778 u106 106),Z1925,Z1925⟩,⟨(R Z2874 u87 87),Z7261,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4564 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5428,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6793,Z2151,Z2151⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z531,(R (R (R Z4981 u32 32) u96 96) u106 106),Z531,Z531⟩,⟨Z1384,(R (R Z5606 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2408,Z6912,Z2408,Z2408⟩,⟨Z3550,Z7698,Z3550,Z3550⟩⟩,⟨⟨Z758,(R (R Z5089 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5680 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2648 116),Z7075,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3791⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4410,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z976,Z5305,Z976,Z976⟩,⟨(R u7 Z1986 7),Z5814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7284 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1204 u32 32),(R Z5445 u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,⟨Z3375,(R Z7543 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4998 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5622 u32 32) u96 96),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2472,Z6941,Z2472,Z2472⟩,⟨Z3611,Z7771,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5125 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z5707 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2703 116),Z7144,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,Z5171,Z888,Z888⟩,⟨Z1823,Z5735,Z1823,Z1823⟩,⟨Z2764,Z7198,Z2764,Z2764⟩⟩,⟨⟨Z270,(R (R Z4450 u32 32) u96 96),Z270,Z270⟩,⟨Z1044,(R Z5356 u100 100),Z1044,Z1044⟩,⟨Z2052,Z5856,Z2052,Z2052⟩,⟨(R u57 Z3034 57),(R Z7392 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6865,Z2259,Z2259⟩,⟨Z3445,Z7604,Z3445,Z3445⟩⟩,⟨⟨Z654,Z5022,Z654,Z654⟩,⟨Z1553,(R (R Z5642 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z7008,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7823,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4154,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z912,(R (R Z5222 u32 32) u96 96),Z912,Z912⟩,⟨Z1899,(R Z5762 u106 106),Z1899,Z1899⟩,⟨Z2850,Z7234,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z308 7),(R Z4487 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5397,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7463,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4958,Z493,Z493⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6895,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3506,Z7652,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z5051,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5661 u100 100),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2634 u52 52),Z7046,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4319 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z952,(R Z5258 u106 106),Z952,Z952⟩,⟨Z1951,(R Z5782 u106 106),Z1951,Z1951⟩,⟨Z2878,Z7266,Z2878,Z2878⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4584 u106 106),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1141 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z6801,Z2194,Z2194⟩,⟨Z3325,(R Z7498 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4985 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1388 u92 92),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2418,Z6919,Z2418,Z2418⟩,⟨Z3575,Z7707,Z3575,Z3575⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5108,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),(R Z5689 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7106,Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4424 u32 32) u96 96) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z984 28),(R (R Z5327 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1993 7),Z5822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7291 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u32 32),(R Z5468 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u111 111),Z6831,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3384,Z7553,Z3384,Z3384⟩⟩,⟨⟨Z615,Z5004,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5626 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6950,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3635,Z7778,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R Z5131 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5711 u106 106),Z1765,Z1765⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7153,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z5142,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5716 u106 106),Z1790,Z1790⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7166,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4433 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,(R (R Z5343 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u71 Z2010 71),Z5833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7300,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4908 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5483,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2241 u111 111),Z6838,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3410,Z7581,Z3410,Z3410⟩⟩,⟨⟨Z632,Z5011,Z632,Z632⟩,⟨(R u94 Z1481 94),(R (R Z5631 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2515 57),Z6976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,(R Z7788 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4076 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5178,Z897,Z897⟩,⟨Z1833,Z5743,Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z7211,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z292,(R (R Z4459 u32 32) u96 96),Z292,Z292⟩,⟨Z1067,Z5371,Z1067,Z1067⟩,⟨Z2064,Z5866,Z2064,Z2064⟩,⟨(R u121 Z3055 121),Z7433,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z436,Z4944,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5544 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R Z6878 u111 111),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,Z7613,Z3471,Z3471⟩⟩,⟨⟨(R u94 Z681 94),Z5033,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1575 u32 32),(R (R Z5647 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7017,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,(R Z7831 u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5240 u32 32) u96 96),Z917,Z917⟩,⟨Z1911,(R Z5768 u106 106),Z1911,Z1911⟩,⟨Z2856,Z7243,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z316 7),(R Z4510 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6763,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3255,Z7470,Z3255,Z3255⟩⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨(R u28 Z1349 28),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6902,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z5063 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5668 u100 100) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),Z7060,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u87 87),(R Z5270 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1973 u118 118),(R Z5787 u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2910 116),Z7273,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4630,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6809,Z2207,Z2207⟩,⟨Z3352,(R Z7519 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4990 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1393,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1393,Z1393⟩,⟨Z2427,Z6928,Z2427,Z2427⟩,⟨Z3589,Z7717,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5118 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1726,(R Z5698 u100 100),Z1726,Z1726⟩,⟨Z2665,Z7120,Z2665,Z2665⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5151 u106 106),Z864,Z864⟩,⟨(R Z1814 u100 100),Z5725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7184,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4440 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1009 116),(R (R Z5347 u32 32) u96 96),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u71 Z2022 71),Z5844,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7332,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4914,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5505,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,⟨Z3424,(R Z7585 u111 111),Z3424,Z3424⟩⟩,⟨⟨Z646,(R Z5015 u106 106),Z646,Z646⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5635 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2538 121),Z6984,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3656,Z7798,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z5191,Z904,Z904⟩,⟨(R Z1844 u52 52),Z5750,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2830,Z7220,Z2830,Z2830⟩⟩,⟨⟨Z296,(R (R Z4464 u32 32) u96 96),Z296,Z296⟩,⟨Z1074,(R Z5377 u106 106),Z1074,Z1074⟩,⟨Z2076,Z5872,Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z7443,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,Z4948,Z460,Z460⟩,⟨(R u28 Z1290 28),Z5576,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,⟨Z3491,(R Z7624 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z692 94),Z5038,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1591,(R (R Z5651 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2596,Z7027,Z2596,Z2596⟩,⟨Z3721,Z7845,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R (R Z5244 u32 32) u96 96),Z938,Z938⟩,⟨Z1921,(R Z5772 u106 106),Z1921,Z1921⟩,⟨Z2865,Z7258,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1116 94),Z5417,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u46 Z2141 46),Z6786,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7480 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4975,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1378,(R (R Z5602 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,⟨Z3546,(R Z7682 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5075 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5672 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),Z7069,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4370 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),Z5292,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z5797,Z1977,Z1977⟩,⟨(R (R Z2928 u118 118) u128 128),Z7278,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R Z5441 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2214,Z6813,Z2214,Z2214⟩,⟨Z3359,Z7539,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4994 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1409 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2461,Z6937,Z2461,Z2461⟩,⟨Z3606,(R Z7727 u111 111),Z3606,Z3606⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5122 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1757,(R Z5704 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2697 116),Z7127,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5156 u106 106),Z882,Z882⟩,⟨Z1819,Z5731,Z1819,Z1819⟩,⟨Z2757,Z7194,Z2757,Z2757⟩⟩,⟨⟨Z267,(R (R Z4444 u32 32) u96 96),Z267,Z267⟩,⟨Z1023,(R (R Z5351 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2042,Z5851,Z2042,Z2042⟩,⟨(R u57 Z3031 57),Z7366,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6858,Z2253,Z2253⟩,⟨Z3430,Z7599,Z3430,Z3430⟩⟩,⟨⟨Z651,(R Z5019 u106 106),Z651,Z651⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5639 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2547 121),Z6991,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7809 u111 111),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4140 u32 32) u96 96),Z35,Z35⟩,⟨Z909,Z5206,Z909,Z909⟩,⟨Z1894,(R Z5759 u106 106),Z1894,Z1894⟩,⟨Z2839,Z7226,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),(R Z4478 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5389,Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6727,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7458 u111 111),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4954 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u94 Z1320 94),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7636,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z5047,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5656 u100 100),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2629,Z7033,Z2629,Z2629⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4264 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5249 u100 100),Z943,Z943⟩,⟨Z1928,(R Z5779 u106 106),Z1928,Z1928⟩,⟨(R Z2875 u87 87),(R Z7262 u111 111),(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4570 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2154 46),Z6795,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R Z4982 u32 32) u96 96),Z535,Z535⟩,⟨Z1385,(R (R Z5607 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2413,Z6913,Z2413,Z2413⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨Z773,(R Z5090 u100 100),Z773,Z773⟩,⟨(R u65 Z1700 65),(R Z5682 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7077,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3801⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4412,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z978 28),Z5308,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),Z5815,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7286,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4674,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,(R Z5464 u106 106),Z1205,Z1205⟩,⟨Z2224,Z6818,Z2224,Z2224⟩,⟨Z3376,Z7547,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5000 u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1447,(R (R Z5623 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2498,Z6942,Z2498,Z2498⟩,⟨Z3613,Z7772,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5126 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5708 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2705 116),Z7145,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3927 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z890,Z5172,Z890,Z890⟩,⟨Z1825,Z5736,Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),Z7202,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4451 u32 32) u96 96),Z286,Z286⟩,⟨Z1046,(R Z5362 u100 100),Z1046,Z1046⟩,⟨Z2053,Z5857,Z2053,Z2053⟩,⟨(R u121 Z3045 121),Z7394,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4939 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u12 12),(R Z6866 u111 111),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩,⟨⟨Z657,Z5027,Z657,Z657⟩,⟨Z1566,(R (R Z5643 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2556,Z7009,Z2556,Z2556⟩,⟨Z3690,(R Z7824 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4162,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,(R (R (R Z5235 u32 32) u96 96) u100 100),Z913,Z913⟩,⟨Z1900,(R Z5763 u106 106),Z1900,Z1900⟩,⟨Z2851,Z7237,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),(R Z4494 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5398,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7464,Z3231,Z3231⟩⟩,⟨⟨(R Z514 u12 12),Z4959,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6896,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3517,Z7656,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),Z5052,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u87 87),(R (R Z5663 u100 100) u106 106),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2635 u52 52),Z7048,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R (R Z4320 u32 32) u96 96),Z87,Z87⟩,⟨Z958,Z5260,Z958,Z958⟩,⟨Z1954,(R Z5783 u106 106),Z1954,Z1954⟩,⟨Z2888,Z7267,Z2888,Z2888⟩⟩,⟨⟨Z334,Z4594,Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z6802,Z2196,Z2196⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4986 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1389 u92 92),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2420,Z6920,Z2420,Z2420⟩,⟨Z3581,Z7708,Z3581,Z3581⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5113,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1706,(R Z5690 u100 100),Z1706,Z1706⟩,⟨Z2656,Z7107,Z2656,Z2656⟩,Z3818⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4428 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z987 28),Z5338,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7293,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4724,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1220,(R Z5469 u106 106),Z1220,Z1220⟩,⟨(R Z2237 u111 111),Z6832,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3385,(R Z7561 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z620,Z5005,Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5627 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6962,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3642,(R Z7779 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z5132 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5712 u106 106),Z1773,Z1773⟩,⟨(R u116 Z2714 116),Z7154,(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5148 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5717,Z1791,Z1791⟩,⟨Z2719,(R Z7167 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4434 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1003 116),(R (R Z5344 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2013 71),Z5835,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4911 u106 106),Z386,Z386⟩,⟨(R (R Z1230 u87 87) u96 96),Z5485,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨Z635,(R Z5012 u106 106),Z635,Z635⟩,⟨Z1485,(R (R Z5632 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u57 Z2516 57),Z6978,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,Z7790,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5183,Z899,Z899⟩,⟨Z1836,Z5744,Z1836,Z1836⟩,⟨Z2825,Z7215,Z2825,Z2825⟩⟩,⟨⟨Z293,(R (R Z4461 u32 32) u96 96),Z293,Z293⟩,⟨(R Z1070 u87 87),(R Z5373 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2070,Z5868,Z2070,Z2070⟩,⟨(R u121 Z3056 121),Z7436,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z440,Z4945,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5545 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6884,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3472,Z7614,Z3472,Z3472⟩⟩,⟨⟨(R u94 Z684 94),Z5034,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1576 u32 32),(R (R Z5648 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7018,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z7836,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R (R Z5241 u32 32) u96 96),Z924,Z924⟩,⟨Z1914,(R Z5769 u106 106),Z1914,Z1914⟩,⟨Z2859,Z7244,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z317 7),(R Z4516 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1110 94),Z5411,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7471 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4966 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,(R (R Z5599 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6903,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3528,Z7673,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),Z5064,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R (R Z5669 u100 100) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2642 116),Z7061,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u87 87),(R Z5272 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5788 u106 106),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 Z2911 116),Z7274,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5438 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2210,Z6810,Z2210,Z2210⟩,⟨Z3353,Z7531,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z585 76),(R Z4991 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1396 28),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2454,Z6932,Z2454,Z2454⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5119 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,(R Z5699 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2693 116),Z7121,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z5152 u106 106),Z875,Z875⟩,⟨(R Z1815 u100 100),Z5727,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7185 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4441 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 Z1012 116),(R (R Z5348 u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2030,Z5846,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7339,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4919,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2247,(R Z6853 u111 111),Z2247,Z2247⟩,⟨Z3425,Z7587,Z3425,Z3425⟩⟩,⟨⟨Z647,(R Z5016 u106 106),Z647,Z647⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5636 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,Z7799,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R (R Z5195 u32 32) u96 96),Z905,Z905⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨Z2833,Z7221,Z2833,Z2833⟩⟩,⟨⟨Z297,(R (R Z4466 u32 32) u96 96),Z297,Z297⟩,⟨(R Z1075 u87 87),(R Z5380 u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2077 u100 100),Z6713,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3060 121),Z7454,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4950,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),Z5578,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6888,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3495,(R Z7627 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R Z700 u110 110),Z5039,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1592,(R (R Z5652 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u116 Z2602 116),(R Z7028 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3722,(R Z7847 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5245 u32 32) u96 96),Z940,Z940⟩,⟨Z1923,(R Z5773 u106 106),Z1923,Z1923⟩,⟨Z2868,Z7259,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),(R Z4560 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1119 94),(R (R Z5418 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u46 Z2143 46),Z6788,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7482,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1379,(R (R Z5603 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2404,Z6910,Z2404,Z2404⟩,⟨Z3547,Z7684,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R Z5078 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5673 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z7073,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3787⟩⟩,⟨⟨⟨Z141,(R Z4376 u100 100),Z141,Z141⟩,⟨Z973,Z5293,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7279,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4654,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R (R Z5442 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2217,Z6814,Z2217,Z2217⟩,⟨Z3372,Z7541,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4995 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5620 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2463,Z6938,Z2463,Z2463⟩,⟨Z3609,Z7729,Z3609,Z3609⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5123 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5705 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2699 116),Z7137,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,Z5158,Z885,Z885⟩,⟨Z1820,Z5733,Z1820,Z1820⟩,⟨Z2758,Z7195,Z2758,Z2758⟩⟩,⟨⟨Z268,(R (R Z4446 u32 32) u96 96),Z268,Z268⟩,⟨Z1030,(R (R Z5353 u100 100) u106 106),Z1030,Z1030⟩,⟨Z2044,Z5853,Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R Z7367 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4929,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z6859,Z2254,Z2254⟩,⟨Z3441,Z7601,Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z5020 u106 106),Z652,Z652⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5640 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2548 121),Z7001,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,(R Z7812 u111 111),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R (R Z5209 u32 32) u96 96),Z910,Z910⟩,⟨Z1895,(R Z5760 u106 106),Z1895,Z1895⟩,⟨Z2848,Z7227,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R Z4484 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5390,Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z6732,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u116 Z3105 116),Z7460,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4956 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1322,Z1322⟩,⟨(R (R Z2347 u111 111) u125 125),Z6893,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3503,Z7638,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),Z5049,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5658 u100 100),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2632,Z7042,Z2632,Z2632⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4294,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z945,(R Z5251 u100 100),Z945,Z945⟩,⟨Z1931,(R Z5780 u106 106),Z1931,Z1931⟩,⟨(R Z2876 u87 87),Z7264,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4578 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5430,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u58 58),Z6798,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨Z545,(R (R Z4983 u32 32) u96 96),Z545,Z545⟩,⟨Z1386,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1386,Z1386⟩,⟨Z2415,Z6916,Z2415,Z2415⟩,⟨Z3568,Z7704,Z3568,Z3568⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5093,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1701 65),(R Z5683 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7078,Z2651,Z2651⟩,Z3803⟩⟩,⟨⟨⟨Z164,Z4416,Z164,Z164⟩,⟨(R u28 Z981 28),(R (R Z5314 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),Z5816,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7287 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4682,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1206 u32 32),(R Z5465 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2230,Z6825,Z2230,Z2230⟩,⟨Z3378,Z7548,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z5002 u106 106),Z599,Z599⟩,⟨Z1458,(R (R Z5624 u32 32) u96 96),Z1458,Z1458⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z6943 u111 111),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3620,Z7775,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R Z5127 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),(R Z5709 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2707 116),Z7148,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4070 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z891,Z5173,Z891,Z891⟩,⟨Z1827,Z5737,Z1827,Z1827⟩,⟨(R (R Z2767 u118 118) u125 125),Z7203,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4452 u32 32) u96 96),Z288,Z288⟩,⟨Z1049,(R Z5363 u106 106),Z1049,Z1049⟩,⟨Z2055,Z5859,Z2055,Z2055⟩,⟨(R u121 Z3046 121),Z7414,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6870,Z2274,Z2274⟩,⟨Z3449,Z7607,Z3449,Z3449⟩⟩,⟨⟨Z663,Z5029,Z663,Z663⟩,⟨Z1571,(R (R Z5644 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2560,Z7011,Z2560,Z2560⟩,⟨Z3691,Z7826,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4166,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,(R (R Z5236 u32 32) u96 96),Z914,Z914⟩,⟨Z1902,(R Z5765 u106 106),Z1902,Z1902⟩,⟨Z2852,Z7239,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z312 7),(R Z4500 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1104 94),Z5402,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2095 57),Z6755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7465 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4960,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1343 28),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6897,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3519,Z7659,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z5053,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5664 u100 100) u106 106),Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z7054,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u87 87),Z5261,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1957,(R Z5784 u106 106),Z1957,Z1957⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7268,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4595,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z6803 u111 111),Z2198,Z2198⟩,⟨Z3328,Z7513,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4987 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1390 u92 92),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2423,Z6923,Z2423,Z2423⟩,⟨Z3582,Z7711,Z3582,Z3582⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R (R Z5115 u32 32) u96 96) u100 100),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1712,(R Z5691 u100 100),Z1712,Z1712⟩,⟨Z2657,Z7111,Z2657,Z2657⟩,Z3822⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z997,(R (R (R Z5340 u32 32) u96 96) u100 100),Z997,Z997⟩,⟨(R u7 Z1996 7),Z5828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7294,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4732,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1221,(R Z5470 u106 106),Z1221,Z1221⟩,⟨(R Z2238 u111 111),Z6833,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3386,Z7563,Z3386,Z3386⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5628 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6967,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3644,Z7781,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z5136 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5713 u106 106),Z1787,Z1787⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7157,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33387 ok33387)
