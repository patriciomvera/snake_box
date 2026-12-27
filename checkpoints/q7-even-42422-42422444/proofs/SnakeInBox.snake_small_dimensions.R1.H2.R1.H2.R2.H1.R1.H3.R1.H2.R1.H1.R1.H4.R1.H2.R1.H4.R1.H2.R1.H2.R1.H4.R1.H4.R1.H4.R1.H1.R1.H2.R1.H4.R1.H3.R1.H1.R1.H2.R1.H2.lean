import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s32341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1035920280117755944) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 8486529217773582450784) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194637) (lf 7969849215037097885734) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (node (lf 97318121824393) (lf 1053968763756265516) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 7453178234893030866952) (lf 16174948559) (lf 16174948559)) (lf 8523800663)) (node (node (lf 14027202705) (lf 1117009265149542484) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 6272640659568023879692) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 85232590957989897477251082) (lf 116554004594716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 1117018059967332410) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 8191210135125922136086) (lf 15772475619) (lf 15772475619)) (lf 3178821))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 9150611973642008690728) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058123378647646346) (lf 9372063007504822370404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772475567) (lf 7453340383171314171946) (lf 15772475567) (lf 15772475567))) (node (node (lf 112709673787525) (lf 15301640199) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 136351656640566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 7453340364479616499720) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 1035951068926492768) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 139653681234026) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701915) (lf 972854492306014220) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 2214846487) (lf 954855485616783400) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 9371972922318135263308) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369781444) (lf 7453232287984164061210) (lf 15369781444) (lf 15369781444)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 15033172012) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713499443340) (lf 936825696159399948) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792527724592) (lf 972874283515314224) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 6124985642184786214924) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783935)) (node (node (lf 10256777044238822162438) (lf 92364748423196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 171531867439144) (lf 1026920777310191670) (lf 171531867439144) (lf 171531867439144)) (node (lf 9371954918371161129118) (lf 7969714097152671875092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8486484175180238897236) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 7453340377673756033056) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 188423) (lf 11274616843) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 1080976068271767596) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 909831586588475454) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 5435957261) (lf 119856096297018) (lf 5435957261) (lf 5435957261)) (node (lf 1564847) (lf 14630469718) (lf 1564847) (lf 1564847)) (node (lf 53332287348821) (lf 6272586616372495335436) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 14563844233) (lf 15033171996) (lf 14563844233) (lf 14563844233)) (node (lf 12819292319) (lf 9150666024534118629430) (lf 12819292319) (lf 12819292319)) (node (lf 123709958062240) (lf 6125057705276382412822) (lf 123709958062240) (lf 123709958062240)) (lf 3277113)) (node (node (lf 1843361) (lf 1026913080728567848) (lf 1843361) (lf 1843361)) (node (lf 14564253893) (lf 1144039658134208598) (lf 14564253893) (lf 14564253893)) (node (lf 1925227) (lf 7969759141945038684196) (lf 1925227) (lf 1925227)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8412697174696010661928) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9371999954911015813216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 7453376409769309945894) (lf 7315497005) (lf 7315497005))) (node (node (lf 106507) (lf 1105978) (lf 106507) (lf 106507)) (node (lf 92919873962120) (lf 1144042956669141036) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353741) (lf 6125057697579801018376) (lf 132506252353741) (lf 132506252353741)) (lf 7986667575)) (node (node (lf 1812111379) (lf 123154631229526) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388194831515674) (lf 7969759128750899150860) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 981871590588432522) (lf 131948912230428) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1144050653250650170) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7674755344256643710998) (lf 15772442787) (lf 15772442787)) (lf 3211591))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 9371981909726180720680) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 9372063008604333998182) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114652847) (lf 7969903260431649685546) (lf 17114652847) (lf 17114652847))) (node (node (lf 112159649513604) (lf 15435874315) (lf 112159649513604) (lf 112159649513604)) (node (lf 128654538793098) (lf 704570) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 2040024)) (node (node (lf 46731190509587) (lf 1144037459983581280) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 7453160227091591118868) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 4228112411) (lf 1026913080728453160) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 9150639015030982262860) (lf 15369543875) (lf 15369543875)) (node (lf 15369535652) (lf 7453277323980437848090) (lf 15369535652) (lf 15369535652)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 1105948) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 16107044908) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 936830094205911060) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 7969903271426765963326) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 17046683659) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 131955086458956) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 12282159251) (lf 1053934678895296540) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115739) (lf 8486484158687564480566) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 7453277320681902964756) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 9150611997831264501844) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243941) (lf 7674755349754201849888) (lf 62129454243941) (lf 62129454243941)) (lf 3490139))) (node (node (node (lf 1237127) (lf 1026913083346157608) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 1008922871206674476) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 5460866824533992112136) (lf 62127843434573) (lf 62127843434573)) (lf 1859763)) (node (node (lf 3288604689) (lf 954875280517398604) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 15704342614) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549291054346977364) (lf 7969687071156861091852) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3293449)) (node (node (lf 118757994446996) (lf 16107044892) (lf 118757994446996) (lf 118757994446996)) (node (lf 140200551833775) (lf 1117004865827602490) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 2885984291) (lf 8265060171711282511912) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 1080992560946430038) (lf 14564253833) (lf 14564253833)) (node (lf 13355992207901063921706) (lf 7453340379872779288612) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 8486511172588747358248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410282221763) (lf 8634112179761805312100) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175161519) (lf 8191264187117543702566) (lf 16175161519) (lf 16175161519))) (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 116560447045686) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206673) (lf 6494001586253917896712) (lf 15101206673) (lf 15101206673)) (lf 17114783975)) (node (node (lf 5570256915) (lf 139647305891926) (lf 5570256915) (lf 5570256915)) (node (lf 3691405351) (lf 136354743648356) (lf 3691405351) (lf 3691405351)) (node (lf 122060489244874) (lf 792710507210866700) (lf 122060489244874) (lf 122060489244874)) (lf 3326231)) (node (node (lf 18143888236565) (lf 1035953265466703900) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1117004865827684428) (lf 15235342531) (lf 15235342531)) (node (lf 57731139264549) (lf 6125039693076896153626) (lf 57731139264549) (lf 57731139264549)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 9150666016837537234984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 9372063014101892137072) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144046262452601006) (lf 972870984980430890) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 647185) (lf 15704342539) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 15435874362) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 909801898499457032) (lf 1744981) (lf 1744981)) (lf 1007675)) (node (node (lf 1243039678052057092) (lf 1053968765970890854) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855784546461073558) (lf 8633995060882726027318) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195679) (lf 7453178241490100633620) (lf 123710025195679) (lf 123710025195679)) (lf 3227941)) (node (node (lf 6375858207) (lf 1116985074618040360) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 981901273039814740) (lf 14295867589) (lf 14295867589)) (node (lf 56631493189671) (lf 8191264180520473935898) (lf 56631493189671) (lf 56631493189671)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 123154631229468) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 954863182198259756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 909811795379175450) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 8191327250706466537534) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 100064886964278) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 7969660049559096819724) (lf 65427317907527) (lf 65427317907527)) (lf 3252619)) (node (node (lf 10805764245) (lf 5771722780) (lf 10805764245) (lf 10805764245)) (node (lf 11585104751532957909018) (lf 8486529194683838267446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 5903651740395191353366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569)) (node (node (lf 10625756950164884652048) (lf 7822239234749645635624) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736550504384708614) (lf 1080983764853276758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 6494001601647080685604) (lf 62129454243881) (lf 62129454243881)) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 1105964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 131948912230444) (lf 7046766629) (lf 7046766629)) (node (lf 12396644407632502292496) (lf 630578721601978376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 958565)) (node (node (lf 10805715085) (lf 1053954472319729740) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 123159932829786) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885013) (lf 7010483400919983849484) (lf 16711885013) (lf 16711885013)) (lf 3260685)) (node (node (lf 1269787) (lf 954863182198259740) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 136347495612474) (lf 1564833) (lf 1564833)) (node (lf 6913024067) (lf 747680008495218710) (lf 6913024067) (lf 6913024067)) (lf 3162431)) (node (node (lf 3422904355) (lf 9150503887250951602216) (lf 3422904355) (lf 3422904355)) (node (lf 14564335753) (lf 8412724223781565628506) (lf 14564335753) (lf 14564335753)) (node (lf 15772442795) (lf 909817291662245924) (lf 15772442795) (lf 15772442795)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 9371954888128416448552) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114734799) (lf 999890383721447462) (lf 17114734799) (lf 17114734799))) (node (node (lf 1155085) (lf 14630838362) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 125356540198966) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 747672311913824264) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 14161191059) (lf 1080983766665396314) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 136354877866086) (lf 3691307031) (lf 3691307031)) (node (lf 999919527894007962) (lf 7969903243938975268876) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)) (node (node (lf 1279039888305635348) (lf 1144050653250650140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 8486529206778466173004) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 7674566195271317061658) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 13690830892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 666609718516678668) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 7453376415266868084784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 647215) (lf 16107044875) (lf 647215) (lf 647215)) (node (lf 11068532859376786292772) (lf 17046683706) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 5534689831825006821388) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1720444884832141406)) (node (node (lf 1237015) (lf 11274616860) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8486457137089800208438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140202699612319) (lf 6272613642368306118676) (lf 140202699612319) (lf 140202699612319)) (lf 3260711)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 1080980466318360660) (lf 14295801989) (lf 14295801989)) (node (lf 15504007367) (lf 7453223284083444187168) (lf 15504007367) (lf 15504007367)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 139647305891868) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 954875276826345516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712335) (lf 909820591472197674) (lf 1712335) (lf 1712335)) (node (lf 811091) (lf 8191291228506517274698) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1053942377691824182) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 6272568601973985820684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 14563942551) (lf 13690830876) (lf 14563942551) (lf 14563942551)) (node (lf 11732412989545260630046) (lf 9371972910223507357750) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179345) (lf 7453178242589612261398) (lf 123710025179345) (lf 123710025179345)) (lf 3326257)) (node (node (lf 15100813471) (lf 8633895973994342301736) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 1117015860944044118) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 747687705076613156) (lf 66527500738601) (lf 66527500738601)) (lf 3514795))) (node (node (node (lf 1188972292932182022) (lf 116557561364524) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57727649128457) (lf 1053967664244621356) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448525) (lf 666607518621007880) (lf 14027448525) (lf 14027448525)) (lf 8121147495)) (node (node (lf 11879456905) (lf 1008922874092453972) (lf 11879456905) (lf 11879456905)) (node (lf 132503030800529) (lf 131956025983066) (lf 132503030800529) (lf 132503030800529)) (node (lf 1843417) (lf 720652913172807692) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 32437673615379) (lf 1144014369366392860) (lf 32437673615379) (lf 32437673615379)) (node (lf 1597507) (lf 1117015860944044090) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 765694407004733462) (lf 15504023779) (lf 15504023779)) (lf 3309887)) (node (node (lf 12013838499) (lf 9371900844932887904296) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 9150612001129799385178) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742821) (lf 7453277330577507614758) (lf 7315742821) (lf 7315742821)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1116985074618384424) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 8855464099248444571744) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194605) (lf 8191210143922015158310) (lf 7584194605) (lf 7584194605))) (node (node (lf 11342585993) (lf 12214919222) (lf 11342585993) (lf 11342585993)) (node (lf 97318121808009) (lf 1144040757645852716) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101206733) (lf 693629116385280008) (lf 15101206733) (lf 15101206733)) (lf 8523800631)) (node (node (lf 7674638256168252833928) (lf 1144030862913814612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405347) (lf 128657893703776) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 7453232280287582666764) (lf 50033349713947) (lf 50033349713947)) (lf 3195157)) (node (node (lf 85232590957989897410068490) (lf 1008922871206674460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97322144410151951708749891) (lf 1144039658134208570) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 855766399552307222) (lf 15504007363) (lf 15504007363)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 9371972902526925963304) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 9371999958209550696550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114685647) (lf 7453367404769078444074) (lf 17114685647) (lf 17114685647))) (node (node (lf 79174300680324) (lf 15301640203) (lf 79174300680324) (lf 79174300680324)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (node (lf 5839151123) (lf 855758702970912776) (lf 5839151123) (lf 5839151123)) (lf 16712122584)) (node (node (lf 14161240211) (lf 1080987065200279648) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 136355548954736) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001999) (lf 999876090070286348) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 4228128799) (lf 92364748455976) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 8855473095452583051340) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369781412) (lf 8191102050933888303130) (lf 15369781412) (lf 15369781412)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 100064886702087) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 15301640236) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968211596) (lf 936825696562053132) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577312604388730732592) (lf 7453367415764194721854) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 6272559594774731063308) (lf 117112082825364) (lf 117112082825364)) (lf 140204310257855)) (node (node (lf 10256777044239291965446) (lf 1008898681950502940) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 20938948662) (lf 1035927976699150390) (lf 20938948662) (lf 20938948662)) (node (lf 1144037465621381278) (lf 7453223277486374420500) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244331)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7674701306558673305632) (lf 15503777959) (lf 15503777959)) (lf 3391835))) (node (node (node (lf 319495) (lf 11275427880) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 1117004865827602476) (lf 2751782921) (lf 2751782921)) (node (lf 1695943) (lf 999913474338046032) (lf 1695943) (lf 1695943)) (lf 2023635)) (node (node (lf 2214731785) (lf 123154631229498) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 15033172054) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 7010456379322219577356) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 14563942537) (lf 15301640220) (lf 14563942537) (lf 14563942537)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 123709957996704) (lf 7010501420816051503126) (lf 123709957996704) (lf 123709957996704)) (lf 3309881)) (node (node (lf 15100813457) (lf 1053934678895444008) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 1080990361923141718) (lf 13356277897) (lf 13356277897)) (node (lf 59930564976683) (lf 765702103586127908) (lf 59930564976683) (lf 59930564976683)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 8486484150990983086120) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291179273090748661770) (lf 9150666047623862812768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175161575) (lf 8191246172719034187814) (lf 16175161575) (lf 16175161575))) (node (node (lf 221195) (lf 475147) (lf 221195) (lf 221195)) (node (lf 96768366002312) (lf 1117024657037197356) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709085556881) (lf 6493992579054663139336) (lf 123709085556881) (lf 123709085556881)) (lf 17114800375)) (node (node (lf 3422724115) (lf 128652189450326) (lf 3422724115) (lf 3422724115)) (node (lf 100067571941522) (lf 126459138850916) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245066955) (lf 765688909446594572) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 119857371897994) (lf 136347495612444) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 8634031101774372962380) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8191264178321450680342) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8855491090059883266088) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 9150666053121420951658) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262452797646) (lf 8191264189316566958122) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 139275) (lf 15436177510) (lf 139275) (lf 139275)) (node (lf 128654337392778) (lf 14630469690) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 46731190509573) (lf 1053967666459263076) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 1026920777309962294) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424395685918) (lf 6125012668180596998164) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293473)) (node (node (lf 6375596059) (lf 1035920280117411880) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 9371999943915899535436) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7453340374375221149722) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 1138716) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 16643981356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6376005711) (lf 765696606900404250) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 909831585313407038) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 17046790270) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 136353133035596) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 12282224791) (lf 1116985074618007580) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 9150566945342316298294) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 7453340371076686266388) (lf 53332690018337) (lf 53332690018337)) (lf 3457325)) (node (node (lf 53328528793629) (lf 139649252048936) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687948871) (lf 9371972926716181774420) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 8191264183819008819232) (lf 66527500755045) (lf 66527500755045)) (lf 3539291))) (node (node (node (lf 1368199) (lf 1035920282600914984) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1053958868151468076) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 5682227753418909384712) (lf 62128917192783) (lf 62128917192783)) (lf 1728691)) (node (node (lf 5436088337) (lf 981896878281670732) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 16107044950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549304248956297302) (lf 8191048000041778364428) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326217)) (node (node (lf 118757323341960) (lf 16643981340) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200551833759) (lf 1117009263874179130) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 7453232285785140805654) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 2886000675) (lf 8412634124301227360296) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 1117024657037197398) (lf 14564335813) (lf 14564335813)) (node (lf 13355992207901063725098) (lf 855774096133701668) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3473779) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 8634085125178692206632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 8855473108646722584676) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114734823) (lf 909818391173873702) (lf 17114734823) (lf 17114734823))) (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 32438613270563) (lf 12214517814) (lf 32438613270563) (lf 32438613270563)) (node (lf 16174948497) (lf 7010510420318724866056) (lf 16174948497) (lf 16174948497)) (lf 17114783927)) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 10134659219) (lf 10134659219)) (node (lf 3691405335) (lf 139653278580836) (lf 3691405335) (lf 3691405335)) (node (lf 122060489244826) (lf 7453340366678639755276) (lf 122060489244826) (lf 122060489244826)) (lf 3162395)) (node (node (lf 18143888236557) (lf 1080989262411497500) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971973) (lf 6272613645666841002010) (lf 59930430971973) (lf 59930430971973)) (lf 3162443))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9372062974519473537064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 909801899371872264) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144046262184165550) (lf 7453340386469849055280) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 385035) (lf 15704612970) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 15704342586) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 8191327221019652587528) (lf 48933972254741) (lf 48933972254741)) (lf 1007725)) (node (node (lf 14295408787) (lf 1080992562758418538) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161190) (lf 8855355989767643299894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140202833862863) (lf 7674539170375017906196) (lf 140202833862863) (lf 140202833862863)) (lf 3162407)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 1008922871206690900) (lf 15369609413) (lf 15369609413)) (node (lf 65427854647335) (lf 909811794104107034) (lf 65427854647335) (lf 65427854647335)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 128649974218759) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 1026920777309929516) (lf 1384489) (lf 1384489)) (node (lf 14027448523) (lf 936833392740794394) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 972881980096708670) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 981884783653765174) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 10134659209) (lf 123151745122332) (lf 10134659209) (lf 10134659209)) (node (lf 11585104749883086422042) (lf 8634103147273783115830) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315872) (lf 6051225692985136201750) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337)) (node (node (lf 1297089471455674384) (lf 819747496929968168) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736550504854511622) (lf 1117012562409111638) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500754985) (lf 7010510435711887654948) (lf 66527500754985) (lf 66527500754985)) (lf 3408225))) (node (node (node (lf 1188959098322862084) (lf 360459) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727112224777) (lf 1026943867054456876) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540220432) (lf 5682263782215928414216) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 958549)) (node (node (lf 11879456909) (lf 1080976070084001868) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 125358956118106) (lf 16174686383) (lf 16174686383)) (node (lf 1777877) (lf 7453205258689818394636) (lf 1777877) (lf 1777877)) (lf 3293453)) (node (node (lf 32437673631771) (lf 100061329932316) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819243169) (lf 1117012562409111610) (lf 12819243169) (lf 12819243169)) (node (lf 6913024035) (lf 7010528442413815775254) (lf 6913024035) (lf 6913024035)) (lf 3211583)) (node (node (lf 87650737709102135901454371) (lf 954855485751328808) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118761216065732) (lf 8855446081551400173658) (lf 118761216065732) (lf 118761216065732)) (node (lf 15772246187) (lf 972867686445547556) (lf 15772246187) (lf 15772246187)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 92370051022980) (lf 8486529186987256873000) (lf 92370051022980) (lf 92370051022980)) (node (lf 8043708269824413548682) (lf 9371999957110039068772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114734767) (lf 7453277332776530870314) (lf 17114734767) (lf 17114734767))) (node (node (lf 42334217805837) (lf 14630871130) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 126456051843126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 7453250292487068925960) (lf 5839167571) (lf 5839167571)) (lf 8121147497)) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 7986405415) (lf 139653412798566) (lf 7986405415) (lf 7986405415)) (node (lf 1826911) (lf 8191264172823892541452) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 1279038238836817932) (lf 11274649640) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412128323) (lf 8634103159368411021388) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 7969714100451206758426) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707747) (lf 14227767340) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260804) (lf 666609718919331852) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129454063665) (lf 7674755358550294872112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723245044590002182) (lf 16107266160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786292748) (lf 116561923440716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884832141374)) (node (node (lf 47832446984211) (lf 819747494782369820) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 8855392018564662329398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621479630) (lf 7010483405318030360596) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309863)) (node (node (lf 10671579287) (lf 11274993704) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 1117009263874195540) (lf 15369543813) (lf 15369543813)) (node (lf 15504007335) (lf 7453232291282698944544) (lf 15504007335) (lf 15504007335)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 92368305225768) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1008918473160097836) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 909823889604427824) (lf 13893198023) (lf 13893198023)) (lf 811059)) (node (node (lf 1140957193) (lf 1116992772475125814) (lf 1140957193) (lf 1140957193)) (node (lf 1433771) (lf 131955623329876) (lf 1433771) (lf 1433771)) (node (lf 103367511405016791359471638) (lf 7453160222693544607756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3350935)) (node (node (lf 14563860617) (lf 14227767324) (lf 14563860617) (lf 14563860617)) (node (lf 11732696719070564040734) (lf 9150620988537844842550) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025179297) (lf 8191048005539336503318) (lf 123710025179297) (lf 123710025179297)) (lf 3277107)) (node (node (lf 15100813471) (lf 9150404808059149271080) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 1035953265466703958) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 7010528450110397169700) (lf 66528037642281) (lf 66528037642281)) (lf 3375461))) (node (node (node (lf 1122437) (lf 125353654517804) (lf 1122437) (lf 1122437)) (node (lf 7046766601) (lf 1080989262411497516) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (lf 8121147479)) (node (node (lf 14026940553) (lf 1026937272601968724) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 136354072559706) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 7453223273088327909388) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 50031738740763) (lf 116553870163996) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1035953265466703930) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7453277321781414592534) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 15235063971) (lf 981877083784003624) (lf 15235063971) (lf 15235063971)) (node (lf 118761216065672) (lf 9371999951612480929882) (lf 118761216065672) (lf 118761216065672)) (node (lf 7315742797) (lf 792724800862027814) (lf 7315742797) (lf 7315742797)) (lf 3391851))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1144006672785260584) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 9371972933313251541088) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315693645) (lf 855775195645329446) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384585) (lf 12214255627) (lf 1384585) (lf 1384585)) (node (lf 792726454291169416) (lf 1080992560946429996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948557) (lf 7453205256490795139080) (lf 16174948557) (lf 16174948557)) (lf 7986798679)) (node (node (lf 1204243) (lf 119855827861590) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 131956428636256) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12765696389844703002698) (lf 7305676342096147333132) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227925)) (node (node (lf 120407194820755) (lf 1117009263874179100) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1117021358502264890) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7453376400973216923670) (lf 15504007331) (lf 15504007331)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 125355601207428) (lf 8855473075661373751336) (lf 125355601207428) (lf 125355601207428)) (node (lf 1679437) (lf 9150666050922397696102) (lf 1679437) (lf 1679437)) (node (lf 17114685615) (lf 8191246174918057443370) (lf 17114685615) (lf 17114685615))) (node (node (lf 918813498284261508) (lf 15301959780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95668988559498) (lf 13690830906) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698586323) (lf 7453367386077380771848) (lf 14698586323) (lf 14698586323)) (lf 2040054)) (node (node (lf 7748434236364146507923) (lf 1117015862219309152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 5682272796012252938260) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 6375612447) (lf 981877083783659560) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565911115702276) (lf 9150621000632472748108) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 125909249589412) (lf 7010528444612839030810) (lf 125909249589412) (lf 125909249589412)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 92361661317127) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427555) (lf 15435874348) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 972854493581082636) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 7453376422963449479230) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 126457528238156) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 6493920523659648335884) (lf 118761551593620) (lf 118761551593620)) (lf 17114587327)) (node (node (lf 84023517546408279781031942) (lf 1026913080728420380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171531867439144) (lf 1080963973643943990) (lf 171531867439144) (lf 171531867439144)) (node (lf 1144036915530023070) (lf 7453232284685629177876) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260715)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7969849211738563002400) (lf 135805189808295) (lf 135805189808295)) (lf 3440987))) (node (node (node (lf 581639) (lf 92368305340456) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 1144026463994478636) (lf 7046766631) (lf 7046766631)) (node (lf 1827023) (lf 999917872787210328) (lf 1827023) (lf 1827023)) (lf 2023603)) (node (node (lf 3288473609) (lf 128652189450298) (lf 3288473609) (lf 3288473609)) (node (lf 62125695688749) (lf 15301640278) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 7453178237092054122508) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 87970997764232) (lf 15435874332) (lf 87970997764232) (lf 87970997764232)) (node (lf 17114325167) (lf 1026932871938015290) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 7453223278585886048278) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359035)) (node (node (lf 1335331) (lf 1116985074618155048) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 1117019159478976598) (lf 14564335815) (lf 14564335815)) (node (lf 58830516477995) (lf 7969786163542802956324) (lf 58830516477995) (lf 58830516477995)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 9150566937645734903848) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 9372026976508780085344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114734827) (lf 7674755353052736733222) (lf 17114734827) (lf 17114734827))) (node (node (lf 352267) (lf 1138746) (lf 352267) (lf 352267)) (node (lf 96768365985928) (lf 12214288438) (lf 96768365985928) (lf 96768365985928)) (node (lf 132505178579089) (lf 7453223270889304653832) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791)) (node (node (lf 1812127763) (lf 136348770959446) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7453277316283856453644) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 119857170497674) (lf 1026943867054456860) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 59930430972003) (lf 909809595080851478) (lf 59930430972003) (lf 59930430972003)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 9150638995239772962856) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 9372026982006338224234) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262452797614) (lf 909820590197129258) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 253969) (lf 15704342535) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 15033172026) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7969903241739952013320) (lf 14698569875) (lf 14698569875)) (lf 1007723)) (node (node (lf 1243008891726479364) (lf 1080989264223535204) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 1053942375476838454) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 6272586620770541846548) (lf 123710025195727) (lf 123710025195727)) (lf 3522851)) (node (node (lf 4228112407) (lf 1053934678895329320) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273482311) (lf 7674755346455666966554) (lf 57731273482311) (lf 57731273482311)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 17046683692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214727) (lf 792718204664676378) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 7969930293024530235454) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 918834388870463542) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 139651667968076) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 7453151215494289850380) (lf 52232641470535) (lf 52232641470535)) (lf 3195139)) (node (node (lf 100615985488019) (lf 360476) (lf 100615985488019) (lf 100615985488019)) (node (lf 32439015923739) (lf 8412724203990356328502) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 7674755343157132083220) (lf 53332689952801) (lf 53332689952801)) (lf 3522861)) (node (node (lf 53328528777233) (lf 819747495050919976) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027664488512300269574) (lf 9150639019429028773972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 909815092638990368) (lf 57731273498665) (lf 57731273498665)) (lf 3277151))) (node (node (node (lf 1630343) (lf 1053934681110429736) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 1117009263874179116) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192781) (lf 5903588682303826657288) (lf 62128917192781) (lf 62128917192781)) (lf 135255098540210)) (node (node (lf 5436219409) (lf 1026932874555457612) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 16643981398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272277) (lf 6125039685380314759180) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 118757994446984) (lf 17046683676) (lf 118757994446984) (lf 118757994446984)) (node (lf 1144019320927797406) (lf 125351037157434) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181475939) (lf 7969741119849947774998) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 3422871587) (lf 8486421100596199784488) (lf 3422871587) (lf 3422871587)) (node (lf 14027366537) (lf 1144046255204073558) (lf 14027366537) (lf 14027366537)) (node (lf 109412288167125515646877738) (lf 891802893152731172) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 8855446054063609479208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314784459) (lf 9150621013826612281444) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175128783) (lf 8191327237512327004198) (lf 16175128783) (lf 16175128783))) (node (node (lf 1400971) (lf 1106006) (lf 1400971) (lf 1400971)) (node (lf 58826892337187) (lf 119858981978166) (lf 58826892337187) (lf 58826892337187)) (node (lf 132506252353681) (lf 7453232278088559411208) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943)) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 128658296356966) (lf 4228309031) (lf 4228309031)) (node (lf 122060489179290) (lf 7453376395475658784780) (lf 122060489179290) (lf 122060489179290)) (lf 3195163)) (node (node (lf 15944730714125) (lf 1117018059967332380) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 7010483408616565243930) (lf 57731139018789) (lf 57731139018789)) (lf 3195211))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 12214255660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531337228) (lf 909801899774525448) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144042963649282222) (lf 855780693203468336) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 385055) (lf 16107044871) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 16107044922) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 972852293282758664) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 208915397509228)) (node (node (lf 14295408773) (lf 1144042957541720170) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161174) (lf 954863182332723254) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140202833862815) (lf 7969687075554907602964) (lf 140202833862815) (lf 140202833862815)) (lf 3211559)) (node (node (lf 10805829783) (lf 11274764328) (lf 10805829783) (lf 10805829783)) (node (lf 13758931077) (lf 1026937269984608340) (lf 13758931077) (lf 13758931077)) (node (lf 13208400238713586335814) (lf 8191327230915257237530) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 128652189450268) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 1053942375476805676) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 999883787524096026) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 8191327254005001420868) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 1695919) (lf 1695919)) (node (lf 1450159) (lf 125358553464916) (lf 1450159) (lf 1450159)) (node (lf 65426780905495) (lf 666609717644263436) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 14563860629) (lf 12214255644) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 8855464076158700388406) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 6125012669280108625942) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260721)) (node (node (lf 1297089471455658000) (lf 8264961092519480180776) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821735768159698950) (lf 1026943867054456918) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7453232293481722200100) (lf 66528037642341) (lf 66528037642341)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 1138732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670217) (lf 1053965465221333036) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078771728) (lf 5903624711100845686792) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023543)) (node (node (lf 14026940557) (lf 116557561380948) (lf 14026940557) (lf 14026940557)) (node (lf 11879653521) (lf 126458467762266) (lf 11879653521) (lf 11879653521)) (node (lf 16711885013) (lf 7674566187574735667212) (lf 16711885013) (lf 16711885013)) (lf 3162383)) (node (node (lf 32437539397651) (lf 1026920777309929500) (lf 32437539397651) (lf 32437539397651)) (node (lf 1450145) (lf 1144034160575987770) (lf 1450145) (lf 1450145)) (node (lf 7181459523) (lf 7453250300183650320406) (lf 7181459523) (lf 7181459523)) (lf 3244351)) (node (node (lf 11208532131) (lf 8265096200508301541416) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 9150593986731289870426) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 129207784521898) (lf 7010528451209908797478) (lf 129207784521898) (lf 129207784521898)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 125355601207458) (lf 8634103139577201721384) (lf 125355601207458) (lf 125355601207458)) (node (lf 8634004080183119200394) (lf 9150666049822886068324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114685671) (lf 7969786166841337839658) (lf 17114685671) (lf 17114685671))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 128655075131446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (lf 8121147481)) (node (node (lf 12013723795) (lf 1144034161448697946) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 131957099724906) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 909804097522712588) (lf 53332690034775) (lf 53332690034775)) (lf 3440925)) (node (node (lf 1302559) (lf 819747494782402600) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 8855464088253328293964) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304034852) (lf 7453223280784909303834) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774371) (lf 704556) (lf 127004935774371) (lf 127004935774371)) (node (lf 936861435992506508) (lf 747674511809495052) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792527921232) (lf 7969903263730184568880) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187979) (lf 16643981319) (lf 1187979) (lf 1187979)) (node (lf 11068532857727317475340) (lf 13690912844) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708356) (lf 5903624713299868942348) (lf 118761551708356) (lf 118761551708356)) (lf 14093884496544902398014)) (node (node (lf 10256632915856606773254) (lf 92362869375004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120623145) (lf 9150539923744552026166) (lf 8120623145) (lf 8120623145)) (node (lf 1008928926708908190) (lf 7453205263087864905748) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326247)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8265123246295321624660) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 7453250305681208459296) (lf 127008828350631) (lf 127008828350631)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 11274616839) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670247) (lf 1026932871938015276) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 909823890007081008) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 2214731789) (lf 1144014370239397942) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215052822) (lf 5903651734897633214476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3482023)) (node (node (lf 10805747849) (lf 704540) (lf 10805747849) (lf 10805747849)) (node (lf 96114251522628260181950494) (lf 9371981917422762115126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025113761) (lf 6272613643467817746454) (lf 123710025113761) (lf 123710025113761)) (lf 3178809)) (node (node (lf 1319057) (lf 92364748570664) (lf 1319057) (lf 1319057)) (node (lf 1035941177349128326) (lf 1080989262411497558) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 7305676355290286866468) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391845))) (node (node (node (lf 11342520453) (lf 128652189450284) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824421) (lf 1117018059967332396) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595533) (lf 675614717875765256) (lf 132505178595533) (lf 132505178595533)) (lf 8121147447)) (node (node (lf 11879587985) (lf 1053958870366240852) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 139652607492186) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2040025) (lf 7969732107153134878732) (lf 2040025) (lf 2040025)) (lf 3293455)) (node (node (lf 85231410240267290920763402) (lf 5771837468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1053967664244621370) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 792716004769005590) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 11476983971) (lf 1008898681950879784) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 9372026973210245202010) (lf 118761216049288) (lf 118761216049288)) (node (lf 7315742765) (lf 7305766428382346068006) (lf 7315742765) (lf 7315742765)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 8265123222106065813544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 8855473106447699329120) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 7453367402570055188518) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 12214951990) (lf 1138699) (lf 1138699)) (node (lf 96768366002340) (lf 1117021358502264876) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027432081) (lf 720650714149552136) (lf 14027432081) (lf 14027432081)) (lf 7986798647)) (node (node (lf 1543675923) (lf 119856096297046) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002650) (lf 7453250294686092181516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162391)) (node (node (lf 86871821664394) (lf 123151745466396) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 1117024657037197370) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 8191246163922941165590) (lf 15772442819) (lf 15772442819)) (lf 3162439))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 9150620980841263448104) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 9372026979807314968678) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114652879) (lf 7674755355251759988778) (lf 17114652879) (lf 17114652879))) (node (node (lf 112159850864778) (lf 15436144742) (lf 112159850864778) (lf 112159850864778)) (node (lf 1053937981793255562) (lf 14227767354) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916739) (lf 7453376393276635529224) (lf 14295916739) (lf 14295916739)) (lf 16712122584)) (node (node (lf 1220629) (lf 1144037459715145824) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 6272568606372032331796) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 2080595991) (lf 1008898681950535720) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 8855491109851092566092) (lf 14295802051) (lf 14295802051)) (node (lf 125909249589412) (lf 7453250302382673575962) (lf 125909249589412) (lf 125909249589412)) (lf 3293521))) (node (node (node (lf 4630814725) (lf 92368305192988) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 15704342572) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 76974069186572) (lf 5436465227) (lf 5436465227)) (node (lf 16174940336) (lf 7674755366246876266558) (lf 16174940336) (lf 16174940336))) (node (node (lf 1302667) (lf 17046757502) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 128656551526476) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (lf 140204243140798)) (node (node (lf 10671546515) (lf 1035920280117379100) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1116992771199778870) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 7453250299084138692628) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151012419) (lf 8486529211176512684116) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108012517094375590) (lf 8191210140623480274976) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473755))) (node (node (node (lf 1122439) (lf 918826692289069096) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 116554004594732) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 118755511042136) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 5435957257) (lf 131950724382778) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 15435874390) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 7674539165976971395084) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 972865490509791368) (lf 15704342556) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 17114325151) (lf 1080976068271767610) (lf 17114325151) (lf 17114325151)) (node (lf 123709555343520) (lf 738672809240461334) (lf 123709555343520) (lf 123709555343520)) (lf 3391803)) (node (node (lf 2617548835) (lf 7822338313941447966760) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 1144040757645852758) (lf 14027382921) (lf 14027382921)) (node (lf 13355992207901063921738) (lf 792723701350400036) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 8412724196293774934056) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416455883) (lf 9372063005305799114848) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175161551) (lf 7969903258232626429990) (lf 16175161551) (lf 16175161551))) (node (node (lf 614411) (lf 13691347020) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 738665112659066888) (lf 16175079633) (lf 16175079633)) (lf 16712130743)) (node (node (lf 3422740499) (lf 139647037456470) (lf 3422740499) (lf 3422740499)) (node (lf 4228309043) (lf 131956697071716) (lf 4228309043) (lf 4228309043)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 981871590588432522) (lf 1117015860944044060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 9371900864724097204300) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 8191327228716233981974) (lf 57731139264581) (lf 57731139264581)) (lf 3293511))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 9371999924124690235432) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 9372063010803357253738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992568866095278) (lf 8191327239711350259754) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 385041) (lf 15704580202) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 15301640250) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 8191264170624869285896) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007707)) (node (node (lf 10182981046450943836164) (lf 1117018061242564708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 8412634131997808754742) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862875) (lf 7010456383720266088468) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)) (node (node (lf 6375596055) (lf 1080956277062205480) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 9372062994310682837068) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 7969903251635556663322) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 9328836636) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447494) (lf 918834384642424876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6375989323) (lf 909811794976522266) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 8191291221909447508030) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 954863185889493046) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 14227783764) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 7674512144379207122956) (lf 47834326425623) (lf 47834326425623)) (lf 3219847)) (node (node (lf 819742003734659206) (lf 100059182366748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287299617) (lf 972858890352525332) (lf 53332287299617) (lf 53332287299617)) (lf 3178801)) (node (node (lf 1297054836638056464) (lf 7527091329569755938856) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12027736546106338197510) (lf 9371999948313946046548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 6272640672762163413028) (lf 66528037642343) (lf 66528037642343)) (lf 3318163))) (node (node (node (lf 1122313) (lf 360455) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 123151745466412) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192721) (lf 7453115184498247565320) (lf 62128917192721) (lf 62128917192721)) (lf 991349)) (node (node (lf 9731940489) (lf 1035940073810214988) (lf 9731940489) (lf 9731940489)) (node (lf 11879702697) (lf 17046683734) (lf 11879702697) (lf 11879702697)) (node (lf 15101272277) (lf 6272613637970259607564) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 118757994430600) (lf 918834384642424860) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564849) (lf 131948912230458) (lf 1564849) (lf 1564849)) (node (lf 7181492323) (lf 8191102048734865047574) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 6644097059) (lf 8633995053186144632872) (lf 6644097059) (lf 6644097059)) (node (lf 14564237449) (lf 1144050653250650198) (lf 14564237449) (lf 14564237449)) (node (lf 15772442827) (lf 8191264186018032074788) (lf 15772442827) (lf 15772442827)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 125905424130211) (lf 9150593959243499175976) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314800843) (lf 9371981942711529554020) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175128751) (lf 972868785957175334) (lf 16175128751) (lf 16175128751))) (node (node (lf 1663115) (lf 1138774) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 123157516910646) (lf 58827831877675) (lf 58827831877675)) (node (lf 8855446076609906966672) (lf 7674593206973476683784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1144050661371723958)) (node (node (lf 12013707411) (lf 1053962168901124186) (lf 12013707411) (lf 12013707411)) (node (lf 4228309015) (lf 131956831289446) (lf 4228309015) (lf 4228309015)) (node (lf 120410617757850) (lf 7674755338759085572108) (lf 120410617757850) (lf 120410617757850)) (lf 3244315)) (node (node (lf 18143888187405) (lf 1117019159478976540) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8634085144969901506636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 7453205266386399789082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 475180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 999873891919446024) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7453367408067613327408) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (node (lf 59926672416781) (lf 16643981370) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486623764) (lf 999873891047030792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089087)) (node (node (lf 116558232961156) (lf 92361929850908) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986125593821334) (lf 8412670160794827784246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202699612367) (lf 6125039689778361270292) (lf 140202699612367) (lf 140202699612367)) (lf 3227943)) (node (node (lf 12819112095) (lf 112161460944936) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 1035944469373567060) (lf 15369674949) (lf 15369674949)) (node (lf 13208400238713586335782) (lf 972862188887408666) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 131950724382748) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 1080963973643681836) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 909820591069544490) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 7969930299621600002122) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 5682272791614206427148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163)) (node (node (lf 10805764233) (lf 475164) (lf 10805764233) (lf 10805764233)) (node (lf 69823216705591) (lf 9150611981338590085174) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 6493947550754970746902) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309873)) (node (node (lf 1319071) (lf 8486322021404397453352) (lf 1319071) (lf 1319071)) (node (lf 13893165251) (lf 1080987063388209238) (lf 13893165251) (lf 13893165251)) (node (lf 62129454227497) (lf 8191102056431446442020) (lf 62129454227497) (lf 62129454227497)) (lf 3490145))) (node (node (node (lf 1188972292462395396) (lf 100064886702124) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7046832169) (lf 1035953265466703916) (lf 7046832169) (lf 7046832169)) (node (lf 12396716473473078755344) (lf 7453151213295266594824) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 8523817079)) (node (node (lf 10805715081) (lf 981901276328181844) (lf 10805715081) (lf 10805715081)) (node (lf 16174686377) (lf 128657491050586) (lf 16174686377) (lf 16174686377)) (node (lf 16711950553) (lf 7969714092754625363980) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 50031738724379) (lf 1053942375476805660) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752126112) (lf 1026943867054456890) (lf 12752126112) (lf 12752126112)) (node (lf 7181459491) (lf 7969759134248457289750) (lf 7181459491) (lf 7181459491)) (lf 3277119)) (node (node (lf 11476967587) (lf 9150539916047970631720) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 8486529214475047567450) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584194667) (lf 7453250308979743342630) (lf 7584194667) (lf 7584194667)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 8855464068462118993960) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478226456714) (lf 9372026978707803340900) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772475599) (lf 792726999885283370) (lf 15772475599) (lf 15772475599))) (node (node (lf 81000833945388945089052676) (lf 15033524320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 131953610063926) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933443) (lf 792708308187611144) (lf 5704933443) (lf 5704933443)) (lf 8121032793)) (node (node (lf 14161207443) (lf 1026943869671735392) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 8191327223218675843084) (lf 53332690034767) (lf 53332690034767)) (lf 3490077)) (node (node (lf 2214846491) (lf 92362869407784) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 6272640667264605274138) (lf 125909316706469) (lf 125909316706469)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 14630469676) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 882782501033508876) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792527921200) (lf 909823888732012592) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786243596) (lf 119860458373196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551708308) (lf 6051198665889813790732) (lf 118761551708308) (lf 118761551708308)) (lf 17114783967)) (node (node (lf 10256777031044682629126) (lf 918826688060915740) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20938407976) (lf 9371900852629469298742) (lf 20938407976) (lf 20938407976)) (node (lf 1144037465621479582) (lf 7674566191972782178324) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162411)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 8412697198885266473044) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 7453277327278972731424) (lf 16577781959) (lf 16577781959)) (lf 3342681))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1053954470104891436) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 909831586185822270) (lf 1695947) (lf 1695947)) (lf 111830139851395718072385586)) (node (node (lf 3288473613) (lf 116557561364538) (lf 3288473613) (lf 3288473613)) (node (lf 1433767) (lf 139652204838996) (lf 1433767) (lf 1433767)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 14563942549) (lf 14630469660) (lf 14563942549) (lf 14563942549)) (node (lf 12819292335) (lf 9371999931821271629878) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 7453205264187376533526) (lf 123709958062288) (lf 123709958062288)) (lf 3211577)) (node (node (lf 15100813457) (lf 1008898681950650408) (lf 15100813457) (lf 15100813457)) (node (lf 14027382981) (lf 1117018059967332438) (lf 14027382981) (lf 14027382981)) (node (lf 13282196222757368004648) (lf 7453250307880231714852) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424613))) (node (node (node (lf 11342585993) (lf 131950724382764) (lf 11342585993) (lf 11342585993)) (node (lf 92919941079177) (lf 1144039658134208556) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206735) (lf 5903651732698609958920) (lf 15101206735) (lf 15101206735)) (lf 8523800679)) (node (node (lf 14027071633) (lf 1080980468130512980) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 738667311682322444) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 85232590831888008332066826) (lf 123151745237020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644342851) (lf 1080989262411497530) (lf 6644342851) (lf 6644342851)) (node (lf 15369789603) (lf 7453340372176197894166) (lf 15369789603) (lf 15369789603)) (lf 3457347)) (node (node (lf 12013854883) (lf 1026913080728797224) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7453340380972290916390) (lf 7584194661) (lf 7584194661)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p32341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c05d805f0dea1be441288170dc21c2c038813d04a60c341254fcf811a3c327e6c7870dc13f2e7ba81d29f93017c1318071000a08c278fcf1f01753c861648ee48f131e243cac8270f29107e04b841e80eb017c05d86f5104a1b8403a80051dcd1e2e05d8f21027d01ce05d86f50df2209440b86e10f1601cc00383cc9f8f0ca41b64423812e108a7e2c06b05a2035a03cc0791e9a074a7dcc1a901163ee27e1c54708e13f0618a8ee49f7f151c23a4fbd88ae15127ddc31f1ded3ee6086831f1e193ede150800f02f93ed624380d69f6701d47d8c6e50e851b46072844d0da13cc6223805f1e613ebe02f83ce9f2b1c544138f949f5b017c00380728dff1bfc05d4fab8a8e074a7d4c05f027d3e9e2a68e849f4b1b943d146d184f2017c36846db89a6114436d83d29f471bd405d4fa180be01e2773cee70465203e416880f0cbd3e7e02f8259007201c27cec34b06b13e6e37287529dbf3b7c03c4f9981c6097c1628ef69f2f017c0394f958e4a073a7c9c05f007601ca7c8c54d08e93bde02f8f2b0f9e1cec118800f000a3bda795c05f0dd21c3c7954f1f9e3e08da3bbc8010eed3bf677e81d29f1f04340d3808d06960c7c0be8f7d0e2f3c8c38b4f07802a02ec78386cc9f1b1f3c3a34f8b85aa18d27c4c1a901163e223c2c8170f091e463bd87909f130d640be87791f0f1f3c38d4f8583ee086a37bc6f701753a1605d84751d0a1bd27c1cf4d039d3e0602b8f7f83ea086a7bec10d02790a6e1a5829a9ef7128428e85069db301ac76c4f79811a0a6a7bbc83b0ecf20b43b34f759e461c9a7b9c8010e893dc614e8f6f813a3db63a387cf0de53dae04880f31e7d3da6168824a9ecf1ad440d882d10551b7e36f87b29db30b4476c4f6590761f0e41687c29ec73c8c3a1481d903e20727b0c6fd01751eee3dd87d910811eb641687ac9ebf090419946bd8d02149435e4f5d86020d5c1a84f5b81e23b7241bc839106e3b2a7acc49d1cf53d5e22c80d69eab03bc78c4f5381763c1c3a04f51904a1cfa7a7c8170e6d3d3639386e5902e1b927a5c06304be3d2a786c06101763c840a2476590721d92365c29d0e7e1b2c7864f4b806e01c2376c8270dd93b8677082ea9e931d3c1764e7b8cbe1ad473d880c9e8f3d0c35e4f458cde3b2c7a1c6b51cf620da7a0c5991ddb197c77687da9e7f014c0514f33811a018c0f58f33053a1cd479ec8270e813c7e78f87369e77018c7994f198122012405146db8f2202ec36d86fe8daf1ccc39d86cb0dae1b843c78f189e731be405d46d181761bd437c86cb0da21b843c58f199e3201d279bc8170f153cd639d87cf0f1d3cce0f582329e630e041e74f2f8702134c1ea4f2d80c2039413a80bb0dea1be436586d10dc21c2c795c071000604f2794c09d05d21bb43a8c8270ea13c9e04b845301ad3c9679080ba9e3b3c7405d4f23902e1c2a790c70b1e3f205c37c4f1d8df63c6e751813c8eaf1b5c3ab4f19800e0f3a76ec0911db93c5e41287068d9f01843674f1580c200e40718f1380e23b7e05d8edf0dc13c4640087189de73bcc3994f0f834e04f2786c74f05d13c2e41287329e13209c38a4787904a1e1a783c8270ded3c1604682c301d23bfa781c1cf0e6620943914f0181ae111477fc1cf01763bf676f87228317024c0c546cf821a02ec37a86f70df21b2c36786d10e461c5438581d102fe147409f4efb8da21b9403c4ef98e1a200439c4ef7827a01c477ac7071de720943704ef1839e04b43928eef904e1c0a776c83910193bae0748ee2844b02541124e97812e3a5a774c6d70e751fee41687fa9dcf1cec05d86d70df9089616c82a8843b087400e82249dcb07ac1184ee385d23b8605d874f1dbf209437a4edd80a2028a76dc06b05ba3b660fa824a901318fc36ec6dd10113b5e33b86bb1ccb39943504ed5803e00bc10d4ed384ba16da768c0f905f9063e049818e9d9f0ec425e4ecd83fe080433646a389e21a8a36fc6df104506660bb81989d9719dc7604ec98d1e1a9a763ce9900613b1634186bc9d8715443d6882d0fa53b0635586bc9023204432f47af903e1eba75fc68d0d493af63e487d90ed91f0641c87c09d771eac3dac8390f693ae617d82f301ad3ade16c82a49d6b0b5c1534eb3877a10ea758c4150875200e35586b90c7a20dc41c88029d5f1a842a88ead903a207c3ea4ba583ee0a9229fc38d0a7d2e8e7568ba30b9217545d24ba3975a172c5d14ead973e2e742e78b989d571ccc412874e9d5311840e1853c9d4f20943b84ea58f1a3a8e400870c9d43032c06780309d3f17fc74ec6710b3a3a6e35a87df103e20ba74cc1f903f619b274bc45d08453a5632382d51d27119406b4e91823212ba747c4571d1b06e429e4e8b89ee1aa2744c68b0d4d3a1e3c38e85904a1e7a741c2d50c6514fe04b845b083514ee29f80d30a753a060dc855d08ae150273fc6af080e17ec73ec5050d6a1f0473dc839105139e616d82a89cef07f41524e758d5e17ec20385ea9ce7206c3eec82d0fb939c635786091cdf0ae4736c6b50e96202c4184e6b8d5e101c2844e698b863972733c47f0922035a732c8191cc720e441b4189824606225e2c6670cc6171c16f824a97732ee45e284e317ad2ee627284e71771398625384a90061397e52485fd163939760fe82d704a1396e357851d09421412350c66f0d41) (ReplayFast.packedGroup 6 0x1df40f9476f8efa1dba3a6c77d0e991c863be87208faf1f643eb47c98fb21f223d9c7d90f651e763ec879c8e3f1f6438f438390160e0a3fbc80b0ffd1fb640587ec8f37202c3cd47e190161f8236cc8390db11fd641c87f88fcf20e43f3477b8ef61fda3e8c77b0fa11efe3bd87be8f531dec3d447cf8f9e1fd23b1c7cf0ec50c1640083048f9b20043e647bd90021ef23b0c8010ec11ca640087288d9b209c3664783904e1e0a397c8270e5d1ad641a86b4902b20cc35a481390561ad2406c8290d691dfe41886b48eb720bc35a465f902a197a396c8130cbd1b66406865e87071dfc1c143058eb60c120f9c72d03e5005636c80148dab1b5400a46d38da60052366c6cd00291b2636480148693038c02f83489c670d2c0d482cb06b131660318f20974b04340308f0e8e83067c3a0477380d63da23b8c6af1ef51af635586bc8ea3025475a473f812a3ada39bc0951749106e04b841a81530244054473380d639a2125c06b0495107604b841c8843025c210425180d60942126c06b0499093e035824e854b025415242a7812a0a9a154c09505511c4e04a8e7685570254155414f80d2053a052c0910149029e04880a68313024c0c441878126061a0c6c09303191c1e0358e5c8e070b847ab446980ce0a7e22282e101ad02ee38380bb053e37fa15bc19f1f650a7e1bb8e2103d636ac0458e33058a05446a5829f1a26037c157803d032a3dc214fcdab02a2352c71081eb011638cc162809101e23c6465080e51e961b84412873f053a0ab479f8de881771c1c23487330e6e0b1c05d829f1b4232046728da71b2e097c04482af03d60a743a88fc0853f06a414f8063056e326c6838dbd01ca097c01a819306933e0c03842b781160b1c1a581eb05420adc12f8fb6856f0b1c6428fdb18dd0a7e04582c71bee32546dd8d03069603940c98035055e3c6a05dc2c702a20a7c6a38da718ae37dc64d8c591a0e042401b808b0352018c072825f032a3d2c37086e3062a3ca44128827017608dc7c482b70e261dc43818231069205fc1ad812f03de19fc7ac429f82a20b1c046829f1a6236846408ce5006e07ac072825f055e1dcc14e429f811a054416381a906960a7c0f582a10e86205c772471998ee0654637429f811a340c6a282af0212065414f871902f91cce23487330e6f36a46fc8e1b01160d2c16681eb0e6d1d060458109032205f2399c4690e0e1d0464d873306ed01e62a780789fb3161c0184fb381ca06447c18f4a8e6737dc12f80e500c60b1c04880f102a2351c18a8f4b0dc22094399823103ce3cfc6ef474b90161d2a3a0c74106ed1cde1508743102e1cda77dc05f1df61d0a740c715039d1d0604682c708d21c1c3a081eb02a23b9440b874305420d2c6408d311c563bcc7404ee5858e1cde39b8e8180c60c547f88ee49c5703947a5477380c63eca3a0c0f1058e11a43838c951b42017c072834b02a2351413a803700e21b84412873f1ffd1cee07880a38122028a37ec2cd0a53022c0f5834b05421d04413877303523f62234c70702ae0dda05dc0df0352022c163873b0e661cdc3e78825102e1bf4379871b0e9e1dd405d809f02fe0bb41ad852908d213fc35b8e2b1d02389a7edc0df055e064c3a34fd79fae064c0c88ccc9faf33cc0ca8d3c8e8f02341a582a10e8e1f3c3798f6f000602727e0c2c71f393ede3a188170e6e018c1638fc09f3b03a41744f73862a3fca7b7c08d03520d2c7b9817c8e2b023439487251002209c3a287151f6d1d463a887409e373dbc14f4f1981ee3c62383cf9d0e0e37fc7198dab1c4235fc08681a7058a018c18c825d1dca3c6c39c47078e0e36a46fc8e1b1af6022c0d4834b059a07ac18f8fd68e0f3d547fd8fdb1b4e1c1c6ba4fed83523df47ba81ce8e0f0c7c3834fdb858e02340f58fdb1fda35627edc1eb011a018c163831f20020c7c0f5808d00c60b1c1a58fdb0541400667282af053a3f6e7ed87429ff70b1c6fb8da11ad6340c04681a906960434157829f0e8e1f3c38d817d032606546dd815d1a891c362288e0d07ce3822383cf7d0e0e1c3441288010e9e1d7439c8063058e09741a282371ff603b471383f11c521a7c7164ffb85da173c7164fdb902e1cdc7ed4fed86960a843a188170e6e018c1638fef1fb709747724f7d8352018c18f8f7c9d1f15747474f9d9f3a3fec6d54efd9fb6153477e4f9d9fda37e46fb8c951b4235ac7f78f9c9fff023404882a103d23cfc6ea4f9d83523e727fecf5b1a893fb67f782cd1ffa32046d48d5901ca097c7f64ffd859a022c0d48ffd069607ac7ebc2a10e82209c7eb4ffd9ffa386a1eec06d07b93ff616681a91aea326c77bc25f1ded3dce15087199ee61c627cec2c704ea03947ce8f2b0ef31f3c3bc4ef781ca3bda7f9c2cd00c606a47ce8ff31dc93e1e7c3873a9fe309747f84ffb9bfe38cc6508d7f058a039412f8ff9834e3fde18c8ef69feb0b340d4834b1dca0d747f9c737102e1dd27f8c26319393fbe18a83171ad53fb60d68ef68f331dec3cc4feb890a10ea7f4c8250e253f9e083813c9fcb00b41e14fe3836a035a7f0c02f07853f7e2328fc49ea73d4c1504e79812a39e27eec5031cf53f6e076844b01751bee37d80ba9fb30c547ce4fd78ee63e727c7c0631f1d3f5627c85669fa7040422a80d69fa30404385c45701ad1be624785668deb)) (q (ReplayFast.packedGroup 6 0x74c17685ab0a9618dc8088d1a8e5709747ed81eb01d233ec0cf81c9009a1cac6c4c1531fad1cae12e81eb01d233ec16280631e0a073c22287270e563d3c3ab8f3b05da16ac31b82e11f4618ba656c3cb0dde02ec7aa8cad04be067c0748ec51ede3b7406180c101ea362472bcf4b1f4136266c48e5902aa395a72cc25f01d23e8407486e10dce3c2c3948c5903a60c342a5836d0d8a39627a6c54f1f423d340e84f6f84be3dea7a5c0e9011a0b140318f6e9d8b097c7a5819f01d202341628063056e350c02980a301ea35347b79006995b03a412e8f33191a014c046819f058a018c7bd8c7b00d207048008191014631dc06280f519563b146578155195a153c0e987271ffa3d3c31b8f3b0b564042809cffb18b1400612e809101d20b140318f05039e1114393872b1e9e1d5c79d82ed0b5618dc170900101ae1b1407a8caf089632aa808c6c52001403e791900d86322e92386c2b10e19402e084812c9a2b34542d78d1c8ddf36843778df6a0131d94406500781b23e82802c7930dfe1b843c88071000e0f327bac54b099207447ba813ea007134c0a24fc98b5e3f2471c500185c218ca38bc723039d148e291851f027e1c5c0bf4ffd85861cac3ab82ec9f4717d42bd858904450f2e377825d07953d1e1c283dc87971bbc0f582c3079603947d18ffd19e60abc01a8f4686f316ac1bc8445078e0f7468a4ffd86e202ea7e9c6c506d93e8e7d183cb01ca0b0c7e980f51b923e84374875705da18ec6e64fd39e963e246dc4fb79b92112c3628dca9f470f2c3778fa301753ece74c82229f633ba43748fa09f473c3c7a581b703d60b0c7bd8d6502a2350c71586e11e1608c4186873b0036053a7a5c0e505860ab47a54ee786f616bc7738f3a994b38a43a143cb8dde0f2c06f8ca519e631bc0ab8fda9f2316bc653c37b079d32961e580ed01b21bbc05d8091194a32146e4806705c211647d180d6994b1bbc7aa8f0f194a31dc0a88fb0994b3cbc646481188aa0f72379cf7b1b110f2e37781eb05863e441e58cf3190a0abc14e8f8d0de63ecc6798fd71f6e34f21e5c1eb00c60b0c0468fd318de0abc408829d0b561d0c7c68f230de63ff40a88c7b034e043409f8f610796111465383dd06f20e1436a804119493ff663787191f6e31da7e9cfd303d6023436582af02a23f6a7fdc7391feb1d8419f4fe7891e191a7e9c1571fb60abc7e94fdb9ef6336a7e9c1eb05860a747c686f31ef634a466d803d032a02727e4c2e11f73118c06b4cfb811a3ccc36582af19f53ede01e809c9f231bbc7c88f5b190a3ece0a98f989f633dec63d4f919f223d546424faf890a191a7d4c5ff0fe53e8e0e08f999ef6357a7c8c0f11eaa31dc7978c8d1f13014c0514f839e9e1e8a7bdc31918b23be45d246ef8dde09dc7094f71813a001414e4f458de21ca40e74eb78f82147c28246ef8dde36ec0748f45192a3adc02f80e9033e0b0c0468f331baa014c05180f51c1a3e847b7c6e10dce1ba43c987290eae074c23582ec9ed31c9c7aec6e51f413d660cf8191006e0d227a5c1e900723d1e14e8fb100e13d163778dbb01d23d5475bcd0303260abc161808d1d6e0014365470d807e07a404e8f6d053911a623481c51c22112c3864f33811a0ab47a346ef9e66340c15780df1e963d140ae8d45032a042401e809d0dde1c140964f4b9a06037c15782c31e9635140ca803d1d6d3d2e681815d192a00d406f82af05860ba476b87529e8f07a43654f4584ea32521c5c38b071219b279fc0711dea2e92799cf55192a09d47998f0f1ba93cce7fe8f2f85860ab4021821183d20a7410887310e853ca60ca83389e4320543eb85509e3f06540a88d469e371e7440a4e299e9e3162713c2b71aea351c02881551c5201e47138f1581ea028a787c0530e750d661ac82a08673042441a43318662199419c4efd846e3b9e79a83ce9dcb1a7c1a243598e8a1ddc1ac4ed78dca01c237ac06b0de93b160768efc8d9f06ac367407980be01e2365c2c30d951d1e16587469d6f02247944eb580c63b9a73bc0631e3d39a63558f469cbb038c7e446d1811e1b4236bc0650dad20e60d08f14906b0b2c7b7483380c63fd214dc08d053520c62258f90905f0b1c176482d859a3ee2415c44f1e5d20a63558f44904f06847f3482580da3f4a40fc1a11f51205e0d08f98902711247d7481185923cca405c6b11eb920063558ed68fff1aac762407180be01c203bc05f00ed17ae35685ea8bdb1ab42f645e98d5a17a22f3c6ad0bcd141635785048b3719c42cd417d811605f2118c06304610a76046829c82ff022c0bf41838116060a1e8c06507a10f3e03283ce813b022404e440b811e102a1e6c06507990f5603283d487a701941e941818116060211ac063046908e603182388467018c119423780c608da0a2c061028904fe030813e828301840a0414380c2050a09ec061027910260478408813f022404f44b98ce612e225bc673096d0a8604682a0881b023c20646b98d561ae21a7c6b1069d142635785088a0f1abc28343538d620d4a1a8c6b106a112d633984b48d771aac35d459d8ce216722cbc6710b2d166633885988ff3207c40847eb903e1faa3dcc81f0f711f7e40f87de8fe720b44094749905a1d223ecc8170fe51cc640b87308e0b205c3824793904a3e8a364c8250d911df6412879283e7) (ReplayFast.packedGroup 6 0x1c3c75186d30dda3bbc79e8ee90df63dc404f812f04720acc1cd849f0ae20f1c1c1877e8e2b0c7c18d8d97034605846d781110dfb316439c8ea30e521d840a181d309ca0d1218dc31b02ae356218dc31f035a0c6c0ae8d308637041c09e870f1dd2060662c811184ca36ca05dc03f059207ac0468063008202ec37e83490e820c6c6198c35194232141a588350e8e1c541508111056607443a28f3d1e221bdc4068eb703010c6e164870d063637a4141804d0e760b243868de91f46252218dc1eb1e523e3c429815306351d0604c82c903d6064c7eb8c851b820d2c15087431e463df40a98d5e8dfb0b240f580e10dfa32841a58f29108a0a8237ec6fd02ae1c663a08d7e8dfb07ac7948f8f02ae24da070c099059207ac0ca86fd19421c641a582a101c21d1237ec6fd02ba352a49bc15d1a510c6e18d8d3c90a70c6c6af48458e8a31dc070c77701c11d067bd873b84ca392a234c31518b10d660348fe2817702ec01f43498352067c6e042919eaa028c6428051032231da05dc041059207ac05d8d1303f70d2c0d4831506b102ee7b58f55191a328412b8f72807f01046d0803f192a02ec68181fb069236ec0cf829101b600d40e787270dca3e5a1a4c04106e607ea148c19306e636ea0fdc03f192a02ec68180db006a37dc6d08dff052207ec3708f96852336846fb803f192a02ec68180db006a3e5c0c98dbb032a35146ff86e11d4e038671981511fdd02ee01f8c95017601047b5826f1ba902ee020803f192a36840708dbb05220d2401c80ba8693067c1a441fb86960b2c7f48f5103f6003c150429181e6064476e8d4483f70d2c0d4817c81c3010401f8df71b42211464a8f6b1baa00e407982cb06963ffc3a186e500ed00fe6fb8da10082019c07c80e104a63d54681873b1b76067c0c980dd063637fc01f8dd5009a07ec0a981611ad6383c0868f751c2207141e58027043507ee0208df701c23d546818da10e7636ec0cf819304a6037418d8dff007e37540458d45007a07ec7a2809d05223e543a041fb809a037407c81cf0e52086c01381fb08d217d442986fa807f037401f431b85960d2c18d473b9a06094c6fb815d1a8a1cec422c3731bfd1cee79481e503d23754382c04d043503860208df71b4203846dd8f551a06064c39d8dd50e0a0a0c49b829112791c166d08df701c236ec7aa8d0300821cec6ea82830e0a37fc6dd8d0301ba36840c9819f01f2022c423884508d23bfa39dc0dd0326067c01fc03f05623d1404e4731838a0f2a392c6330c6216042fa470585960d2c7aa8d030326037418d47039fde38ca18dc19f1d010a7e1bd83cc81c301041b980e0842300f410841d58c1e035a070cdf71b4201046ff834b1eaa340c0708dd50506055c1988fef139903860d4834b0596022c0f4803f05620a843a18f3d0e62084c70985951c0e0f8c1f68e091c1a019407084490ded02ee7b58dd4808307546d48e1b1bf202ec0208c9d1fe23dec6bd829f063636fa377c6e11f410c6e07181c11f421b847858c59061a3d646a483118226053a14fce1b1ef635ec14f80d901ce036c71d8d0d01220ade0e080690e050a7e7bd8d7b038201a40f5808b0592018c62e8c5b1f421b843718f0b0dda3bbc62c8f3b06360c440a88d49021200dc3648571053e34340ca812f013e127c1cd872d070616bc71f429f812203c47e48e3e808307546fc870503aa0adc6df8df91c3602ec02080b101d61bba020cdf91b5236fc0cf829f1a1a064c1648e3f008238e42d78f031e7501061f383e907c638ec71e8e370a9e10bc02081d1013e1bb4392429f9bf23dec6bd81c1033e019c0f5808b059202440778e3f1f920a7c75a42b783aa37e415b870584ca38fa377ce3b07da1bbc71b421185620842377c2c907ce38fc7738e38856f075470d8df91b523dec0ab8d7a825b010c09641d58dde075412e8da7056e36f40cf870519361cec6838dad806a064c1a4473b858a0974074819f1ff2389a382c6cb1b4e36f4074873b201a35d40cf8193039e1c9c382819302a6351c01e900a9a3740241a7473b833e03a478b8723039e064c365cf551a0d0ade0ea82b701be03946838f1919350ade37781d504ba369c16282b719363fe46ba86cb1a0e00d403886e31dde05446a381090e7533ee1198013079d32b623290108e77065409646cb83aa1bbc6d382b70d950c9619683250cd91cae23083dc8d97097464d81310e750f2e1708e92842b15ec2fa41318116018c019805100a601540388d471bbe388c371810903ce3bbc39786cd02620e7410a42b783aa3c6468386ef1b4e055c0ae8d751a8e00f40ca810906322e943848eef0259075637781eb03aa0abc06f808d04ba1b2a0eac6ef056e097467280bb079603a47998d9d00a61cac05b81a11ab23d546408cad014603d46d681d5039602a42128fa11f4a11c20eac1551b5e153c7b481d4995b1cac0d28db1033a09740748f331b3a34c471586e11e1631641868f8901863f4a395c0e904ba3ccc6ce8053011a3d54640872b1a623b7407a8e571b591cae07482c500c638ac37086e70dd21e4c39487570146074c17680f508d636b21e5c2b719ca365c3778f5b04ba34c47978f0f1b390ade37780bb079632b412e80e9011a067c16280631fb61cac63782b7199a055468c8fa10dc21b9c3748f0b0f261ca43ab8f3b088a))) (q (q (ReplayFast.packedGroup 6 0xfc0f5809f015602bc06c80410176055407081610a52352c6e0810901d6391c7b58de9009207ac0318043025a1c0405286c90872390c1f3837b1c8905860b08109106a344c06e8dc082c334f406e8ccc81c300fc0f58041013e02bc05d81551eaa055c070413183d604c2070c0e10e310556650833918ed03860f58f8f02c102ee05d80e11fae3dac0aa81911089055612b8d4281c302ec070815502e6055c63741739ed6055c12b8c8c82ab07ac0b98f551a26055466d417383d6328463d815586963df47b182a0817705540f58131017505560aa80e11eaa3dcc689415583d63284098c34b062a04be65282a08177352c0c88dc0813f02ec020803f02aa027c6d38263025e341c1b98dbd033e36b2097c2631b4e03cc09880a2813f055405d8da718ae00fc02082e31c420b340d48263062a3fe40b98d75025e341c01a80710dc21b8c7f48f0b0dda08c40078175013a05fc738809e82eb064c78f8dbc825f0b341318315025e05ce0f38f9f1de608c20aac04106de02ec01f815504ca38b20aac0bb1936055402080bb007e369c710817902e6377c1418d07062a03e40ba8dbd03263fb46ba8853029624ea0bcc2d5008105d60ab815d0662351c0ca893a82e70c5416681e71ff608c20aacf55193504be7b58dde817700fc02080bb025e05540b98ce504c600d46288c4f06aa0b240f580710dc23c2c7a88c5905420a741808351056640220b9c26302aa05cc0bc80f301220b4c7858c5906e60c646cb8d59034a07442328db082e703cc04882d30dde0b2404680631e161e4c62c8445063207446ac415584c605540d5819f033a0b4c0b9837319e6372c01a80710dc23c2c62c830d1fa505ce0aa837301e602440d5819f033a06046e5806907950556131817305a60dcc1c180c1020208440ba8035006e33cc68b8ccd00f2055468c417583d60b2477d82a1011a018c03886e10dce3c2c3c9872918b23cec186836d1f6e36b40e7817506f21b221c1c2d305923e843708f0b18b20c3410881c100c602343c9844503a20d26012814e84230b247ed8dad042105ce1b9826305a6024407982c900c602340b986e10f2611140e88f1704220c6c7ac8522863703cc76e42119ff2357a0e8c0690382035a0b9c2631f4104be05d812f008200fc0b98dab04c6339401a80710dc23c2c23441798dc23e7c7b58d9c82e736ac13180f3062a316477486e900e200cc051412f817600fc020812f01e603f4080834902e6344c6e08e470326098c7bd8f591e9a35fc6a581551c9105ce16481eb06960a841318efa825f02ec01f8263025d058666d8f291a5104be05d803f059207ac0468063008205840e881a90692317c63082111a2600d403886e10dc63c2c7a886ed1dde316479d82a10d0e0d340b9817902a2027c3648d4b0ae204bc24f839b0e5a0e0c2d78e4a842306a41a482c903d63d6c6a58109006e01c437086e31ea23bbc1508173025a3dac6f441d1808200fc05d837503a23dcc6898dad1b8107460e88dc11eb23b746a541d1859207ac1a58efb0541058616481eb03a235fc1a582a10e861b947cf80711aca00d40b041d185923fe20b0cf6b19b502ee01f804101760744640811102c2356418d81c101f2019c1b98d97034a36c410881530d9e0f2a108c0f90382019c16482831b3a08441e5431b838203e403382d306e6365c18d81531a621b3c1e381971eaa3392367cd311b2e02446728197108d0c6e07c81c100ce0b4c16481eb011a018c1418d9d0422035c22286f71eaa3cf467282b1053908460488ce504221c520b0c11102c20684148c3731b2d05860b083731b2e073c18c8e290e4d05867aa8ce506e6365c0cb83191a621bf40b08dae83a30b4c0e880c101f203cc07e810118de32146558193052203e418d4291833e0b240468063039e1c9c3918f4f0f263164225830d1fa632ba0e8c1d1063607441b98c85033e1b3c63d81c100d20b4c1488c6f03260f1c012819f0382073c3938f4f18b20c340a74291833e024414883c68d9f3dec18dc2651961074616982c903a20dcc18d81c10e821c343678717033e1bca38bc25305921c340338063126e01343798717011a1e4c22280d7004e215410a821e926f09946f846cf83820b4c4298db9033e1b3a429c0670506211c06b89490c1e0bf2367c1c100ce0b4c3678db88e8302646c4431b86e60b240c087410e1a0c6c42982651b19214e379893d039d1d1e2bd85a08637060416982c9011a018c3a38283108e3dec429831b1abd214e0c08067078e3e623a3cf7b1ac91d060c98d5f1ef61bce1328dcc8a47403469441d186e607447aa852306e63d54679819f0382019c1698d890d9f0f1c042884683a307447ed852384ca34720e8c1810de60a440e88f6b0e810746429809100ce0b4c164808d0e8e071449b86cf021a148c0e8893da01e1c9a49bc2571ed637ba429cf6b108b095c6dc47478592023403180d7088a403c79c474184ae3592379c0910302019c16982c9011a018c1488f7b1abe0f1c18dceff038a0c6a1e3c2c9011a018c780431b9b1611442258d8507ce1bca0c0c19f034e357a05dc03f017636ac640831b1b2e068c7aa8ce5078e35643a08315039e1c9c7a781808e83065c38ac1531a610f1e7aa8ce50636365c0d18c51189e0b240f5808d00c60c7c38a8d31007a065c41381070e12) (ReplayFast.packedGroup 6 0x25c04a8771122214f43638e138cc217d2707c66f0d6235e4303880d0f820c0433e8e0f1aa2384c48b8dad0ee2242a709c6b10c0e20343fa82971c2315b42f44e0f8d62181c4068097012623f414b856d18961b640bb84990a2e23da706c2e3057535e66ff88b3060219bc0488095052e349c68d869f062e35e2704c8fb125635442fe8297122a05dc6254dff812e025410a88a49aef21d427383491aee37fa693c6b10bfa40246934dff8cde1ac40488095110e229433e86070d6a1fcc3b7881b1a4e1a8445985d50b9622ec30588aa9aef139c33786b11bfe1ad43b78887012e025410a866f012222cc693c301052e346c1a9831719b235dc0c981951aba057c6934e07812e025410a88b29bff025c04a82151b2937e6042816c9a4b120c21f487b812e025430285fb10f6085443e4cf199de33c41a58091012634946784d39812e0244244843e9a5b025c049852f0a2933be04a8d2d19de064c0ca8d3899df34b40488095198606446774dad9b5a2152476c097012a17f430388ec9bef101c2824df1893a12da6a8c097012635426f4cebb096d354625285169a4b37a418f8d251aa2065c66b4def8a361ffa6f4c09101263644695819719bd377e3bf86dd0c79312e358809501260d4c62590089bab17f414b83530bd237363fb876a901320243bf4dcb8efe364e3f085969a5b024404a809319c2364c0cb8d2c9b931fdc2f448d991b20d5c49a4dc1923a0d5c4694383889a0e0a6dfc56f0bfa0a5c2b2c5650bd136f67a186ba9b77025c04a85f70c0217fc476c8f1042a23b26d6c177122d365643a85fd116534ee69d89330c0621f269dc5f70bfa21fa68dc6b11a3533c6048809319c7338c6d68d3b032a33c2671cce31b2936e630088149b671dbc1a848d7812e02542fe860711b2085446b46df8dbe12da673c1970322339a6d8c6dd0efd1cee39d84b49b5f19bc350881b1a5f1f743f986550b310d26063834899c734bc0cb8ce29b5b06440c98cc699ef065467b4dab85ae07f41264da984fa3dfa6d3c2d103ea09f41264da18d5617f43f9883b1af5346e2fe82971a35080e10182050cd9367604682c31ec11e262a180c1092d0f56226838107aa1e242064d978ab6150a6c6c101092d362e086878a9b13023c22787929b0b0b340d88f389aff15242954d7b8cfe1aea6bac0fd1ad706dc06b4d6581fa357e0dc80d6859f0b3c39b4d599ab2327c1318dfa9ab309dc12e82751931352e2ff8ca4906f20dc40c4d498ada166a214c429084e33226a3c6dd104106060c083cc9a8b3d942834d4381fe03c4667433988920ce41e94d3d855e02747b68f789a63170c1284d298fae205216cc09505b2035a68cc107021a32ea3c5c0610f15345e02d8030853b0b0c0f482ad0539344e0dd811b029d34360d08f25028533ce168828105f9336e07980a4996313e42b04caf995e32c44e485d7162132c62ed85d5138132be59189c70bb22c3a655c4fd0d5132962b585989943126c27084b6993b16dc3f387da990b126c6424c9b8ad63d0264ac553191b1f5c4204c8589c21af425b87af10791a3e34786a4990304540c34c7b8766168263bc3b1098931be33385a098c312947674c5f894a12f262ec77f0dba190a62dc4a5097d315e2418c5183c2159a627cf1b086530d63d687dd0b2e196425a4c33894a130a49ec4a5077a130a49bc2870af60b7c31a4853876e1312423c51b0d712116042816e906b1dfc3fb85ec90570bdc7d7474589da12f23a1c3bd0b4d1d0625b873b8f662052396c4150a211c9e38f88148e3302141fe47178af61c561db85a08e1b11b4381c60108611c062bf857d00611bf625285108de7198c28846ed837a061a367c61b01ad1b2e0de812e8acb1fdc3bf45298242061a291c57b0b451436406876506a514267b386a0893f07dc1534439893a14221e5c0630f1e3cdc7748f39001608ca1e3c01b04350e3e2db87ed0e590d761a5835c87070e041bcc3cf06733f340384291837203fc385421180c2134c4158ea5028907ee01d80e504f201c20c4c03b079e06067e68f9680930124052417f85aa191422c862e82f306ec08d818682eb14340c44173862e04f20b0c4f90ac905760d6831f0279055608a81318366061a097c1870316048c288412d859207ac1a5831f025d0446264814481c316247ec40dd87ba036e2dc85bf0cd9027e18f8e3280830e441c7866c807f0234165834b1ea500de020809f006e00fc64d80e306ea36f2055cef30465010e18f8f7d1df208c201fc037013e02ac6de80dd0d9500de04f80410086038c01b83751b2d00de04f804301b6038c057803f008200dc67980e106e6344a070c263026100de04f80d91dba027c021803f008200dc131809101ce038c06c83731b920adc7cc40bb807201da01bc09f0086038c01f81eb015e01040558dc11a7a0d2c01b82a10e861b947b58db904b201da055c3750081010e04f803f0082010c64080ab1b563d5467280dd052102ae0558f5519ca03740ae8d96815702b469880ab19ca03746cb83150222316439c8ea302ae3564083813c81573dac6ce831504ae404a021c04106de02ec021803f03d6027c05780ab016202bc0708dc101d6391c39d83ed1c960f9c7218ee71c8903860f580af06960a843a2877702a61c0a05dc043007e07ac04f80af02ba02ae0fd8ca08087)) (q (ReplayFast.packedGroup 6 0x10223a8c1fd0ea1011e02385950745374e22e850f0a8118b60fa82508c5718ac06a862c993b15ac64e8d4a9b830b1c076863b1d09015602a80a29b6718142cb4dad893a12d2694cd290aad3696287818e9b3b3de47c68d9c99d3065c0c88ce89b4706bc6cfc4d3027d362e0668021030d35de2d08d738cce130a6aec31f102d1b660f58eb483df0b2479d41ed83de07b436c4d5b8f1a3cdc7518f39001204fa6abc56d0bf216626aac5790b45095612a8c989aa715ac2cb4d3d859a3eea696c1a1197131fe78b813c98eb19dc35c4c73834e362a636c13702c931ae6358c7518d2064c6394c6b98d631b40ca8c7e98d7065c0c88c6a86f3004c00283789a4f32842a981271a4b07240b24cf180763e5c1d187830dc533ae2ff88dc99cb126c25a418986f6062266ccf9b05d5335e11c8ef90289327e2d5863284ab095464f4c579d8612d262ac68b0d491f563fc87d4989701b40358be98af2171a5f1c06b00d20d8c1984b6f8dce1e347d683cc94e3097417646d78dae08ca495ced70f451e5e3c287968de30b747e3417d870e106a04ec34b055e02740be8003001e24aa04ec71b1e223e34378829b000a02724c4c27705d924d6280818292570b0c69e410d834e04340a2491d835a041c0b949198a1e14fa48bc2c90471245608f814e9217078c2458562920f117c2f783950839194e33d867d168a194c5e888f78a5e2342329c6790cf6194c32788f692071dfc3fb85e691ef2f8c30e8be916de262453881771ba923c60b8835091b7206c3ee859691b319e4350481187f220441fe44f189e23b3a468c69306c61b1a16cc1b705b1233633b86a090fb1054220486b8af2168242cc609013621563bf879b08691b561d483bb00611a9e00d8fe48d1b13bc62d44fb80aa02a2258c5db0b9e21aa055c0ab00e100de01b888c869302141464343862e374a149c7b509b100de1498343006e0d2427d86a711ee21f42f080cb01921a3434586348693236c1a480c9018e025436a84b110aa0a5c27b86a70d160db442c835711e11b5646d8349019603240638093119a13fc0bb84f70d4e1a2c47b836d0a8a1b5446882971216149c49a48d1812a024c6cf83151b4923361a488d1119a0a5c46c84b1896223de04b80951c25236604b809311b2245a468c8d1012e024c46c48d186aa236c6e0868b11a21a9c2ad86c6919b236c1a480c9018e025447888cd06d923c66fa83191ae523b6343856f1cf523a604b8091090a10fa469c673109f0c04421c3571a350d0e1a18037806e230a1a1c8d3109e23a446988db05260d241a180cb018e024c483853d108523a61a188d311d21a92475c56b0ce239ea474c68b120e2424290891089fb13f435348db8192009c75f825091a70a4c1a480cb0192031c0138093068614f4352868d0d1609441b688d30daa235c1ab8dc102ee216246bcd810632380a469c8d31226149448e48d38a3a149c49448d1804a0064678813710ef13d4354484382ee1b566ad83191b450d0e1a186a48a0711b479043438196031c04b80930cc61a2c2a18518852700dc04b809310ee140c46a88db11a6354446788d10526146c28a42938d62235c33988150f66210c04b8091010e024c270849b11ba072425a84b7008a049c4268129032e06446778ce506860a4c1be87630da9236e46d884c91bb34a42a948db82ee235427f887711ae1ac406580c7012614f446887710a3a1f2462a88148a0700dc46d88e9109a21dc28188cd8d1612c2281c8dd02ee13fc06580c70122024c46885450a4e33ac04d8503119923a604b809311a6236628b8663096313ec3534037910e0d2443a80371aa2212c44d83010cde1ac40648091004e024c0bb84b10d6a312c3b788e906a20abc1588315062e35546a988d91aad12c625880970122182430388ed1bfe11041de8e0891b309f4125403790ea35dc1a4884b0cde00dc46c88f9052e17f41808d1b18960d5c0bb89031a5a23da46cc2970bfa0c043378091012a346c62588d9062e33640c981e11ab923663378091012a24242718d26806f35dc44f88750692212c33786b1012e0244049803711d623c4304809b0d6a1dbc4748dad1a5a145449a88d91c1d23ae33e866f1a7224cc69d87f3103623ac35085d51c0e24aa475c4df18ad00de43a83491096140c01b48e98602335c18b8350806f0c0433e866f0d62032404b8091012a009c04985f50cce15a42c0851711d2094401b86090136388c306880d02ee370448e8e630d75140e04b80911a4900de180866f0d620244049803711e236b469d809b19ae1ad418b8db2806f19f433780c9012e024404a8027012608542fa85690b02094401b88e90c12026c3ad8e7b1c461f7c28188f7123224542ea839f0b2d23a647688e91cf612744754e2399ae0c6466f465f8cbe38863d984b49aef35dc4254e1b85ee191a6bcc60911d935de43a866f0d6235dc6bc88d7119e20346a887c111a605dc3b888d09af335dc6bc88929c1f146c4144d79869221d433786b11af2181c35a876f06023544707835102ee226a707cd51069221d46bb8e0f0cde1ac46bc86070fe6206c33e8e1b02ee388270dcd51069221d46bb8e0f0cde1ac46bc86070fe6206c33e8e1b1c43370448384e50c1a1a842ea89189c370d5c1aa8d51069221d46bb8e0f0cde1ac46bc8607101a1f042a380cb018e) (q (ReplayFast.packedGroup 6 0x17645174a878c0e17e4543506f8baa3dee30386710fe620347bd88050fea18fc1568e109b3b0b0c6ce4a118b9617645084b9b8ce21ab45cd501589424054283506d8d0212842938d451d81325664a8ec0a0d711b46944bd18a4214945e84f0f9e1e38423f2c74d0fc937263bf856d1b91405680a84d89f6b11e47da506980da3ee27d2c02f095d2e6e5cd875a94f33e9453c404180820f72833c6711ef541962d0906380b6086a830c0c50a85417e0698496a0bb20ec82b505b85ce18fa82cc7c10a0d415e3408fd8a0ab149479950538f9e177a828c3bb0b49413e1d9843aa09b1fcc727c83b0d7130be35586ad185d2e2e22e841c8f03119c28d85508d931b243c083a294d715e42d24a5994b218242fd8a6a94b32e2c2fe8a589a9335247278a46a09712747354bfb8ca21cea5cbc6ad17f529d653a85fb0bfa296a53acb970c1229d2824c2190b51411e3018508a08b15fc10b85a685730b9c15c50438cf22c6a820c457207f103c21d503d88ba150a5aec6770cfa19e45ae503b8ade17a281cc6af0d5a2bda81bc67d0cf62a4a81ac603148d40ce8198afd0a3a2bba819c5250a422b82818c35506ed40be19e8a9ea05b0724815c2e306ed40a62ed85d3162d393e3048ac69c9b11947464dc7818a14f26e1cdc31c9e153c6e34dc38a9615246e14dc59b8a39342a68e509ed33da4220502784321692812c80d0f8239aa5d5c38708392a2654485fb0bfa2992544ca890c122eaa52fca5f204717ec2fe85f714c12a1654285fd0bee2a2a5d4cba90bf617f45314ba9950e18245d44f6d8a4a13947b68c74a0433b646944f5f8d2a3d7a80fc52718e940762e7863ca0370edc43550199d32086a5fdc6ab0d5e2fea7f8c6af1fe1405e236809b0861392e04d8e4a98573d541fb4ba7872a1682542cc2b0c062a1a52fca5f174e18245424a5f8c02180c52f50158f721f12808c4a10a09403e25284f0a0171a54804c5850cd9401e293852117b1400604283f68a1319bc2844fff8afe085c2d14dff8d2a37fa3fec3150ffa1fac2db4ffd894a016c02b84c29ff7181c3f94e219c421f8a7bacf750d41163e2c78e7a9ff30e7c74e4ff78c0a0e7c39d4ff1893a1cea7f7c39f18693fb64e0833d15313fa604283fa9efb3f247be4fe589a6334a7f1c48f02c13f6e3e7878e9fb3149435c4fd78bf217f45214fd389ce2c027e4c2d50c8d3e2e7c586469f8f1a5419b473b8ce61cea76bc4890ac502860508ed68153014c0544fb783c215827d6c1710a252f5627184e717a93e962fc8fa49a9317f42fd8a3897371f7c6a44a7994f2181c3028a5e94f329e43048b9a9f4b17f42fd8a5c857b39b415e4c4f8136313a7d1c05301493e7e2e588d89ce739cc4664f998daa16827cac45308393e3e29288dc9f130e3422d841c9eff0fcc02783fa9efb117c31a498789c6261a7bdc6ad0ada17e47bcce9b0b31240e356856d0bf2240a7bbc43708a612f425384a508453dd640d87c31cb53dce06284229ee313cc25e4f6f8d02149c7344f6d991a15427b4c42308a6110a756c5531d5a1a827b3c66f0ce22c420aac1550ac13d961ca84229ec71ecc3f14f5b872a0e1c2d04205840a07dc2d14f598d2a0cca7a9c5cf11b13d361d9886a9e970e642d04f458b9e20027a1c39910d53d062ea863e9e7715ac2e485ff1b953cce33f86b89e5f0b347324bb18a4214945d84f29867a2a5a716ce2d02d93c964da833d151917b63fc87fd0bd93c7e46686a10cf62bba78dc7b31046233278cc13909b13c3e3fb883f0d753c1624283b307ed3c0e337867315b934360308d0c9e0316bc6ea4eff89ca3aea41ac6ad10693bee35587f31036233277bc64d0fe53bbe2fb8c1c9dcf206c3504edd82d20fbc0b24ed983920dda76bc487076a110a762c35710163ddc35d4ec3985617fc60c4ebb8a4a375275bc2db0c613a9e33b867d15453a4e35886ad15653a1627384e115d93a0635586ad164139c67388b0d0bee2c3a738c5ff0bf22c7204ec2c7013900fe0d4803e80f3039c03c4de98cf637a264ec5c919392dbe0738b6e94e30b1c5384e6584c63fda4c4c2c7131136160318d848f13115c3c44d7f889635fa19cc0e7067108460d7821086bb0b2c1ae4043859a010a72cc2c51ded35262fc8d4899ef19ec67b4935835624d2088c1af022135d61698d749b2f06e46cb4173835a05ca14dc2cb053520c60758830905f03a44174e3b84fe38ea204c4470811374e0df8dd29b4b06fc6d246f183821bc2679c0f919e5352e2e48d4a9a630b7c698482780c2209a43dc60910f505d60df81748e270b5c389441f883e107425283870985395e23685509c971dfc3cd84309c93201431f4e478b9a08343038ca49c8b0b44127407380e60004006818086f30de411a4e438cd2171a71fcef51f2d38f633583369c7701347bf4e3984fa3b6271bc37b07a138b6188816e9c5703d40534e29855a3f02713c45f05b617cc31746d786f21b5a711c1e704ae08c22a0c465038a1b142a0491783d6245a709c057026d37a624d8cf709c637a25bdc5d50b9e2dea6cdc5d50b9e30426a4c39f1a9133de271849b09b533a66748cf71b35383e342867b0d0230a2704c54f08e903be05c80b704623be40a1404981de0122703c4a50a25380e0df8c809bff19b41c58df58b0a00c26eac6771cca1ae2204c37d084e) (ReplayFast.packedGroup 6 0x145c28985a51b1f0e1c5c54d8b882a145a6c3c52f0a25360616f824e99b3039466c80709adf14742a94d6d85be18b26b4c05b1fc2088a625c44708e52f8e02d822293df126c2718f1b096d24de2ea85ff120b19c46d7864f0c9a3de21cac6670a26145c1ca8b8a91e3090419848d783ae231e1b08376917f0bdc6aa86470b46116449b48b780b6343a453cebd0a0d22763388dc8913318044f7489580be3c4a448c27f111307d41254047884e011a441c451053d1c2e07d8067038a1c2a438c44d07020f3242fc11b1b4921260d3813e906f06bc80146b98be63ada067c37302c9005e00b8891106e220c067806d00d2019c2798e8902d622fc19e885f21de0fe425d90f4802f20dc4418895019e1ae444e84e100da01ac03380170046315445f833d10be0a2414590ef05c622dc43882230c06312c4538f530b9e206c41087ad0dba33948728642906f2f8c06746c381ca01c20c7c6e71f2d033e44a8dfd031e137c06780cd0a861ae444e884900d601a403388c70a4a20dc36190ed11060cf446b885f21d60592424c895031e033c0668543113a231c2928837024e231c64284f3112120de03580691d951b0e292806d00d620dc2e388a71e8a174c6b7418f80d2019c0b58021002e04dc44a86c3120a033c06685431956227445f84e5109222640668021031e36d40bb88888d87129406780cd0a861b0a251c30111e1041e08384a309b1349e2f9841c9953198c289490f82ee1dc235cc89d0cc6225435c851b0a3a2264361cd8b0a251ae635c8693110601b4035806919521b0c705890f1ad11b0e44e8dfd0d7232a444a84e50d8601ac034849b099e22442798d6c8d8737f444e889509ca1ae434888a70d26220c6c088230fae206c3d6806900ce1b0c69388908d87225433a8dfd113a139435c8691114e1a4c4418d8110321ed426c8ca900d613cc70a86c3062e38026c0cf53067a35be45b90ef10bd32a6349888300d21afc18c86c1062a360235cc89d112a033c0668543118e149435c806b00da382c0338ca900d2361c011831904c6220c80983310e7e389235cc89d112a231c29280cf019a150c6fe84e500d601a46c78e150d7235ba765c35521e60cc444146b9912a133c2728895118e149427986b91121363e33a80691e02229c34a88831d96126c267889109e6363a765d0f31d960c643dd4dfd995622fa487c6c3062e37f235cc06d00ce1ae441d88410f5a1f5c25a90e50aa11ae633a86b8920b227448785250a42241287ac0cf017e01b40338ecf092e0fea879c06b00d20c5c18a8d6ea1e33a6c6d94d71862e0c546b850ef80d6019c17b828aa1cf13cc87350ed80d601a43348661066d43ae1b9828a8dbf1b7c35050e98f5a3392873c3b718bd33c61bd8cf0a1cb0e6423383f6a1c707141b650e185b6080c1534fdd8b862eca64ec67f19390d760d4835c9cb30c6472c45e78bf2179a708c5f91c212dd63558b7491db1ab44764f1d8d5e3f72675c67119d5356e0308f1c96df01846ad4989858e3d843ab898883032dbc751881f0022000c0c04c73811631ca86fc04d1d8d3fee3388ffa991b15446468ec09a5f19c469750dda1a61b1a86dc5a11ffe1b5286cc5350ac5435e07f8f56a1ab13bc25f46cf8c321b3a847c5cf211d359616a8d64a1a70d9c1b280d6a1a313bc7db502786120c1c34a8c4b0af241c436a902717a520de41b88cca19f14843ff50cd8122025c22050cb82920cda864c57d075e168206fcd0f0a2d027606f809ca18f0cc413e85a3218b19a43308334a187170433650c18a36158285fc6950b8d42ce25284a9031d2ec68038bb117e9383e2bf85a297cf383c5f34e1d8a4a3c826f2c6b115712dd635786b116e937861d784a70985343e04b90b29a13342470e8d0f05623792684cde1055a0ad46844de199fa0abc6f050bd88ae150a85dc5430a2942e67ad841ca13b15ec2d1909d216f016c2d050b583ee0aaa832c66903f241921e3c02b078d42ce1c38030a143428452543938726106a858c6670b4d1b4e06086d2a15f0b74126503da07a145a856c2e10c6942ae2bd85f503ee427a5bcc69517a619b25b8cb790a4a2dc2854c609057d429e19b90a5823e19b2851cbd30665428655b8297163d427e2fa8611054942762bd85f51f0a168a5e9c30717a5426e0e1816ca127030c062863497a70c240184bb385be09325d8c52517a5249e5d88bb292371af45e9490f924e246c28e890e977b19ac1994bb39766149c5de407380ca01ca1eac50107a915062a090929ab3356413d827704ca324208bc117023219b284ccb190ba22c8a841c6772105425e1848332a12b2a8c19e89caa127070c198509183d600fa847c6010a112f9e33c8be6a11b127482c4b638cee19f45b1508b8b96175458b50898cc63b3a2f3c56d0bcd420633b9080979f1aac3568bcea10f13e437c5059a0b22032842c6810f761ae23f2c7e5057d420e3408683168d351634085270942351435c46d3818a1512182c3050da5420641d86ba9fab120c7ea4bbb893a12845dd4f7b8b923dea83fc48b08f6035a5dac4e5176941f609384bea0f71e6420550258c763b826fac6ad2049160e2c18df49fd70ec47f550798b0a08f42e347bb8f76136232ec65d0a0d41de19e89c694cf13942738a66a0eb0a4c40c507387321312838c6950482160c1ec85c6945f))))) (q (q (q (ReplayFast.packedGroup 6 0x118c1ee83910bea170c23182df0c6a0f7401782510d261b1c0dc8921125609f41bb492b924224ac17b8920885f10bc6a6842d199d10be2178427199924ae32383e7051922ae073892b1155248e26989fe9243118c7ee85c3121300bc1ee48fd834223ee265814291df112470443c380b60f0a46fc051026d016602c81369157109c625488f8dce01da446cbe50bb22802434c0110799219e4338dd904f63222433c26f04e23262432c1d90ac1096e832821c84ab095412d8dd110ca095412d8dd11915096e12a826d04e6096c648486584c23222431c1771a89215e33887f2906b17ec6fa44b190ae218c2588019004e086c6aa88aa8963215c4318e430ba612c442d858b10d222345138867080e17ec2b7866f106a2192431c03709620bdc323888d09fe218c46883631d1e0dda431c4b110ae0bdc431487983c20dda431d12d01960324479863490af215c72188a50bb2218a42bc4b10032009c17b8223069112c672188bb0baa229444686af1c8644b469d888f0cde20343fa87c110ae101c25888df10f20a5c73a487991de21e2479c0852281237e8968d3b0d5e19bc40687c111be23be24e85050a3644b406580c9006e23443184857a25a215c44684b111fa34ec721886b07321a7c7f848e7876616a2447d14b111d215e72189330b9e24c2258d14d019602f442b84b109e60edc38c8c6f092d12c67218019004e086c47984b090af4534896888d11ce215a446c025003222344778136912734ac44948ef9aa2226a472c3b70b512236446889b1c8607246a888fb03c223bc47a889f10f619bc04b8093112633a44598897111e1ab424d88f90e76146c292839f0a32232c452866311c923e633788dc91df22ec0f088fb1b76390c2e79145225a35440e4866f11ea23e44988921121223ba47cce431aa2078447a88fb1b76451485d869111f12426356906a91f319bc44f88e5a25a072489186c70a36237435886ad11c923d647a84e309ce242247ac8f509ca23e247dcd511c86025c04880930a2e126428a851b11d210fc8668483076623ec8a78c571246175448f514f977217545ea4d7988da155a47fc53d11a1223644688fe9a57138c44b48ff91fe390c45285d90b96218c4558019004e0bdc1118d2b006d33be12080851af20a22670c49b09c612da47fce4311fe2236446884b19de44b4459829710e923ce1db8a6a91cf21fc4738ce111e5451672188ff9176175445248fb9c8623fc2ea88fa99d3390c896860b114a172c4554cdd82ee337241ac2971069338604b8091012a024c04d8d0719c2101c0bb88e4944f12148a2486d99d2289a434c86d225a21a237cc4ed0df131be1db8c6f0e8945361de90cca297390c45d85d50b9e22947a688aa91c31abc35888e09af30064013822290f735e443d8a38a2930d8c19a51478a3a3c828a2c09701220ecc21e50bb8196031c04b80932175315e04b8091087e4334233839918ad240e3388902a2870bdc7f3514184820a2a21ac09b08693746133827904e6374289fc4a10a0d33b60ca8ceca27b0064013821b1aa944e606480bd05f9390e89c80368ccb1994721513b997e165466451398d1e230a89bcf37079d44d612085c70cd20cca473c87f12660a5c4735133805e00b41854d73877a35cc3a151318d5a17ec3f950098d224022897c02d0956389628b8e250a2144b604a8097042944ae19e8a949e8317fc7a051298a9a06940e9511da23a2b72893c51b1ba944962318358a2470d8c01b512188be144288fd08b1616173c587511d873e2b2a88dca9122330cf44dc511783ce096411a5115937e2bfc1068a409ddb3bb42cb4dcb8ad6372a178c2f1047e0a2a889c4930c8d444630b90d6a21f1244886c1df0acd442e14b8352a2131a0c35583571b79441e08b8030a20b0d8c1995103894a12fc880c5171c06144287fc2e31e8130d661a8ee6a1fb1ac428450fba04e0cca87cc3bd097935962328d649bff2f4c6ff4255a1f2095464750f9a1f2097c12c8de6a1f337641358dfaa1ef13b41e150f5948a2ac414b8b14a1e7039413c863b1b890ba675e826b05d143be46b836306ee07743674ec18a4231d2757c67b0a3a3aba3ddc6810f763b02876c49b0d021af429284e10f751e5e1be840b0f2e0e8a875c35706020d3a6fbc4a11bed43962e4867f1005404e18a8fe0a007025416d90d699bf065c0c88cde9fc30b3411b4f35846e3cd471b4bbd8cc62ef277ec5af059a3bf26a0c2dd049534de315862f08ca1b1a69acd3504ee09c41328dd09a6b34d412b82691bf534d66f3825d1bb134ae1208286984b19cc3f94a25944a3302513ccd11a6a064c6a04a259a56064c69b45d79436175c5108a310b92289a50fc20d1621286e6128a25143e173c50d4f9b9532083451a4a258b9617545124c258ba617642ed8c12982b013480c45d78bae30742e88c148baf17342eb8c249d7b00e475e4f4584f23e8278dc0391f2d3c0617086308e7f00ac39f4ee385aa3f42765cc810a2d080e10182a485d33e6c1744ebd84d601c275bc5690be92eae277816e88a7114c5d54e8986020d42712c1bf030d382e1948376825b331c65c8cbb198204b46614e0183423f2c09e4dfd811a0b0c1568ee29b8b0b0c1764d61862a35826e1cdc31b890b5e0fe82d70495372622d838d07b90f2e1e583cf001a004c75a4daf872a) (ReplayFast.packedGroup 6 0x1ea4204847109fe151c2a6853d19a5400e0d182c70f253f3613d83cf1b773f347d047758652331c16f8327065e00a40a4814b00d20c3404b845f01ae03643ba8cd102b232f48018dbb1985400e0d1808d05961bec3bb8e331f63061c65d4e5d8be60a9a48bc08d05963ce23bac0d9012e01bc26f816f01fa331413a8fe50dce1d847728cd48053052c034830d088a36946348775229600a4665844d228a3334660809703f70b7c06b402980d236943ba914b18d202c4222814b061a07ec7a383dd199200a466a8f9301ae09ec37082df05b63c2c6608c59198507ee0348da50eea05bc0fd8ccf18d202c40a5830d0b56400c2e18cc31982245c1318fb083f702c405b8449088e112c6658ccd19a6025c6e48d6503f633123bacda518d202c405c830d0eea333c2248447199633341f08dc9199216ac2e18f9319821b841318f0b046d1dd66d28c69088a052c03483e51996428c228844d19a633342ac8775012e150c29e8cc10d26142c19382df0cda035c48385ef0b76123469b4da582b636923bac06f016e02e4222846702960c348518cc7229e32f40b785590a861adc1ad87750dca3d3c72e514f80d2350c8a250cd88b21b142ac8542a147052c0348445089a11446668cd3012e1b1439885430ab2452a6d2c1572146333c6d28cc707ce332c1708140a14701a422484471996333404b838d1b92433434a85c300f6428a8a5d14b010205ba8a5c0b1016e350c07e8449088e112c6628ccb199a334c0fd8dc89b4b369407d816e9b4b36940b75145816202e4222844d199a025c06b82db05aa330c66281eb04be448e7d882309b4b05240a58069061a11141f38ccb089a11446668cd3012e035c16f82db05aa33046618cc504ba3fcc6d28cbaa19b025c2258cd301021cc2832c27b19a9345e1c58d169fcb01ac75e8071197e00cc0fa803b00620e2c6644fdb8342056c65c4fc182b633427ddc7a51d1f1ca40e94e75998a03b4135803900e21b843c3846508be334c666887109a6131c65c8e5982b23342679c27300720e0a645c14f19710e4601381f5197e39640fe8cd504020f8c2d2913b19163f140fa81fd19aa08041f185a52276322c1c88cf29917330c65f8cc5055a322a72cc20103fa330c10480f9198a0ab41f18cd50b4a44ec645c26d135109a665c806119860b740a08c8b19a2396406c80f701f232f466281a104d237f272cc06704120fbc66485a519aa165413889ff1a1b1cc47f24c8b9972137c26580ef198a0dcc0b4486983ea09fc12640ef84d203ba0a0c4511916334a077c0ef1982050443482c3198621c46dd8ccc828301ac3c687911d461bac08688fd0282050c65d8cbd000602b40d681af012601c46638cd318d203dc398486981de33044348c6901ca3af43708f170282050c00880b7079921a6434844901da0f340068d0d197a1ef466a486980d6333c43480b7089a11440a18ccd19a61c3c16f809719161de43ab87630522331c65e835b105e3f041a28ee50cee180c4014869853e0fb466440ef858a0c640f38e2301de1ce439e8ea30f2221a40a04e4381ce01c26a6cd4d079d37063de8d7582c633423dec4b101ee019c22480651cb200341c08ccd0f7a117c72185af0792330416f80d7033a06e40db8cd3198e15246e08cc51aea1c4434f87bf09d5390e2248e4307a5396622487bd079a390e2658df582ae32e23dec4b101ee019c224878d0f1e3cdc7518ee90f461ef46ba8cc51bea38226bac0f700ce0b546b28d7501ae0d646698cc7036632e468c8317106d1ef63c687bd08ca334c26385490d3e13aa704c0ed0c7611d26fac54919a606e406b82c105b60b7c6618cc103d616bc13082329ba30b6c22f85f3083a00bc1534dbb8be61d426a6cfdb0bb9351613d80769a77052c19a4d2b80c61bfc75a87990026103236cc08d0db133a66648453886e114a645c44d0892333466780970e1531be1f38cca8b7332f408181a30abb1cc466340ab8002002c05541fb8b5606e4230806d0b86330466a82c504c212c42ae829101ae333c07b8c690b7207ec66645b9811e111c03a41fb99aa03dc63485c3198209842d581b91916331c6378cb90b720c7c6648fe11de607ea637c2610b5631bc1868fe11e1632463708f44991706e423086c503be150a644ce591971157666a85c31982098416285ab05b618a43108cc3011a07ac0f78eb50e7a1ea40dc84610a86151c2ae8ccf0c76111c23b8ccd084a3e225b3c0ad035a32e40ab89199f4231a22dcc3850b86330466a806d096235946628261197216e45c589190bc217cc1b8812c8b73170c660806d19aa12c46b28cc5058a109421b8ccf01da18ec1b88cc7035a025c0368d65198a33542e18cc104c20e1c0dc845d198e2d9c65d850f1232108c2dc862118ae035c07b8c6896cf331c04b806d1aca331466a85c3198209841c381b9191216e45c5860b0be6330c1a58b669913315c1f18c688b7316e40368387012e0ed41d88c6f16f2047c28584ae98df053c48a811d01b5315e7dd8cb890bf0dc466381a9035a32ec42f8cb89897331c1b88cbc94cb1c4c6614a2784ca3352500cc81097d24ae17c864701f60a321c8c39106c224aa499c6070c0a2992498c3011a3524ae2e182df125619141f389209257170c16f8e1b049d2486490824e8723170c6e48390924318b414643918b86)) (q (ReplayFast.packedGroup 6 0x135465c84d31e361cc466944d58382053a267c0af099e331471c8cf3197d133e1c080b9079e1e4437580af1e8912be258810108b23f121acccb901de32f4175828105a23354258830d049a16ac0b48edd07e20fa46648ccf19960dec22483cf0f1a3a8c5d281431976134c66981bf08ca428a16cc26f197d09a607e8358846b00e472186e10f0e117c2328ccd19a621c426384d319a232e401c8e430dce1ca40ac8cbd03f7039c89441e780d60c9c336838b023e3984257410f82c6331c2d581e7198204e40878cc50502452c5d98dab040209a2087c44903f603bc65e80eb034201940338dfd021e330c3d280950e6208866698cd50a9a38220fdc5ab03ce33040778cbd01d6068403280f9198a37f466180831b55079e8a281e7046a043c39c416387e2333c0b181cf84e233520b1c06501de32f40d0844901d6058c6608317021e073c3878763067d073e0778cbd034201940a1813d09a6002468c8cd30df6024c0df82c7198a03e47ef410f81de32f40758449034230e461d8ea30e52050c09e8ba5039e13542678011021e066c38e87210ff21ad466a85ad0b2218e46a64163862e079c12b82cd04621ce47a78ea31e72002409e40f785020dda077ccd501ee332c6e08ccf01de058a088c317197103be086811104fe32fc7d58cc901ee332c66a8dc1199e388c66384b100ce37d418b80ee82c70fc4668411181ee332c088816319a204347118cc703f6055c65c84cb062e274a0fdccd502c6334407b8ccb0f7a333c1f68cc9021a388c66384b100ce0c340fd8cbf1bea03be0d684cb11f603bc3888cc50f220b44441829119a507ee18680f719963354088816319a204347118cc7009a07d40ab82211972162c0d688fb0e1e1f3c7a885ab176504460868cd504e209dc65f8cc5009a36a207bc0f702ae04347118cd50962019c1388277197e33140268da71c72171419a83d917a503de07b8cd50962043408882df224904460888cd308c2043403380f70372335425881fa822332e4086846302221c3c3b182d907223f7216cc10d1c46331c66a8281198a0c5c6898ee519a104460868e23198e335425880f700ce0b7c23180d70366346418b8110825b0fa4665410d9aea3cac1298cc119aa12c407b80671f5633240968ccf08b220cc665837b021a330c16c82db198e0a441ac8cd31972114418f8efc821b330466a812d199e3cac12984b101ee019c08682d51e6a3312538c31f18b21cf43c884cb1c6d20ce0968f2c821b33040f582c9051e116486b829106b20432096cf2b04a6330466a84b101ee019c3de8ccb08c6335c66182c903d629c406b8359037204360db81b31972334c6638cbb025a132418f810d106617842d586b70c6929c679582531982335417082d5198e3314076863b062a29c47558c589f570fbc6688cd507da0f8c66787bd19953d4634f85de9e5b0f9c6674f2b99823cac662816319a23cb46658cd719863cd60f582c519aa09840ab8cb9063208c439c87611dc93cb666a826102c6334416287bd0b5e333c1f68cc902ae32e426583191e693cae66a8f2b07e2333c1f48dc119953cae6608f2b06e63be2795ccd119aa1aa41b98cc7062a099434f89da9df3055c1984e2385ba06dc07b806719aa12c471180d7199611646e08cce9c47019c07b81b709620b747dc4d13835a0b1c1f48c6901ca399413a8cc11e561de43ab835b05da1adc31b871319860234796844505be170c3194cd788c603dc033809505b20b6c66380d706b20b340dc81b31972334c18f8d1902221c3c7748e230e6e32fa088c1110e5f0fa466844378696060a005c1ad00c20c7c0058f391e1a3d3c0078238801700240058cd6821b08e477c810c85d706840d182599972084e1948cc683d302342e18ccb00ca335406c80c50182030c05e81e918d203ec07b90a3199e32f466284490c760b0c156826d1dc20bac3ac87a91fb623bc66841e983d208242e18ccb19aa16ac06c80c5007209cc03883830dc21b8c3748ccd1ea209643978757198a0b0c156829d04260bac2f0913b0c760e1c6678437083909660808ccf04b2112419cc5c31995096607e8cbd0202333c06c80c5018200e42d5808d04b2332c19c8e430dce1ca468980b50596331c2dd85c1214a32e42698cd30d8a3eac2a150a58652053c08e90a49a27017c41c87931972067c0d18cbb198e0ca468942598202333c01c8e430b561b8478582590b86330212cc1e9059209641194f1b8202333c8ae80d901f231a407e8cbd22b6330404680c501863c6c665915f049a094412988390596331c7dfc3230656010278dc0fd197a03e463481a100be040466780d9018a03040c084d31e36334c37586e50f52245c6638cad0d8a18dc7df8542a2bf00bc06283dca2bb111c2248ccd1b92332a8adc1a105923992645c4d3191539d60d781a5197232f40ab8e7518d145663c38f1722b20c341948143197145663998707199616ac1e9515785c6119c0e4808102053e9e2258fa6a2ab036466780fb18d23d1466a51539cca33028a8c5e1054d004e0088013027e3be4119514f8f1a1e3c7518ee9027e003c119514b896233528a2c5af19a9428e03380f901ad1df61868329174a32e2214c06f01fa0594014816f01b210241f08ccb07023f3466a44098202333c07e8cbd01b203140608cc908523e4c37086eb0efa) (ReplayFast.packedGroup 6 0xba40218c6901de04e40b442e980860fc463440cd8e7a1e4466a804318d2008c66083f107ce0fb46688ccb199216bc71b84c70996033466940e38b5e31ba066c1c31971010e66a80231982099c06680e3197a06d40d981b7197232ec663831f05d2010c7518005111d033606680231982099c0ce83a5199616bc1e582cd198e058c47d43a5874a333404780231982099c0fd8cd3019a0f4466883d51f261e921eac08f0046330437086e51e2e361466381c1037a32e48068cba87a3008c660826703f6334c7d086e10dca3c5c6c28cc7038206f465c8cbb0992346442443a58046330413380cd07be33247d0803b0dc61ba43c187cf039e0b241628cc3198a17cc1d2817e839f008c6608063033a3c4c0458cbb037606f40e743a58b560f7c66483e519a23e2421284831e9a0f440fb913b0bbe2f541d243d181a20a9a066c0231982099c05881fb19a6114466580cd0ddd07ee0118cc1033a070c0e28cb91a7a331a0e7cc57198d05ce18f8cc6819b3c2c78b80b90046330406685ab03de08cc11b8cc303ca003c0b98cb9063e331c0db81c5197a334c40f84c907ca33420b9c0d10386334c22780e99cba3332066c0b1004633040ce80e9198e033466981c31a7a32e2074c1c519a6033622780bb9b923332011c0cd033a0f5478b80e9198a0a0413e8cd518d2008c1e880bb198e334c373872902e632f407181d303f6151c2a58ccf19a2191406980c1092e0f941f584251996332489d8cf082e706d408882e881d305cc072c0e901ca050e65e80ef18d1008e1ea8f17028606740e081bd11f632e468c8ccb027e008c698417387aa3c5c0ce81cf0ea61d543728729017631a40778cbd03a605cc3168cca82e703bc65e88fb198e05cc669854b0a9a33441f88cce82e7070c0df8cb91a3205ca316c1430b86034c068890904a1073e1718143019a073c3168ccb051a07d4698462d839e31a405d86e500be0f5478b8143033a034447d8cc7058e20cc3168cd50b560f4466984511e7200347e6483398d2053465f41cf87aa3c5c0a180cd039e0344077827f197a32fc4198cc303fa1ccc665806511f6331c15385f3199a023c226900291f706740e081bd038a32e468c8d9f19a50f560a180cd039e1b843a787ef017631a4077828104fe32f46628cbf07aa1c1c661883385860ab47ce43d5839e033466a8281198a03bc65e80e904fe03442d5823d0b86332c419882f1b8a331c66181c1037a071415385f3197232ec66985e1199a134c1ea48338c76333c1f883ed19a244ec7a840bb99aa03340e78763198a09f405d8cbe8ec703947a24143819a050c634876304fa331466a80e5192203343b1827d061a3c5c17488c68ec7050c634830d039e32fc01c80770dc23c5c1c8814319aa0c3478b82e9197a20cc6fa42e9836a06cc1744391838206f4174c8fb1971053607282c705d20ab45324143819a03bc14088c6821f32fc5d2870f0ec63b9466883e907e20fbc6658ccf199244ec1bd810f124503360a180cd18d2052c1c840cd819a050c0da8cbd01c6017c0e18cd30382331c0e7819d0182034403886e90dca1d5c0a6824b05ae07d46618cbf1c52245c662844b05fa1914667414d8296050a066c14301a203340638039007632fc66481f5049a092c34a8327029a345a0b1cea30dce3e820a1c1cf02c6050a491c63b089235320b1ccb9039e08040fa89dd12460fbc0b18cd50b4a44ec4ff49dd99ae277465c4cd783ae32f24eecc69039e038c0a181f5197e00e403886e11e2e335c0ce81bd0046346409f4163839e0fa466584d319a607146638163197e07d40a1492381de05a21c8c1cf01a60344127824b05ae22441c88ccb13ba32e465f80ef1dba05a40b18cc719aa29ac0e2913b1246334a4eeccc3038206ec0e1815b198e32ec6698cd10696131c4ee41cf81a235d46e08891039d37066e08df5829632e26e0cdf51b8235d26fac25301a2092c0fa81ce9b833704123813919aa0d6413b8cc49b83034443481cf839e32fa6bacd7519a936a617e8cc49aeb09ec63441439fba050c66543d1838607140dc8cb9106632f20a1ccd501a2092c0a58cb90286134c66981c5037232f46ba883282870344125814b19720c3412685ab033a050c3888ea30f221b9c6d48c6900ee001c1e84da981a2092c0a58d7586b2235a689c7110f22343626983d299e71b8478b817299af20cc66a4883862e331a419cc6904f6331c18b8c6901c606744198cbf00723cfc0388cbb0dc21b8c0df8f170f06334c0a1813d09a613240088ccb19a2170c1f08dc907ca33246668047199d20ce63480e3198e220c66588331f42334c37081bf1e2e23ee5d28cba8f7b31a413c8cc7058e038c3de8cbf00720ba41568cc303fa1ccc38382a7199616ac2f983831999220e0e485c31b4e0dda419c0e3033a030406884d308a201cc0c082c7199e3314322827d05f91ef60e48e3906ed1e961f08cc8804707f466181f5197e009c01187a50b8607a46868cca8f4b07f466181f5197e00bc01380230b5a332c26984cb19a6334423287310d8a071478d8d97219a040a39cc1fd198607d465f802f004e008c2c8873119a6134c665871d8b8616b623183dc8b230b0c66281e91e35133e05c80af058201ac2588381099e16ac6c0870704a218b41298cc3005632fc1618039198a01c43708787079a))) (q (q (ReplayFast.packedGroup 6 0x38cc66185f1055508e60de8021004a002c86b845901ae04047054229837a047408f832f0cda00b42de85ac842316f42e2866c837b047c08e802b039e09420a1d1510819043e01582c1037a043c12881431972047408f81ce8287009416080210016050c01581bd021e094430f80d70c3a092c1088ccb016a04141148083027f002c6d1813f19a6132c2a18cd10ab6156417a810284530b040058143005606f408782510c3e092c129861d0b56084466580b9015e00b400d87111d461e4437383cf1a1a0f4c003838106f6334c2658071199a33242a2854319a231a4285850f1b1643dc4488d5482c7333c08080fb198a3d14634410f8422332c0a181bd01720414005830d0612043c2d5861d0c3e073c08f84ad197215146698d13106d043e184830d028606f405a80af05820414015824d04a608a466282c3058e330c66385f106520cac3368cb9024632ec0b18c6904fe043c66a42298016369c1408cbf18d233540ce84af199d08460de81fb805a1c720e9c751198505161088144828706f416081050056074c231846508be332c6698ccd03f6094418681431972134c41b82119d4a21c20a1c02b037a0b040fd8251023e0cbc1948cc721c2050a0fdc1d30c4e16ac22f8ccd08ca334c2318ccb037a0b04082802b00160a9c66182cb198e0db4378830d03d3084465c41d3837a02e405782c1005a006c01080250056002c06b82a719860b0c1658cc5198e428c63481d30b5616ec2e181e919aa332c65f8e39061a2de41948fcd04f6048c65c80071e7e32ea0e9c62f05f209320e7c5bb218506f666082cd198e0b2439f8cc2837732f406c8cc503420c3400582750376058e0b1813c837704140c38d18833b094c0058cd5096206ec17a8fc482870b2c6614011835a1b9403080e3122e330c3708787027200240088793059a0b1c6608cc5033a31a40a18dab0e0e094c0d9c30d036506ee2318235199506ce7fa86e6833b07f4140835905ad06060718f9682bb06b40038003007204f465f87111b4e1e440a1c5ab10260ce2096c25f0d8503ae85183f681671e44664854f01c602cc6658065089223bc1bd829f0c6e0f3c26385ab19a6389c6568cc3198e02340d190030e46074a059c54f0166334c2258e0919a902ce1c6845b00da153c26f80e308ce002c66a83fd0c7611dc2128f890a7e02cc2858cbf0b5a16fc3108e9901ae020c38240cd81c6119c666842f088e11c2059c1c908ce01b41718cd5096203342dc80b2819b335413684b1041201b41f18cc92276033466391570e61033631d854f01c6119c41787530eb21f643d485dd08ee16ac6e4842e816731a4135807880ef118c00582d52296428a03ac2d51ead011e39e8f0b0f221b841e7800700ed010e0d68e64804702341568ee0801f2dbc1e6400b8086333c07180231982002c2258cd3001e31a40b981fa801f0334665872f004633040218ccf0016112c66981c5198e070c65c831f037232f40df8d1901c6153c700400b8086333c071819d187603ac65e800b198e07040de81c519723464669854d001e3344264813f0e221ea43df87d1106211c427584e91afe18046129080801f01d463480cd0259002e0218ccf01c6011c03a8c69001603ac65e80231982018c0ce82cd0df61ca40078cb90386334c2a681d2801f008c66080630086333c071800b033a0b3479c8f4f063e08e40078d5a8017010c66780e3019a332c0118cc1011602cc65d81bb037a06fc65c8cc719a6002c264872e80eb010c66780e30046330403a808b0002002465d81bb037a32e46638e3f02b901d60218ccf01c6011c0118cc1033a33541338075059a331c0e081bd197232ec086cfa10dc23c5c80640eb8086333c07180231982067408681b5036e31a465c8f2f198d038e07380eb0285011e2d580cd1996010c667818118d203bc65e83e307d233546648cd10a9e038c0668ccb1b92010c66780231982018c0ce80d1199a10bc1be84710f461e843cf87850f2a1e4c023840b059232fc2f0849f198506060c0802319820b341178229198e058c1c841818b56008c660818119a2335413383d10002073a0c0c0cd1996008c660819d07c23354664826700762254071c08f017503360218ccf0046330422480cd197207040da8cc7197a0b3407580e318d2451436b817384ce3352071c043199e11240668cb9037632ec045819d0046330403181b5197a03ac0e08cc7059a1bec3e68f391e6e070c66980d301a23e9c31b817319a2131c6bf83d30d6e327a066c043199e11240118cc1033a038c65e80eb019a134c66981c5037e331c65d8d19059a0c7c0458d5a82e70fbc66a8f91199103360218ccf01c632f4075844902e6331c0de8cbb18e606cc0218ccf01c632f40b98cc7038a334c2a6844901d6060463480cd19a2008c660819d01a60b2466183ef07a633243c68f370f9a1e8c295847108ea1adc21786370d7106ce0119145198105ce0218ccf01c632f422480eb0046330416691450015038e0218ccf0892008c660810d036606e40db8c691976334c66380e709a620b2066c043199e11240118cc10996033465e810d036606dc6348cbb198e039c41640cd8086333c0ce80eb0a9e3f2c06640438046330466a8265008503360118cc111fa23ec0b94043819a33540218c69004633041748cb90382331c071901285d3) (ReplayFast.packedGroup 6 0x32f204fc0e5019a330401f8cb9034e00146658105005a002c06a82e105b6331c661831f0696027c06e818308a2113427f8cd3199a108c312854480eb01d466240cd82e20014665803f00420094015800b019a0b74114811b04960c341848125095a05ec222845101ae334c36286d282f700fc65c81a7011604fe08781051ab5046e08d8ccf019a0b74114803f1972069c045800519960184087810500420094005845919aa035c0b180fb0dc23c5c3c98451027e1b14669411b84a6046c66280cd05ba08a401f8cb9034e022c0028ccb00c2043c2248f610eae335431d82ec823700ac08d8ccf02f61dcc71c8281197e0674634417b811600fc65c81a7021e033416e822900c20014665811b199e112437d8ea30ef9046e0108025001604460808074819b033466a40dd807e32e404581a7021e018411c40cd998e0014665803f19720084012800b05be08a406684450892035c6678d4302c6040407d8cbd0dc2331478b8ba5061a1ef2066c03f05be08a465c81a70116018408781050df63a8c088813c816704840918210800b001401f8cb903f60c64660400588c600140fd8cc0800b02cc63480dd1d461b9c3878ee9021e04b40028cc50162046a059c0dd0e221ea401280ef07ce0f8c1f48cbd199e3324668854f019a02cc03b8cc4800b043c0b9800500e104b612f812d000b001411840dd807e32e4016817b034e32ec090812301b905ee01f8cb9020a04f2055c267015639da08dc2d5007e32e408781050042009400580d72146036407e8c69197a068409e8d5b1d4600040c74111807e044204fc71b0ef2027a01fc02d04fe0b2c01f82d5198a0b7c660825d05c2331c16d8cc308d200fc16f8cc100c6046c65d82e1198e0b6c661834b03d60b5466280e502f60354045810f020a00b439a8f4f1e7a3c2479c82a1030611342f081bc84ff00fc16f8cc105b6330c0f582d5198a03941708cc701aa046c65d811f023a043c2d580db1996335413082f91f0e08ca0dec4ff084633320bdc03f0186046c65d8021004a06ac0d4855d19a500fe18e80250042002c13f80d701b200fc66381bd1982018c08d8cbb0116047c08e810f005a0a7c19c85e106b233341a6829b059219b42f8836d19860c340f58c590e6a3d3c79e87951e720a840bd83208537002c01f829b198d0d36005811d023e00fc663833906b233342d580db069a332a1acc5ef053619b219cc29f063a0094010800b04fe035c06c803f198e06f4660811f023a046c087802d215a18c42d580db0c6e332c1a68ccd06721074212848d21c6333c186844908e63e0c11b434d863a0094010800b04fe035c06c81bd1982046c65d810f089a0f2c0cf8cbd01de1b5c634432d861a0db214fc31d004a0084005827f01ae036401f8cc7037a3304031811b1976022c08f811d021e00b401586c10d8a19b466981ab053e33342278d890a021bfc3a7879906420a9c66186d90b5618bc31b8eb905da3312190c5e10b020df218ec02504fe06f466082e919a90a7e2f7833885371b04196836c84ff06f46608a2704fe118c665427f837a3304114827f198607ac2228063023632ec045810f020a30e461d846508be334c66681ab0a020e0437d8f390dfe3ad47888f370f3216c42d9893510e210341a684cd0bc639ea13fc11b197609fc0d5846519a509fe22281bd1982018c08d8cbb0116043c37f879902871114015846308ca117c6658cd3199a14041c08142807f06f46608063023632ec045810f020a00ac0d48229053e3c4401f844508c6119422f86ff1996334c66687990a0224d41c0834b04fe103201fc29f1e2208a408d8cbb035206f4660808b023e047408780250056002c01f85ab01b6332c66a82e905f2330c153829b0bc217cc6698ccd08a2140469542f98352043c082802d03d60d2c36c81ef0306113439a84ff199a3cf421185e105410ba6005826104ce33148518c6885370a9c2f885f30cda145c1c8403f804a008400580d7053e3c44114811b197606a40de8cc1023e0474082802d00560b241ac803f199a0be41538e97198613fc21b403f805a0d642d68ccb0452046c65d808b021e06a40de8cc100c6047408f80250042002c06b82c90dfe1e647b08f8d053e1ddc7888105005630e41c082e9054e18d466186b70d7e07ac1a5835d053619b401f818306420c742b485fd1e390ba6031800b0bc2103427f83910cda17c417443918d7e15121acc229023632ec045810f035206f46608063005a047408f80250042002c06b82c90dfe1e6414f8f11020a00ac6698359199a140449a834b19860a9c2f0837d881a0e04165435999760be419cc51308450be603185e10be60ba68488cc285930b246698451059716b466542c9801616b46658449199e0b242268ccc85930b2c2468495171618342a1429f8452046c65d81a9037a3304031808b023e047408786fb053e11242238ccb199a036c6e4429f8dce046c65d81a90116043c0de8cc100c608a437d80250042002c22280d70592334c6678fd1053d0b2e31786330bde1afc33642c98896333c080829fa2aa3312114c021004a002c114427f8bc20a9c66142399ec21de471941bd8042009400581bd0453036407180d708b2333a0dec2291996019408d8cbb037a0ca466381a9023a047c197866d061a022c0878239199e11247b087790056)) (q (ReplayFast.packedGroup 6 0x3bc033800b0176331431d8ccf08b2035c17083768177018c6658cd5096203bc65e80670016044416a8143199e035c66680e3089211941c08cd3079e06942a68e8f0f1901de0428cd5096203bc65e806700160b7c6c08dab10d20bac6618cbf00ee035c22c8ccf017618dc31d8da8817703bc65e8459199e1194669854d01c611147dd847480ef02340318ccb00ca335406c80f901f6331466782c3055a09b4224902480c701dc662806301f6333c07791571979018e03b8cc508c6335425880ef197a019c00580d705820b7c16d82e11982330c663826103d6018c2d582331e9e1d4c417863b1e59018e0778cbd05c2331c0d182db1986023403b8cc519aa0b7c660826100c60b0407283e7199e18ec417874f0f26111c05d41679b4a053a0b1c2c5089216bc70487a31e6e3d3c67d414388be0b54851414181de32f42a78fc0827f1124653412381de32f422484650441011e6658cc1058a038c222845f08ca33346698047228a0f2a023c1a5035e32f465c80ef008e31a46dd887080470b8c22f8ccd08ca334c1c0808f03ca01940718445000a002c61c8c3b044e07d40fe8cbf19860b0c1568e7500463d8479c8d9d0c763e3479b829d079a0f3c2f28c8b09a21334269838f19720d1c1094121835e06c412c411b88c6046a087c461021e046e8a58104821f118466283dd005e043c1298bb2821f0e14664803b071a3334455863b19a9041600580cd1f8903a63708f17174a00fa06ec5cf19a903366d38cbf0202333c066819d1c89033666a80d91b4e32fc13981b31f4102c6002800b099632e4194814e815f097c0728f5c815b32e40d68c56813f15ec2d34075991231a2023c4c71cb1004e25880e5198a038c667800b0236209466580b1015e32e400984d319a63f44035827b198216bc18c8047046d004e65c84b101ca33140718ccf0016046c4128ccb016202b4057807519a63f4422b806b19820ba42d78013229e0f3a03accb90962039466280e3199e002c08d8825199602c404f80751a1a01ac2d78cc0813f1e343c88ea30dd6368c0018d4480eb002c06c80e3199e12c4072807480e70b447ee8ccb049a0dec2d5806b0016335403984b10222333a039c0e308923f3201fc6ed197500860038cd308a2332c1f2813902cd001e63480b1016e02e4010914b00163b8c003402180d6454a003ccbd18d2331400384450016035c0108cc1007e06ec63480070f7a335201fccbd18d2001c01f800b088a01863628542807f002c7334021816202dc05c8e64800f0b7c1708cc11aba331a002c02d000a332c04f8cbb0242048c003844508a211342248cd3199a333c2878423083617bc33686bf0906374a003c13f019a334c07480dd00e600fc65c810f020a001c0a08cbc800f001c09f80cd19a603740778c691b76001466580cd19a6001c0778c69007e32e4087806100e604fc06e80e9200a21c442f8ccc800f001c66080cd19a600840128143197a03bc6b28c6904be33120a1c13f01d2033466980dd00e600fc65c810f020a05060d0878a827f046c0398007198200fc65c810f020a0b8416d8cc7198606b418f8fce8237039408d4073819a334c03980e501ba046e16a8cc480e70014665803f1972132c66880cd19a601cc0d081ad197a04946634073807e32e40038cc1063200fc65c810f020a01cc0748d5a80e701cc04682db198501ce01f813f1971001e16f80cd19a6037404f8cbb0246048401f8cb9021e0414015800718d203bc65e81a1039e03a4128830d1ab5001e0028ccb007e32e403980cd19a6037408781050056046c00381a1035a312a092c4650d8a365a08dc0cd19a6027c65d802d0016023c0008ccd1f2e1174287841b0dd614f421287a91f85001e0308d5b0dfe1bd41868791000e09442d5881280e7033466980dd013e32ec0028ccb007e32e4030810f004200940058ccf0522115c65e80d7034203ec6348073099633442ac853d0a1e333404787930dc2058c66a4073800a332c087807281bb0084012800b01b2038c06b8457199d03360668cc505aa0374074c02b011a023c0748cc281bb033466282d5045200fc65c81af000a332c269810f020a1e2a066c03f197206bc0028ccb09a6043c08280e50f1600ac046808f198633342f982aa813f0014665803f19720184087808b034e050c662811b01ca16ac04f86db19a5027e06e8cc7004a050c662809f0042002c072812501ae0334660803f000a332c65c86c502f611240a08d4318d232f4196881682f7037466386c50286331404f800b065a050c66280e502f503760a18cc5019a330401f8cb9063e03720a1c0cd198200fc65c81a7021e009400582d5045204948518e6518d1049601f8cb9034e022c0028ccb00c2043c222845f08ca1bfc6668cd30f220e0426983cc823700fc65c80cd19820c64662809f019a33040028ccb007e32e4010802500160374663811b088a11240a080d71a8631a440b8cbc8237331406e8cc701ca00fc65c81a701160014665810f020a002c78684d30996334c6688cad219a191a06ec09f01ca0334660803f1972069c0458005199601840878021004a00ac005811b0dee3d8441680dd0f2a1de42698cc319a6050c15380d70bc217cc6668381081a13fc36986b706b5046e0028ccb007e32e401080250016111422480d7199e03ec6a18c691aba) (q (ReplayFast.packedGroup 6 0x36471c8cbf0072010c41c8071001233ca021c00d18d238e465f80390026008c65c8101199e06b406c805f04a60b5c66189170dca0602000c00b001a31a4000826b04be013c65f81f51981000600980d9001a31a402f80231972331c0d680011e723d3c3c986e10086330418f812c8087002c0118cb9198e06b40068c6900be004c06c80010f261b840218cc9008e00cc01c8cbf00c307d400980c3017e02f40068c69000a09442d580311a1e0e146668ccb0da23352023c0231972331c0d6800d18d2017c00980d900023c4a021c00d18d200ec02340018016331c0118cb9011a00040048cc3008632fc0fb804f19e6011a027c01301860034634825304be092c660404780260364006807118d1010e663800d18d200240118cb9035a004c06c83170085002e0058cc6808704f477a8ebc8017010c0458cbb000a002c0c34043861a008c65c81ad002603640068c6900be3ce47918023197200140058ba51f6100a60fa8d168047004c06c80bf017a003463480050016053c18680290046332c0218cc5008e3304194832f064e331c16382751fca1b9c37487610eae0d14176804f197e07d468b8cc901ba0622027c00d029a31a2023c023199645140218cc5058a0034634825f0046332c002800b029e00a400980d90dad010e0118ccb000a002c0a78029061a004c06c800d18d2010c66383291982098c7d086e11e1645141bc40438046332c002800b029e00a418680431982451400980d9001a31a416680fd197a068c0558cd48087004c0068c69000a002c0a7805f019a16ac21487751999008e002800b029e00a4186801301b20034634805f004605641f08cc90086040c7c984090dc233347858dc90b56335413d8047198e3f843ba8cc0808f00140058023001a31a40a7802900260f840ac8043020610246668cd504f637242d58cc901b23e4c3708f0b061a0ca46608c59222e330c1678cbe80870f94011c013001a008c6a1816e8047004c006804300463312021c00d08ce004c17181dd0205008e07e816e8027011c66584630026011c665806d0085004e0328cc3012a013c0238ccb00da004c0118cc1058a003463480e500be002c0308f39011e333422d82db01ad0196027801300463304162800d18d2039402f808d1e7201860068c690026008c0578cc08087002c66a84b101ae0b8466382db1986003463480130046330412f81a3008632f462c8ef316cd013e0308cd30026008c66082c501ca0034634825f009e02b46638047199601b48a5873080c3004c0118cc1058a03940068c6904be013c0568cc7008e332c036800b0896113c6678ccd05c23c9a027c00500160182023c0050016013c05b804700c300a40a7404f804633048a28013058a0034634825f01ca1b5a023c0130046330400680748087008c18a8cc080470b7c0118ccf00d6335400584b11ead008e035801301ca0034634805f0016335425882790c76035c222804308c6332c011846508be09446698ccd061a0484047804719720ca44c48cc6808f134c0a2887100060192021ccd500860f6c66540438b560034634801308be187c6668f310f1e1d5c87981d28027331466a800d18d2002c25880130b5601840218cc100d604146d38cbf008e332c088804e808f003408d8c688087004c258800b0b5e332c16a90688027011c009800d00d2033a009c00d18d201ac6608069002632e466382cd008501963c886eb1c85018e766824c809f08d4667404789620034634800b02220b5466780d701c6118c22f8ccb199a3cc43c886eb009e01841c18039197e369c0238cc080c30034634826704e633046d38cbe809f002c2588111199e0034634845f199a118c6658f310f221bac2328cd301c6011c66085c1009e4194038404f801a31a40028003007600e46648cbf1c7207d468b830d064e07a2023c00d18d2099c7d0400d80ee16ac006804701763312023c00d00ee16ac0318ccb19aa12c40778cbd00ce001400580e5008e333c22c83ed01ae332416082df05b60b846608cc3198e0fc4130808d03d6068c6688eb514e2059c65c4047801a01dc2d580631996335425880670016112431d804705be035c22f8123199a1e8c1c09136801b335407c8cc504ee01dc0b18cc10b8216ec66a80f9198a03ec667863b00c6332c22480ef197a002c0068cb9028238243d38757105e4294663400d82c6330466a80f9198a03ec667863b00c6332c22480d900ee16ac03280ef197a019c00281a100c238243d187a70f3e3cdc3ab83cf027e0f4c417800d070233246638793199a013c39c8d0e80c301dc07d8ccf01f2331406c80c50b56018c6658cd501de32f400585470a9a334c0bd82c700c2331a0bdc1a1089201940bd87870f2600341e7417b8c763d220b1c0631996335407d8ccf089203e466280d9018a030c03b85ab096203bc65e82e9058a060c0b1407780c6332c66a84b101de32f403b8cc10b5e05ec06180c501b203e407d82e9198a333c0b182c50892060e0a08d2d079505ee0318ccb19aa01dc66085af096203bc65e8067001605ec0238cc502220b540a18ccf01ae333422484650702334c1e78e871061011e660806319aa12c4033800b04c2060c06b8459008e333a0c1ccd504c2018c66585af01de32f416d82e11986331c0f78eab105d05ee0318ccb19aa01dc66085af0962) (ReplayFast.packedGroup 6 0x22bc1178b0d0c262c54342814d160608dc4e285d30d42206c3378967148e05040538ac70136311c09642378cde186417b86471056444c23390d31a923a4c810423585f6444a117c22f03d22ba2117c14d16062ba41178e811642291c7fd905c845f3a4c5238235163e2ba433d822f0c262c5211acebf162a08d43438236846b08d411bc68f153908d65748ab30ce205345818a470c0e08cc62a8b20846714941ab8e68846319e4117c5cb0c0e1422116cf4d076618bc23c903e845339c43008f4d158d088607e8ab284271424350865511b5084624981fb87fa3d1c1fd41f789323c6403041a7834e2c720f7cf530d42069c58a41eb8cde2c740a68b031d02180428141e9829a2c0c0eac4e503a732ac58f41bd826a0ee426040b78c0202da0d8c2e32061068e5868e7110ad05360a68e8b163d0636339874082cf245418884be829b13e4574816715b206c4590814d163a138c0f0818d027205b404289c50bb623340d1881a831b138c24d81b1164219dc0c6851b09b2068c3db416783c2059a0c4c3a70979059e0c684ef031205b40e181b10ace115c0b38544831313bc04281b1164219dc0c6851b029a2c744e285db0312159c2338802837741d435041b3847e090431741b1831a14bc57b8ae9094240e4337851b0312259c55981af82ee41620d6cf4310b1069e2ea8f4d1619068e74081891849067662f84530df90666301875a831f119c2b1418d89f23eda0c4c14d030740d458e418188b200220bdc3750ac5053627c848f029a157a0b9c1db0ac5059e62f8c5b094a114c765414d891e05342ad908682c70bdc4e2415d8d2a44d20a6c8af116604842b341458a6a14cc75c86c50d9e078c1bb414198f6121447383b30afe086c0298442827f180c15c40df8cd60c1c0c380de825f04bc28a413d8c46035c29c90dc8277026c73682be823b0474185412d8c121fca092c57b18f5048e2fa82db0c6504866b2864682370f1c709400f845a08bc34385b50c7a0dec2248f070276003a087c335066e0b74031410d8d620c0440740cf8a923cca011c4e10045033606780cc820b19a418483071f31008625284152202130a009c57b0042027c43e81f700a6004a081c83b0ece1f0c32e83508203061c0c681bf0a2103c607880a681fb1ac43f940f98d221b1a07bc42708563c82021c297008503be3ad86550b2d03a607b833081cb17a46e6834e81c71c9c0cc40a580a2029206ecbb1181d033e1328866819b219c1318257191d02fe01780bd85b60a9205dc4e70a1102e63f28598816f11b431e40b58bf22272058d0db1ffe1c0436a9048815f18440ea40ad873e36ca055c3bf098501de2bc905080eb19443268740809b015c026816a80e7110c21f8387084501c604b845d1abd001e0038d1119fe0ab4685406d8906110a035c51d17d901965f98bd117f90186331866b0669017e58a85cf163900a60358028809f182462740478c12026c15e40438bee40ea01fc5231b5d00ee2ec89fc80730a5c875403389c6008e24d839f0969008620a85f48027028c06180f51d620a9a008c6af0ce64232006c6690cc20cca005c44b03621e4a004c2e11ad5001e0038e1f0562379a003c2b5055e378a002c1f51b4e09f410e906310d5000e315863308be17d2000c023197200144418005061a002c66080231972000400980031c7232fc2c88cc305ea0b5a001c005061a002c660800d18d2000c00080b90026036466281030586001c6618ccb19aa1c1c26785ab199a06242f98ce8800b008c65c800d18d2000400980d9000a002466282c7198e33540748f448013002c6608001004632e400980bf017a00346348005019a004466380091986164465f8e3903ea09f42e08323007500260088cc700163304004802319720034634801301b200140fe86ed19763cfc0198039197e09f410d401180260404667800b198200240118cb9001a31a400080b9016a03640ae80710dc2004463f400b800200141668cc7007e008c65c80130012003463480d9021900260068d7480070004009800d18d203f466282c5058e3304663800b001209ac0018cbe8017000400980fd198a0b1c66382c319860b1466080b9016a008c65c80071996002c37091590162134c668812519a5001e00082c7198e0b0c66182c51982004c06285c31f7e1cca000c0231972004c06c800d18d2000405b8021000e350a010c001001a010c00981030046008465c4043800202dc0118cb9002603640068c690202333c003d153000e332c0068c690896334c2e1810e800f008c65c8013001a11242288ccf1a86001c66940038026030c0fa8253049a1a5405f80bd001a31a400283231a2e09d466480731989000600980bf017a003463480050002010c660800304a60024191832b04ea09bc6628cbf03ea00ee014807319910026129800d18d23b6c16c40038006008c65c81a71976000400286ec800700040218cc1008e002466280231972004c06c800d18d2017c7898033000600ec01c8d5b199232fc1868060808f0014045803e8087000402380430dc1011e513800a80873c5c0118cb9000a403401f400b8026036400689188013008c65c801301fa32f40d080d9001a31a402f8ede8003008c65c801301b200346348cc7035a000466081731a7900060118cb9001a31a40098001198a03f465e800b198e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c2c140af802e02ba264c017116d044600b81108013005c00444c7802e2de2260c0170e0112be00b90ee8957005c86e44a3802e444224fc01721a5125600b90d688ef005c36740b1802e02c223ac01720fd11ce00b8bd288e3005c7da446f802e1b52148c017052111ae00b8eb888d3005c74a40d7802e035a22dc0171ccd00c600b803088a3005c730444d802e2f12225c52f0e591126104804688130a5c1a74239881216342c98238888f005c348862721b9060e1cf81830c9e19447108db284eb09d47734445860219f43fc443f80563e9221bc4150d961452217c6b30caa3e7c2e588da872b35441ca80e1802e0382215cd47016d10a620a872d0a2a12b40c344278a5e15821a7c0f906aa0d3c32d85e888231abc73e440d875612f21a1c3431ac2358a033c49b0319005e0338016881713dc764406789f2019a034c49b0471019e034806703c205b21f2c7b10bfe17241f241838c0a060a204c58f0e750fa6302856b21e10f962b58d9286a30d44702424b8ae2092a1eac4e319c90f4e3388f3a85b719e433e89d6840717d416d820287a30c0454b43cf877a35da1e6c4f310a50f2e08b84bb00ad0e962bf81f50b450db65338a6f09c629a20cac36d032a064c69f436d8002064467a4327a0660db457841e7864e0e0c0f343938a1611741c943a38e121e0c1d143918ce219cc5e4438f811a02240478d06871b0a6c26043838cda0e0625684ab006102ce1ec80b300610dfe27184e713f9046608c8e1286fb1b1c2b081810abd0dee35586b117110de622f8d2686db2c242938ae286bb161c2c4829a86b73ac43c0872c86b30d644a585cb128d0d662e685d9132d0d0e18c834286a30c646c1404b80ce012c883434d93960834526434b95de138c56f4339985230c42e48c20865f3594363432d93aa276c27389d0864302340448d04863f1224323843f01e601520bac1751c0612fa02ac43f00aa10ea18eca8714fa17f460c430b8c0e181451c419d89e60672090c4f9091e421c090855e85f3117c0be42eda1f2199c3a142eb84760a22174c4f318ed0b662798c6085af17fc47542cb8d5e1ac455542c98ce217fc07e42c7837e062a160c49d02ee1ac400887410a96038a15fc46d0c850af622f841a857317dc00742b5805a007c09b42b182ee1274156c8a71d1102760ca809c855717fc56442a78766004a150c2df04a10a7e1ab87fe853b2ec45ff429b826604d4018427f829237fa13ac6051fdd060607f818084e71044897426f8bee17a2136c5ff21c906a60f08baa813b06a404e426b89e606f20a1c097028507ae34c81ea84cf19e4847426180ce437a11cc6730cbd08de18490a6845f17e4787422d8d5641ba114c605173508863378efa83df1ab47bd41eb8cee2f9a0f4c307201507563378afa80af015c76341d383ae0dda0d3c6631c79068e241904e83430b741274183873e139c61a40f78cde139c24e88151fe21f2407b850482c72fec05d414d8932199c7a584b4820f1b7405b40ad8ad6008c2e48f630159017e2928c8c801f05345818ae903aa058c0078b2119562c7c0a68b0315d214940f58ac703a63752007c23715d2058c0a68b0309ca19ec749800f158e060c0d0400f80be003c2568163163a22bc45981070bb617544e280b1161906860e985088307058c0c1405f95d219ec0a68b0309ca058c58e903915ee128402f8ac703a607bc757881b1046119c3e187d71cb61dc46b783ff03463acc56c896703221b7a02fc14d1606058c58e860108da08ba007c14d16062ba4272866f02c62c74459800f0342017c0d385db0baa1a440f489c5161a15e433690270442146c2a887d31d261fca110ca9d01f20d543138e93156644cc406841d0eca128c28c41a1801e2ba433d814d160613940b18b1d0d42208436e90350c79041e0a68b0302c62c7457484e50cf61a8440d866f0c020882007c22915d219ec0a68b0309ca19bc0b18b1d115a22c42368ac703a607bc40d88230f5a1f5c2798ad909361b7c6728045001e154c28d88d1153a3a4c559810d06fe041c125812912cd041e0a68b0302c62c7457484e50cf611b456381d3162a07a4284400f829a2c0c57484e502c62c7433d846d158e07bc40d87ad09e62b6467281d309361b7c02288190f6a208436e87c308de11ac45881c90a9a135c26c810706f606840078a9d1ab60d8c160822d04720ddc73890fe801f058c58e814d16062ba4272867b158e07bc41086dd0fda074c0078b1503d209667498508801f2c7445688b1049616dc0c1800e849715ac2b986c8845f05345818ae909ca19bc81c914715ed08a6574867b029a2c0c272866f02c62c741178229088a189c2328b1500be234446c8a9d103620843d687c30dba02dc5638ecf15b2126c36f8ce5008a08e42b5810d156508e65638ae902c605345818b0d0f2e08b472d8af6845f2ba40a68b0309ca19bc0b18b1d0c522c5402f88d910363a4c81a87f28453058c317816303d22ba433d814d160613943378b1d12ce3a4c5238509034e17545638b0d08da06b20f4c2291639074e0d3805e82c7074c1178a9d029a2c0c0f48b2115d23db4233833d02c508be1178ac703d22c843478b1f0cee19bc0a68b031d02291c096883b1fb22ba2117c22f161a0506415814082c7058c32341e9846a07a411bcc55163d07a657481e91166) (ReplayFast.packedGroup 6 0x29e43f9883b07e615741959057203e1afa1f9ca11072e415c15a4359807602842f284f302a2191c17980d3029618d4862806106623b3c25e8dab073217d41ff83590aba0cac1f985e70d5619bc40a86d70f3a14942198a73013626321acc6990cde172c2ec8359072e27b44d586ab009d054632288d706ee125416f8bbd0662054425f432b93fe174c5ed432380760284258864306c60d8436886c3018a183c231845f0b820bdc415808505160fdc146832306561a9c0144643814200ec25885e50c861b2c32382fb08d602bc23b845f0b83170402a8a788d9712c424984850c36184453c85c08c8700ec05085e501a2030446b81d7029619140308331049a00740158ecd014604dc3498edd0886170418583f30bcf182453b85d31351170633785c10aba1aac3f982ff20ba2bfa2f2c2f711ae0ddc24a82f105be3be224ac4b10c8e12541bb45c38db6381a2e0ca11072e197415a45598bca19bc3f9883b0ab21aec2aeca230ba6305a2acc66f0b96176450883970ab2282a1f9cb990ba627aa1cbc5cb0bb228a217fcae5056b1a642e5888c8473174c600403b8076028432288d70db100ee05086cf014212c4090803a809713bc628403b81420fcc36584b10c8e11ac0a583310b861a5419a83070612431401d82b500b2012c1fb403b8aba0fcc01d80a10c26179436584b10c8e11ac0eb814b0662170c34a833505fe4314030860b1d0219bc76e81651eaa01ec221847314f20e5c1ff85e70c86170424d82391625179e33787f30efe1fdc372905d001e179c57f46e5801e179c57246cb8c2a02821f9c6cb06c2052c1988061218a170c27983f28dc713cc0b446c389621b0a370c4a522011b6e22e84a51c06145a365c6cb01411b5625886d48db312c430b84928daf19bc3f9883b18e91b5630b80d68da7030483046d186c20d7c24946cf86c21b2e25886150d8711ac323436986d60da424946c1894a19b235fcbf10bb2281a02ec3b900b90fce25883f31efe0e9c26346b988a2131a25cc83b107a1eb43dc84b909b627ca332c3c519ed124e240849301ad197e874883a8cbb1aac337865b901a398c82b465187323392321c9f90bb22f2a01dc03b0c72176431ecbb5178518e64f984e513e918b60a583308c3f249c63a403b97aa138c273803a8bcb19dc33d85c197c217645024599877e12fc25e83ab05350efe253845105360efc26244c39fae003a02bc0570985157605082f711e513761e2813909b90926252855c83bf08ec14540a18142422c2f281df0b3212c42e0824883bf02840ef908a8bdf119446841df8d3232bc05085d5160a02842ea8aeb0142175433781df156a2c942f785f18c0e29222f7c0fd20b9179634c8cae8bc71ac47fd45b9893608e203ec07d0511077e30e85b88013077c00445df8c1204ea050c0a1161d170631384f68143173c0508b0a87af12c40f084f9010a05b40a5859908b61c647f481610e560f5c7a3459986be0bbc43c40a181421a6425885990c4e18a41b188d10a6a035c0f18caf0b7f0bd41bb44f789f2152422d84f68b331a642cc8cae8b77159c2b0853108b516c61af82d506ed166605082498d2a09042c781e1096241c412484f9010a199c144805702dd16461d3829a8b1f0c2486545738c52189c06b45718f5a393a2aecffd1f6504f6292866f02790926042914105de09042b985b2827b393c2c787f281071aac3568c1a80fb189c83882410d2a01f4041847306660cdc1b481d0814304f458785db0b32286c2ae8571141e19bc2ed89e10d6220343e0875b0f721a5434d869f096216c412489ff0b22243c5118a0906c6234429b85390a3616ec06b850303ee27ac3368273014211ca2d8c6950bb61a6c34f85b114460d8c46883330662146c332813913fe0f1426e45b18bb616c22dec6ad16f916662cc8b0f027a16e457f8aaf1626164457245b38b6642fa2dcd07104821a54258836311a218a489a88f106662ef484b846503863aa423980d71c4a02847c44599961e173c09e8c011b361ab433785f70d3e1664349836311a234dc28d82ef1db223722d9c3db0c6104f657f8b0f0bb604f44f085a7144616c64ff85918d3619bc2c845a78c3a286a09ecaff161e04f404285990ae712c42b945998b9e1a6c3378b7b182e2f6c2c8c5251c9e03f42c7c6391ed904f62e7869f096218744c88b7b0d621a4c337836311a2146c3128a770c06203446e87c103922f6c1bb890f05ea04f45fb45738482450417782f50c3e15cc2c6c36101ad160e11f8713000515ce258828b06620bd40a580d68ae3176c2fb8a1c8abb264c2ed89448a4311b442c410386ae433c29081770205156e26f90c0845f0a5c11745598a4239a22a7c1911015153630f862101ad152e46886190a7211ac25745498a6a219229fc297001d14ae17a82ef01ad14561b1811106ed14063ed87f51c2113de88680d682ab129462d8d870a5e0552055c0ab006113ae055847289d336ac2fa432f86e60cba269c363006e127a268ce4d0d8d133e17d847683cf03cc0534017802e079a1e5c01707950e0e00b83828167005c0594381802e0e021bec01706f90e3600b838c86bb005c1ae4057802e015a197c017065d0a6e00b829a8243005c090427f802e09fa06fc01701bd060600b8180828b005c0a2413d802e04f2082c017020901c600b8070899b)) (q (ReplayFast.packedGroup 6 0x16c075410b80520cca075c4b1020a18642c8810a8083001401d86190c3612c430986930b4219a4020833b06d60da40758646867712042d0410f800a12c401d86130b4619a42bf8bb30c32042e30d8693046a0d8c46880d703860cea004c669021d001601d80050012042c1db87471d02118c0f583850b9e2c6c5738305027a2c02182c3b709da0c121c2c03b0012042c1db80050e8e118c1db87470c3d0c1625885a9060a12f2074c0e902c90d1e3a285a9060b129c25482e083e30edc04284f3102215f42d0410b801200ec08581f10b9e0c141c28ad6860b042c1d281f10b9e00ec0858747073229145738b1b0c06138c24d86ab0e7507c601d810b0e8e0e640028adb14922c9457586ab09c6126c1d98ac90c121cea085c0050da2042c35f8ada82170024368810b0b9e003c5738b1b0bee19741eb8b0082170014592800515d6138c0078005149217f4575849b0da200ec0048b17078207ac186866f02161b9432e8b048217003c2b78a49116a22e452f8ac9031a39ec2b2873b1b4201141a381f102160e6c18243a5807600241c2c57b0e8e1a541208be9070a08dc1d246c388da41ac816864088c71a541208be908c63c0436146e583460ecc2418dc920011b6e2588669061211bc2d2443d87ee3724020843d018a028a368c009000a00ec34a824117d2118c780800900761a5412086c3896243ea35fc5cf15ad187e72f800f162e15bc5248e810cde159414b8ab48b6717dc3018a8089931aac3568c2287831aac3568c2c87132b24007840715f1080e17084c90712080a1d2c4b11aaa0b867ff821900610746228855e801300140e885db0ba6002458b41d1800a002430f40db83c205ba004c5e503a200ec00284b110d60ea402d84731e9a15e434a821b074a0f041708be9066642741ef80db0012106c285816085c31a5412385b305c20cca321c153034d18e606880c105f9074600281d10c4340a430fc9c70b9e270a308c4710c860fda006c00d0b4512e633c8a8287c326bc2fe8a2a86ff030c06a849683a300ec80d800500760dfc23485790d2a074436d85a286ff2ee42ed833786fe18e20e8c03b0d2a184430f862108d20eec25883a908e62fa406d849907c20f6c1e28399066e2ef409c81d10d360d540ee836f02de356409384b90d7627e46f48a048c3f00ec0028469077612c41d484730c221a545f483db1e023d62308c03b08d20eec123821b0bcb355401d446990d600ea1e0c695074a118c5f4400588d2450c01d8469091e3f9c11a86c3000a0f042e0c46502f50f067e484b101ae3e2c0ed8523213a3b541e0841a800b08d47f384b1020a1a546aa86150daa0d8400283328abf0a6c86a43c18a62158a02bc01b0782170486484b10b42199c33080568abb00342d0446988d212c417b86470da217922acc4b108de13042d0438d876e13cc1c644818afe093400644698dca00ec37383b70d3e00ec35f86e50dce0eec2af85a30b220f1c3078187073212c411a85590cc615742408469015e117c28c8e810cde184452c87f31076187c37689f88c2318446a4873a8c5b417476089fa8c23127424d8ae08abb00ec37286e70776157c2d185910c1e08d4258855d0c22035a307c3610c5915762ac866300761b9437383bb0abe168c35f85911f0a0f1c1d484b1061a10747c586d107da0fac198814b02f238942a183270ab91566372803b0dce0eec2af85a30b22086c1cc84b1020a08d435f855906660d541af81d10c1e3a6424c8e810dd6420454486ed0e7627e2376c5d316351bae33787ad029a29643f9455f8962157c0a484c08dcf08d425881050b4216a433386610afe157c60a85bd0da20d7c0e8846307ed1b9601d86150962041411a86d506c221ac1dd8d550d2a086c1d283328db70f8c71d8be88db329d42738a588d9f261c4c146bf90561afa365d09301451b0e63d86610cce0ecc3a3848511ce3d347c58c1508c63c1235fcc7b0afa198433383b3090a239c25886bf07fa38ec2c782608d7f31ec4738f4d0962157c63d857f0afa12147a683b30292056c01886a79e0a014c321cdc908790e3686484b10b42199c2bf838c8abf19a42af45e7825a41722e0c4b10b52168c1e084c08b7b2ecc1994591874a086a2afc6610ab115766da8cb31ca23854717827b1fe5156619b8335074a42ba246d0410a850f3e86483bd079e16842bf829a88fb123423e80d68a831a4c1b584dd8a6a1b1a24ac01f0b59118627d804907f90fce24784f91fd21c647a384610abd0e5e26f849920f90d667f583b11b9230ac221432b89e6316c2c88c5e8653126c29287bb190a325409381391a490ad636980548243149435580851f1e1fcc79081c90f6e119c0b684dd1fd1028605081510a4a0caa050ca110a4a0ad201dc0a1024200ea191c3970ab90486258812085e7078484342918d6216f211cc29106ed054611c8a0e80c7172c2ec89c280770284191806306be0d8401d82f702a21b0c231818189e63fa20a8c4b108b2060406b80fb12560a2c194823b02ca04d4111403b80c60d841b18355064600ec05084b10da21b0c307846508be3a047f586fd14f21562031c3230076028425885e509e6054432382f305f60d642a5847711a21a4c0a5854100c2018a1acc0a1064600ec2f284f302a2191c17d866f09620d6423580af08d2117c7408feb0dfa) (ReplayFast.packedGroup 6 0x10f202fc05f0002020c7388467090619bc5928b0515d60eec70e405f80be00140008b63010639c4233866f101a2054731879d14922b244b48b25013610c41c488470339017e041800108ce1654241869f00bd16563378a4915922c3c56d800b12d1163e2fb88988aff40bc4e34433a1162c3a191c4910866111a02fc0830002001458783230cde003c5828aeb153e2b6c592856d0936017c2928551061e1f5221ec5d515fe2b947b68b1286fb13b4258869106fa10ce29a862908b51016297819c87772c141dcc4e515d50eb633d867d16810e163568b1c864719ec33e8b4485ff05bc089816c858b1164318408380020f042ea808284732ee42ea817283130b1466c41458762110a02bc3b909e601ec1fe404d88a213cc25f84f303120a6a01dc67d0cf22d4201cc921051500061918001007612c417b8619009a1c5411a86470c36198424f82390955000601d80010c320512000c0010646015c01c838509ca0bfa02bc715076e15fc02b85a8870b0004191826b09e60eb21acca2519be33b46c84323809a0504002800102760c8a196c6b10d5a278a191c0050cde02842e989b31a9226ec749800f137226d43ad849b0ade1112050c0a1067a270a050c0050142275a0b9cbd50c7901360008005027601320a2c48f0962191c235814502e5061633c858e809b00040264147830a051c0e3414d810a10f201dc0010076123c32385c11f150136196833d1386172c4e0403b809a0e3401d404d80020014026813b064501360a6804c84d712141ac404d809a00ec1db85a90e2a15fc333826a80af015c10d426b84d6086a026c6ab000200ec1c28a7900990eb653c832d067a10cc4cd4385890a3df47f542c38d5a2f3c2738c0884533f4c56b4203927e17ec4a4415180a61b2a01dc03b029b0014000813b810a03b617b828d1ada0a2a01dc0011d020014337803b0142275c4ec89cd1b7e2672050c0050ba62a6a026c32301421b5a01cca1102a1005e00b8a530bf2295200bc5fd0c0e2d4a005c39f10b1000600b86131d023d346a4800f0c2a42e4000866f203612c430980051e9a21ac1cc8d55041216ac31b82530b1617743f7800b05ee185411a86d5016220543d98fe70d3e0eb4101814d0709002e3378a8f12aa22144408a351546026c33b88550fe604ec02380ed10760b0c63a800b0d75005e000803905ee001404284f3002e0d24145823d0446006c26a804c808313cc62f4039808208a43098a3b001e0014548866f15be10143b78039154d08a61dd89630082256400780010b2a08a21ddc613001e1ab4020866f0bca0eec5218ac3008e290c14b8aae87771794002804114f2003c1dd800f0d5a19bc40682290eca28e456680391549179600085958412164617b834887771ab43378a8f153220543d9803315250e3e35586ad16bd010641580018b56010480d8f4d0c2a184c4358d5521720e641dd84fb0236086c7c281e5071e0014000899b07af0cf451a40018b1618dc000833d07ad101652c8bcf0d690f5e0028a911526352474084e307ad00062ee87f10cde003c49c885d136e3a044dc809b009e0004202812902561b32020c4c30082164419e899a8b23001452985d91339010634f80408abb078437c4041865a0cf4020859109e610ce230821d0cde27040078939136e1ab404d86b5102a33f4390879d0b2a10cc1ff8407137a12942ae8c5a8b230cf44dc800f0cde1ab43ad87af138226dc01989ba88c338ac230432d800a26cc2ec8a9880830104309832d0c2a3ebc17d86d503ae3f5433787f3107600ec19e82d9139618b44df4041800a17943378613065a20343fa80410b223faa01dc03b22310cb635586ad145e020a01dc33d0075010630a8faf05f61b540eb8fd5000a1a642f58041065a139c2ec8b4c8bd7001459b85d913a101062f286ad0cde00142f5839900822a322f5c66f0bca1ab440687f5090a00142c8843a8bcb00145a985d913b116461ff89030bd60a5c595458f8cf619f45a1455d8a2e049c0b8819a8ab3194c5b14533852e146c1a744f7801e292455a8039164912d620384a9852e026c68344819216111a234cdad15f1118e32b84b487af1cec24d8a92875b19bc56f83a5a2122a9a1c5c381070b061428b4203840617f45268369948228fc51b81031299080e337820300823fc451f42039fe22aaa020c2970e7619642b2403b801e266c4e588d31369005e25882f70c8e0ddc0e984a2800b00141c6803a800b0014349803b0962010400b857b0a461d1c7ff8203061219b408f9148840715ec10142378cf619e45734017808208dc002803b002e086410b83690d2612c42f78363070a06cc2c7846e86d31a4c25881050ab205242c783351b4e0da4323401780820014349803b002e0e2c0a4836321890e2e25880b0802f0214144823b0db60d2425885a50cda0eec00b838b00c20e0474883731db90dae1d685a086770dac69d42378bca0014020803b0d2609042bc84b1046e41c417040eb842a188c20d4041800a0d8c19d80eb0082001434984b11daa086c23981f50665010602d8041000a00ec1c2c7470d2634dc16f855c867712c400280eb08d2016c01d83a908e61a4c085c3c7021503ae002836301d5043e27b853306f903ae01d80410bca00142d483bb09620ea423985230d2634dc16f83328083001401d810f0082))) (q (q (ReplayFast.packedGroup 6 0x2b0c281851b0a3a1bf457940b380ae17542e7803900020014090862116162a6c0a683b311ce02cc2d0414d801e08a433785f70d5a20343b2875b0f5e259456b8b01158a41ac5738ce103222ac487a830106a5048602b800f0bee1ab42ea80050cde1d6c3d7814d084a3d3456a8aff1532258c45088a309ce2b9424d8ce119ca04ac0948aaf024211120a6c66f00ae003c2fb86ad0fe61f4c2e78005029a1a7c0ce895b12aa25644b0867d08da395c4a6851b053213da0cec00f0d5a19bc2fb875b0f5e0674569859515c5067600781ad0cde17dc356875b0f5e072c0ce8abd10d6194455d41cb8cde17dc2ed8a3908da072c2f541ad800a2a5c51a8a8f033b11b40d6414d8cde015c00785f70d5a20343b2875b0f5e1fcc3e985d5000a2b5457f8a9912c62b0c273846d20d6395c28d8ae5087a338407c819106aa3a2455741218aee15d4364405f87661c6202bc03900ae017c1db8001000a2a7c041907680bf015c01c800100be0ecc7a688e70b421884059c2190cd219840a6405f80022c1402b800f0002408c5648005153e2b6c3568969007219bc898875b101a1ad43db87af067a271c042805f162e2bac33786ad0eb61ebc24d83d511da0e64189866507ed017e0008005153e19f400786ad116a22e42c5866f0b5617745248aeb0ef6126c1ea8ca107320e841cd812914d6005410481ed06060a542bb81f280af00e4000869900be32bc02b83b10105015e0028001153e19f45828b0f001e15b43568699195e39c44b4843300be00e433784b10eb61f7c279818100ae021438c8aeb07760f641cc859b041204841448349164a08f42e280b3065e0a6c27d886c810713cc38c405f80022c3c01c8adb160a39c4273800500022a7c33e800f0d5a17644e3866f0fe61d6c3db87af010a2bac2dc849b07aa0c4c1cc84db078a0fda01cc03900be0004041837d0c420c1421985d50b9e017c01c837d080a000424186990cde366c5d18bf713222f6c250883502ee2dea041c0390002020c845819d0b9e0e34585419d800200e41c68432810700040418f4d033a0eec2ea823995ca139457f419d801e1ab404180011e9a39c4243847900be1a44233866f096208e42ea819d15fd08e600786ad010600047a68e71090e11e402f869108ce12c4299419d89923c82041c69f0072406c00080390106175400786ad14be017c3378ac315fe290c281880d155e146c1c24083801e1ab452f84670cde2b2452489690472026c28d8815033a1e741c484308073000401c84830646020c11485cf17710c8e00786ad0072121c241847900be119c000866f09620c8c84585a50b9e16cc5858b011e420ecc2d0851b0cc212aa2d2c00f0d5a121c241847900be119c00084b1086629241d985a10bfa1984299c2390993146c2554323801e1ab401c8487090611e402f8467000219bc2588f4d0d2239c4255851b047217547908afe847319bc7908b048107120c0008f4d047100e601c80830b9e13241918ad709c62b9a191c4b10646017a264c00f0d5a12c4000805f0072020c2e78a5f06462b5c3108ae70936187c0c6444989f2211201cc03908031004204c62d15a5100627383c189ca2b3a1a7ca9709ce2a4201cc00f0d5a000404185cf14be017c23380050cde00e44a6896512aa258414c851b1e410a6607c829912ad00e600786ad00020dfc04185cf14be0014337834f0c422b14522877f01361d2c042803921ea38321a7c05f001e1ab404185d50bb6000452f8467000a19bc1e084090af2072c1a78ac110b22ab41cc8297089216921a7c00f0d5a19bc3488f210a3606b43638aa505330d5449841ad801e1ab433781ac83971ab440a879d101a1fd43b287f3100a1f4c3488a39148221bc4398d791e42072c28d8a370d8e0d3c1aa82990c823a24775819308021c0a204c66f0106003c356800114be20343fa876500be17542338a4315fe3c842998aae8783119c54c8a35035a2a3a1c2c7650fea1022137c6b10d5a2cb2041c05f0002020c52f84670cde0e1440a879d14922b244b4809b08620e240e6c1e10a5e32c2041c00114be119c002866f070a20543bf879d0e9629240078ac9153e2b6c4b488b9116a2c1404d84e7086234a420081cb039a2ad418082971a36262415d405f80be020c1d985a10ad200047a680050cde0f042e785b3099220343fa800f21ea09ba1e0c66f1cbe2a7c59291091569020e0008a5f00be020c1e085e5172e19bc4068e630f82003c2ed863d064e0c144dd89cb0a4e26f231ecc75159a2bbc6fb8afc8bcb000402f808307822e5c52f84670cde292456489690712392a1e0c3b7094a06743a28788810719bc0008a5f01063a043bf86dd102a1ecc4068e630782176c23380051d4e17944e58aef15be338430fc12709f2021406d45eb947a29047b68a4c87830f0400080830b9e297c02f8e810cfa119c30f862d0bd613de27b896c8c5b139c2718ae28bd719f42f5461f95be2b4c7b68ace8bd719bc23384f7149a2b340d68b1a89ef19bc40a87b3101a398c35d835509ee2b8c58085959e86339227bc66f0efe1b747b686c315790f062338005152e2a8c7b68a928107001400083c114be19bc406876509ee2a7a02fc05f0baa020c0008e7108ce0014337880d0efe398c36e859515322c4c33e85e58d7619042e0c35505c621e22cac05f08ce) (ReplayFast.packedGroup 6 0x11a62348ada899f1cfc5248609159101e647284dd1522133c29184dd00f215fc393858f09c62a4a2c7c7571d261cca267c52309ba01e4547800f0bf61ab46aa8a9b0cf2133a26ec8e500f21c9c19e89b909ba148c2bf858f1d260cf433e850909c626ea26ec8e5067a01e44dc89b70a46003c2fd86ad0cfa133e39380bb0e8a35542478fe70b4608d47e4866109ba18d42698037099d137623281e11fc5133e26e84ce8eaf17dc3008b308eab0bfc02c47538c061804527475181fa2a9a3a7c42705951d1679489be8e830cf4547473f8c02180c51c437d86fa276239ec4cf0c8a436239cc56106ee07142a24251876e42c43a2407984a22394291872714be01e439c8503801e2b6c5828a9f0d5a140a39cc5231d26297c3938737810a0a3417186f48e6b138c57541ab83c213e40d545498c7a158203cc0790e6a148c52f88e50cde3a4c3f9883b09be0d2c63a81e1218101e6291873511ca1c9c03c41ab810a1524716407994be3a4c00784270cde20343e0877f0f36137c23081ab00f21cda213c4df03c2109a39bcabb0863138c55e41ab92b6138c4ae40798e6e138c03c809b147901e627182530cde2b840f08085080e12748258cf918e210c473f81ab00f11cde1298a3b15a2026c0f08085080e10c467c8c71159e40440d280788e6b148c3938e9314be1cce81b85088e63119c628472f8cde14243f9867d151e1c2454b42519aaa22fc17b861b1ffe094238ec1d70e391cae26983768e3b077438e4729934218244f341b582de05ac0da814e8187105409180c308b20152231c4630fe51c9e29180008e47030482f41bb8cf606ea126c4670c81080610084c101920932003c095000d09563499104800f12c4048800704aa216a38ed12d0c491c6e069841c8e2303046e3470f81e238ac2b345018a02355a312c6250c46035a325c301221517a65b085d116b510f63fd87f30ce6192c5e6843d0bd11c2640280b680a7014c66d470596aa2d3405b8b2e8e030cf452846ff8c9a1a8237dc35308721be614783ff04291bde52b8609166500e633d80388deb19bc40446ef941e10144ff46ed88b6159a370cb3d0dc22d1a1f4c39f07d11bae5ca8c0104ce300a373c6e7168e1a145ad46e78d0e1a245f2438d83c20e3207ac93d01e91b9635889e08dc313845a746db866e285c50184e113ed1b5e4d389a51346243c4cf46d58e8e0002368c0d101a618ba21dc43b14c61804545447d88fa191a367cec30bf23bba19dc6930675076627c858903b1043e27c810e8c5b18b460c46cb8bea189439b40eb81d60e1c10a46578d621ab45c241b7836e1b1a21dc6090c062eb2028cf6900a23c54051843b018a3d92070c9330cad02fe07080bf0061076606b81d90b751b2633d867917b515a62b483388d8715ac2db46bf9e2a10ea1c8c3910875112e29387f2886f181c52b425f8a5e112c21b825e8ccb0c0434186710d6a39a4475876f0a3612647d68e888cbb18143038a5a8caf2e843048a7e8ca71aac3578bfe8ca312140a2429d853a2a2c2ff8a7c8c9302a449580a68b1313e488745658b12159231ed09b1c5918b65c0829714f90ad685e82b484a30944143443d979a10f45b545dd862a32722c3c5dd0bca3072209c587017f02fc20942c5858a0fda061c0c3018a18ca2b2c62b01c203242b245eb8d5641322f2c5ff0c0a2eb219cc0bd0be906060c083388bbb18042ff8b9e8b8b15ac2e1c6711ef116ce01684191c490f761ee83f48b4b1abc3588b7285871aac161457784e642ec01841818302173c2ea8c168aeb23d4480892509c22432001c2a5000515b68418e688acb161c75086328827104c2fa4533a07a144a293c5270c0618042ff8a5c8a4f149c53d86091739149e302860714c10a763018607183903765d880dd053a14745f745038cfa02ea27dcc6b04c60d6206ac0d5018a0bf2084c1091de113de04d90a8888b1114516409d9c8236dc7188e531a9e027469044db996e098c70c44c9830a1422160c373029901ae33982c080cb01ac032444593e2101c506443d852e29b2032cbd7181a149c032406b97a201ac03240ff81fe125a211c2d50c5d0d1e1db834681eb35cc1de8de11ed2014c05180c501ea108c759407580ea142203ec24100f9101633d84e50a110f662718508878b45346b98743077f04cc09a84c081df206c40e87dd01dd0eee2fe85f7149101b627c8f4d0766068c241806d1b923d541fa43a1878a0fd21cdd14d077a43e482283be872337241fa4211818a0842195c6ad06550e3627c816887130ef462f425f8cc61b1a0c4c25f03110e162fe80ba86fb17f42fd8a4e86d7124c323432b8bfa1fca0c1c4e703050c8e2728eae860b354419543038afa0daa14cc66f072106be35881ae852b1ab42b2416389ce058a077c67101dd038e35880e281bf0c2406f40b98c0e02e203ac64900e902d635680b483e742cc50041ed8c12405a0e5c6cf09ce13944c041c18dc210740698c810b8506b623a8562833b0004284405f89f2120c02f4181983e172c61341618942149c0d7414d9c5a07040b640398cfa274a000c001007202ca090c51b02c102ce27c8c5080ef086403b405783c23f52000c0390166015c1db80010242020c31041218166406c02bc0b300ae175401c80010d322bfc657800f0bee1ab4337808303022b941d88f8909ca)) (q (ReplayFast.packedGroup 6 0x1644293866f01be193433c87f3158a1c2458b40df8a4e1a8428482130732149c06f8041059503be005865d01c22b040878b010c2603ba087ca41024208c456986af085e06f4578407d8e1222ec03e8a9e81df227c58280ef00fa1cba083c66f0d62193455a81070d4103be3588aac81c3001c0778b1301c2002c00380ef0b222c3c35581a915fd038600580ef021e001c0708007180a2e0c358840517c1043e087800701de2b0a087c6ab0016001c077866f0b22149c3f9880506920b8c58782bf15fd03be077869f01de06c4272810f15dd06c6087800b1611043e2c880ef021e139455e810f09ca001c293866f0d561fcc402834905c60afc575410f8016001c29386ab0e6e2c12077c0ef000217542e5810f164a182c58d410f81de172c2ea8001021e05d6564860b1589043e07785cb0baa0004002810f0016001c0ba911f160a25a452484f3048a026c2308aeb047a1494182853b1a3d05d617b860b0c8e0a1c1468649148a1c1c1f88d0881df043c005817516122b3430281b10d5e193457e86a101de06f61cc8040836318142028aee82eb0c2c110410f8016001c2c8810f02ea2bfc5898b0f0d5606a609e8ae482eb001c0ba810f001605ca0bac10f0b22001c293822116250556120824482430e7c100410f8016164408785d5160a2b6c5928ac909ce1aac7fb849b15d5043e2c8800b021e1aac23180070cde112c402834905c63d02087cb0915be060c56640df8cde206c2de87508017043c0aa82f300160d8c43c82d50b120bf2005c2f302aa0784087800b00964344277845701be1ce431c854481bf13bc2528d510d1a317c1c385310b66157c0de80df06ba1bb412182a3040d002e1798155021e001c002800b16262b945878ac315aa1aac33b860107b1002e155800503fa1a74449834b001607841aa835f06c220a422d8120801700140f082ab03fa0d2c35584df10f2035431c8cb10a8a31440d8846712d22b2456d800b149105560878005000e450c293817506c623442a0852f0bde21e40aa82e305de035c47086f5117505d6087817502db078404284f902da0bfc0b781370032079c378824482eb078402590d109de05d422b808502da06a417f814b026a14cc2a2809707260e5419281e6848b021414441fd8cde3c7c11085a91649079e27c81e1010a05b40a5887905de1bb20aac1e30b7d043e08782f3000e15247f685d50afd043e179815503ce078413a84ef0096434422b863d07da12f41f386630cce11341c985c7004e09140fe810f0e4909d60f380071fda446c395903704ea138c398c9bb067a2a4a395c741136d079e3a981e68b8319bc33b86ab1cd2170462e45598d5621620f3c2f3000e149c3378559161e290c561896301360d2427c81e7188e1caa2acc1ab0e6a156417980070a4e19bc7538adf159a09d426f81b10e621caa39ac55905e6001c293866f0d56088426f872b83c20d2404282e301b60bfc62e805908ce1c622acc2f30ab22b6c564873504e90fa604d8cfe82ab15241f482f3000e149c0aa857e884f13bc62f83ed0c79055602590d108ae13bc0f0874f02aa18f416580fb084e1caa3a7d0d10a3613bc0f0874f084e1d563558de48e9f0614337837706aa06847348d3513950fa617980070a921d5426f8185000e149c2bf81e10cde06c4398842706ee0fa40d08d3513811cc635586af0e9e2bf2213c2e30cde1cc462e43e983c20ddc0d082cb1a6a270c4dc83e9136d06c626f81e10cde109c628856108ce146c1a586ab1cd206c462e4755830a1a8440d85270cde1fcc27c8c668b53206c2ff80ef0ea20e7c2d4475389da078439fd0d1010a18f22a4c1e1010a13e42a4470f85ea0bbc01b80d68b6712942d9438b80360e2a206c4a7081916e633985b886531a04194413d8d0204f2380c6711dd908ce3408232801719cc00540f78d5e03da1c5c0c707151b660ee83768b4f000430685a6820f206c41081070b5119a66008c13016e2e622dec66f103616a40c18ac1073e03ba231c463159116a607e8aa48557181415544b985ce177a231cb0503062b6a1b6c2e7057d0cde2e589c2858725b404d8acc84a3391c38042018cde080440d86a10c9a2fea100c7ad08c500263308669066600240a48200844b28ec6728a3c80f313b437640079aaa001a006c00f149a010c55c4007801a0dbc03c800d06c20d8c1af8523000e18aa004c6670011001e2d48e0f117e191c5d9849307da001a006c8e51aaa148c03c800d0a46089445f862a844b01e412882250a4612e4161872717720cdc36c870f06d912e6291807909723554006ce0f0b7a00341a445bd8b46383c2de44b99aaa12e237bc13702dd12e603c82510a461c9c37b42518b46383c45f85bc844b094411284df09711c3e17386f4844b08941b782250a4601e4387873f0bde0b546aa862e8e7f148c3938d550def297c0f586f68e1f089403c8d550b46383c17b85bd8cd219842de44b983c231442d483ed0eaa036a112c4f900f208941b18878844b148c43c8e81044a3f9c52f87271aaa1c3c68484b885030a040b64387a206316c62f8387038107ce25281f28def3a04284400d86c61a4c16a8d3705ee2ecc006453389de434402591031f790a1629982848973088425c85088bf719bc33b8dbc8a673be41bb41f383e614ca2c7c7530ded137635786b11651) (q (ReplayFast.packedGroup 6 0x9d626f8c60836303bc0d8822084d703bc0d8834f0441094602b8032836317fc21b40ef806609ac07786710362094419e8f251336213c00742518b16005c35587450cee02ec019850909be318454841b189120784628856309be449a077c6ab0c1609ac077833d1e4a06c44cd83570c0e1992077c03304d6182c07787450cee1aac3388a350c0e02ec74d8033045e2ce412889d084d720ac0194245a20608bc26f8e72824331842768120847b182c135423780021764019860b10560cda118c5ff0be108be2528415004238941cc802b0ad2165a103c35b1e2a199c00e833882eb19c416587f28243105425283b10dfa362c0df848c81df105418f40338b1600cc07780010baa172c0ba40ef80160824103803301de0484560822f0b5605d40058209126d04863958ac51582002c1048121194a1f8441088d9045f139455e412182760aaa077c03301de16ac09080010baa05d2090c0ef061600cc3958121151e19f41178ac90d5608c455d84310a1108be51c82f70c16184c43c800f159a2a941aa822e81df0c2c0198a8f0016082456285cb194a1f6c73180ef15920cf44db8237024306ac56640ef82761caa019c0330baa0004302800b0cde08742a480cf21162a7c5828aeb01de187459240ef84662ad2067c60b027500ce0678033047a1814005820901de1d140d4890481df08f412286050016082413a9067120a003c30e812101dd09d611e82450c2604ea122c605001608245848905047f1394577423d801608740d591430c0a002c1048b25120a078426f80a9149a026c39f820915be35a41cf8c3f1d3d033e0678032846f17746bd40cf846e1aac302800b0412241474e85c309be0e6432c80cf18be1adc005866f015214ec1938d23013610b42088a3e846f002c2a4821c83cf152488d403383ce25b401985d5021e25a2019c95500660cf449c800b0ea625843028209120a13944ae40338c0a002c104895b073e16743f1895d0f6600ca0f3c1e70002002c1048207a0ce003a0f3c2070baa172c0f3422785fe384a103c6ab0c0a002c104820703ce089c1188961080a2572118d0d10096146c23385c0844f18147fc895a840f1aac00582090b89079e4b2860b12d1060e1ff828f0be9041e2498718819f10240c183c0817312940f4830480e31604263406389ca2a4a005c00b000e01c40318ac31486182457f8005155e1ac42028ae480e3018c03880071fd9018e0058063019e00141858231040e01c400580cf0616041c0f380630462001c002866f044e02e2118c6ab0d621ab4007861d1571089e002866f0fe610144028a3d06da2baa05cc961160a445452082e7013602e432a85de83cf0c2c00580cf000a018c309875503ce081e56084051579079e067800500e2041c03186130eaa0c2c0f3840501c2137c2308a3d12ba08341f441e780e2033c0058063000a001c88a90670c16003a083c071136e001c005807100c6033c1858107040e001433781e71396271c236861d065a377a0f3c00503cd081e002866f222a27a450a8943126e419c26f8a13040e187450c42078d563a741cc839f13ea317c4ef8a0702c227f2083c07100c6184c4e580cf000a001c005807100c6041c18581e78d5610144dd4107a22a419c3058a12819f01c40058007020e15fc2ea872b0c0a1d14067833d1f360f5c697880506d9033e06786b11369033e2bf87450baa1814067410780c6184c0318107037b182c000410780e24254355872b0c0a002c3a280cf880a1cc203ec83b100a033c80e406380e2002c00380630b4e01f408384df08c2079c3588c47146e255c04d8aa4820f0c2c0de860d020e07f611b8508837b003c74980b50a1219e487a407d8616445403e89bf1602290456089610fb619e42b5809b0fce3b4c05c40e184420d34482406380e2002c0038063000a0c2c0de80050eaa03840f3c4e5061619bc3ad87df137628f47238ae6837b2c2488a8b010d561712070c30b01c2088482141b193860cf454d406380e2002c185874516ba018c07081a989ca1cc2070c2211bca142203ed115194a2c02038c0e100e218a4003807d0c2606a4002824106c617bc30782850a4e187417182f505221bd449680d6835306c426f80e1035201c20d8c0e100e2001c03e800b0c2619bc29381e703623bdc0de41e78c3a00020dec805036219f438240718016001c03e80e1037a07f42c88aff09ca079c00385270bde23441b180050cde1d6c3f987eb100a19a433c807105c618fc5ee4071850a0ddc113823f0e2606cc0ee85b700e23ada0fec00503fa149c10382310d6219345bf8b6508561a82118c66f0a121fcc33c88050cd1081e37586b116ed07f6468851b06c60bdc30684af06ee29e4148891f039223e20f3c6b116d906f6003807d001608e4003807d0076164488f81b18a4e14243588aae821f1834000407d821e0554070810f00fa137c0d4c0370d2202141a4832f029a18f407c410f81c2043c00085d50b96183458b410f80fa043c2728591157a04862728a3d09ca2aa42f1880509ca02dc575410f800e164403e800b01df149c26f866f160a2c0433c856b155a1ac41648dcb1bbe1fa4042839908ce0e842da407d81c2001c03e800101bf183430e85d5086501f600380e1021e184c29380ef001619bc06f864d0cf619f43f9807d1579043e077800b000e) (ReplayFast.packedGroup 6 0x5bc0b5862b22820bbc1b9826907b60572078c69306c617bc46881b306662ef420f860f0a52145c29e405d80ba0bdc46b860b09e6021410880ae80bb0ba40fb807509e602140b781d703ba03c4312854d09e6316c2d2808502d6052406e805d041241cc070c6710bca1dfc3f0858b01c2166c0c0864f0bd5017602e84c500630e9c175803083ef13d47644175826a0eac25d847304fe03a20a5c6bf088103863388dcb163101d603a8019004e162c0fb821f0296038403a88750c0e05d2070c1f700ea354403a88750c0e032c06380050a7a225c4688671048a03820fbc1f70b1601d400c80270487088c0a541f78b1601d400c8027044607dc2ff86070b2221fa0fbc075048605d647a80750126031c04b80250032009c44b858b0446002c002867b0d42206c40c87b502ea145c09785770a360d8c0fb424380ea032c06386711aa214f412188d1112e091647084e511c6244c42881611251090e6a888e10196031c002853d11a208844948405122108fe3388c9a8427088458440e984823f1a03ac58b01d201d410e814b80ae002a03ac0e90b1601d402b82f30a4d01d6074821300ea137c11b81e10ac2314422b814a80eb03a411b8074847b0bd42a6423786c617bc2a0852b10f1084e074815f03c2084c26f856118a214b4298852b10f20d7c23a870b044b002c11380da842703a447b8075800a088403a401d882a3ac443e8339003a3c5203ac0e902be094c002830d00e9076633d90fc82bf078402590d109de115c0af814b0a8214520a5c1e10e721514307814b0501057e868804b08ae14c4295887906be0762074c0e902be084c3038231045e29342008005119a206c3e187ad0cee08c4303858b043a002c2618a3b147a25345208225090a27bc2928ead07323ac451f81910ee108be2a580628427057c200821280c70d8c2f788d11d1a14f411780628427084c07480050b16241488a822d946e1ac42028a3c842703a4002858b120a445410681e9937607a44da415f845a181c0af8a3d09ca29020afc0e9045a08c43038005042608bc52688cd02be206c3e18a3f147a29044878a36845f17bc46882370c2614f41838bb30c1d08b62c580e9043a002c11684df0b320c1c1098237045e137c2cc8307046e0c9c1748ecf076220a41aa8061177a052c0a98247048611c41c842378bde234419d853c845f0014103422d81d2084c11680e90426162c10e800b000a03842f788d1095e1834746853d0c8a01cc0a5831b0dc508b600280e106c617bc4688e8d00c614f2109c58b01d208741164201960a2ad40f48aea81d303a4118882b061507ce27981f282bf254c75d895081d3057c2008005044203a20d4c1dd0b7d03a60af8213000a06a41b185ef11a23a3428d853d06ee183c0a5833b05c60bdc120827d01d20c2400588df00b2110c23381750fa6201440d85511e82236460341a9800a06a203ac90515be23244628a4d067e25b455c8201041e082c3af86b1073a1b34094807484270014103854b06c617bc46885390a560ddc0ee862503660a14104890482bf084c0af86b7045e1a7433883270bd508be35b84df03e508b616c800a82bf162c002822d09be057c0f9c3050476183c0f94213842600141104213800a084c116c22d03532c2457781a915f908b61b185ef11a23a3429e83770c1e052c19d82f7047609f40d980e90612002c09a80be8427162c002815f16122bbc20289051d020824109415f8d260d8c2f788d1049214e4005852b04e6057c142823b0b31084e090800a840f2c245778ab903d31ac42024123882a3ac423c81230cce362c39681bf217906e6062848707b906a6357840482bf0ddc0af815900c213ac19a40ef897a190c26240df81a2034c31a40ab894a09cc0f4829b015501961af80d680c718e41bb403380c600042c580df01de00cc03180010d3e1754338823d0afe015c1d884f305d23b3c16c80830a76019409a849908ce3c546328e550882164c1ff8f2108222fca077c0630d361a7c2e585d5006619c40d4825101de2c94582823115b61aac3f9883b15d616e418786bc8353018c2ea8a9f046e018a077c0011056182c050406380c6137c0778033040e084c01b825104d606a416c83b1010a020c2438479095614f40dc863c835306a43a2421384a208fc584420780c600cc02b840080c7018c33e8033040e084c11886a110361f740ba822f04b1084e031867d0b16084c74984c30a11084e30680630cfa03bc6f282450a11081e0318207001e17e4749867d0a11081e031867d045a097c35088230fae206c0198671046205d410980fd082a0e645568eb1040e21f212fc60d051108b601982890c1a018c12f82cb0cfa08b2144c06301de2ae43588adf0cfa094458480bb048b181c526406384a2018c122426f882a440a135c4df21110916135826f048a187426482758d622a32137c58b002e17fc3068a9e84d703bc551424584de1cca031c063152d03be13580ef04a2091435b8671064e1aac34c856d06ae2ab42028aa884d7091412880ef0c0e0da2122c251048a1aac54b8405152509163038a34845b08c428441b183c24344213804a81df03bc0198251036208c4122822d04ea0882116c00f046219c4281822d221228da122c0ef046200cc20a824501de08c433b86ab0ce2088420480bb074906c6019826b0362))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd43f98805013e416c520409f96ea27f44ef8a071286058450c4063820e01c400181050216018c0ab84cf0766027c0aec2b91cbd055e2008005040207a4116905b05ce201c37a881d0dfd042e03881050802041c002810b0d66133c7a683b303d61a8440c8e6302ae180c592823b02463b0457c4157947a293482a8a44821701c40828401000a089a082c071020e000c0ba80050cde439c03b901b02da2dd426787f3080a201441d8a3d0402081c0828ae6820f00c45878031000601c45218603000a19bc083905b03022aba083c6e50ddd0416301905520b626ea06fc4851e9a0ecc4738c7b06060f1c333866109820984353409f8af6027c20a86ca80ef13cc1db82ed05d23d342068f8100ed01c603880030d1e02e4583822f01de038461780df01ba3c0c5258aed164e179c56540ef846a18546aa886b078e185c23780d7048e183a070c2350a46077c30780ae81bf12147a683b311ce31ec7d78fc90e8e199c3308f6b01be305430840dd8e2a0efc1e640b98d1e00c4588407180061a3c038806301ba02e458340dd853a10ec1538a84817301c400180630d260d8c0ba868f0062037430e857301720774781837705c603844358d55020a042a070c657144229f450f862d1cdd0376038800300c61a4c46883630d1e00c458880dd01c215ec0c681050cd9038634985ef11a20d8c69b842305be0dfc1bb9097177a0cc40ab8e2502b237246c783f481bb439c468851b0d2617bc1b183b30026195c69b8423087a0b7c1bb87d3066207240ab81590aaa119c1c840718d1e2c1c347800d00e101de27984bd01de2ef40d381b9056e0e42038c0310d1e01dc06e8b271e0601c457640dd964e0edc0208aed15f625ac4318ab680ef3d9c11e400d9646180c52540038366003403b815d01c218ac042857b1ffe000a006c00d00622bfa006c00d020e00340ae80770062091406e86c8848b01dc0028031161e290c5728aaf0c06139487e400d8366003211dc00f14920e1456d407d8cde0912006c23b00ee0014070807d03d62c945778b1b09ca1a8440d87fb001a206c3d6874707320ecc1db8ce508562e3a03ec07704760384002824b15d601f451e424b800a3bfa070c69520e23d3481382410af20384003407d8cee1aac337860304421fcc05d807d03e22eda122c2210fe601f211dc03100ee0014106cb131dfe2b9203bc0770d1e2c1a03bc07703670bdc04288d705e20daa074c24b19c901de03b80e902bb1a4c1b185ef016208340828fff0036425c1c1857b036503a603b868f00623d9c60e8bdf053a00c41b188d10bde146c5c089950d6203f440687d30f82243c5fc815d0a560ddc0e485530aaa1384236823a81c303a419982e1023e0c92001c0030b060b541454077848a1a3c129830d164e2bb41a086810a4a1d7478b9057107620f43d687b9010a01dc56e805d1942126c070832880ef07c4472907100ee15e410b86b8848b1a3c7b3829d006208f65ef8071184108ee5cf82d91791089e1108206843f15bc14a421187321d1a0fac4a503e908362f788d106c605b474681c3218e231a0facffd203107ce3018db120b5077e0fa8bb2831b2ef428584e880eb0f8430185f7135900c63478075118600c40c681a98a82078428a80b2831b1a3c03a896b0d1e01d40188057159618140f08ab709f22c9c355867115da058457d85b10b7505d631c88d680631a3c01880750b1605d465789c90b9a2c64309868f00ea05d401889c904ee09c459386ab1392173458c858b195e19c45258607031905d60ba868f006201d44e4822f14962c9c10686ab1496181c83385c3001e15ac3058b1882eb1a3c03a8b230b160a743478075149600c44e482e70ce205d20c6ca4b156e182c29f8e6e82eb05d455b41818d6236c20bac0fd1c9105be0bb8afa82db17bc47f415d8a722342032c6710bfe01c2018ccab006201d44614031806201940aac1e1046e021427c813382da089c0b740f19646172458c406580ea094c18683450eba3c5c018858b0d1e037403288d10a3603c4083c2f7095d03c603a8add061a2c64583858b053a2c8c02e8aed156e126c34282c90d6206343db8ceb104e1362032c58b01ba021401880f105ee164441588d705e2124c0328d69092a4002078c68f00ea2c1c2c5829d0ce22bb40388b2681bb021434a82412282055406e860f05ee0bd4177852b0a9a0f6c83c8be30589038648e84d881bb09043078363035215ca05fc65f20ad02ae3558dde80e31aac32d405d960e3a1456e403182be017401881350b16019617b80850b22077c11140318062019434983630bde23440d983330c1e0c1c182853c80cb0174018862b026604d434a8241099a183c042815520e245041e58111010500c602e8133026a01d40188065082602fc23980e080cb07dc2c5829d026a19c403884f3010a3b3c1d8804d0722198c335823b08f2121c199860f00c901c6099813503ee05d4055837b0826052c06e880d08e601c41ff8e630f823d7c24c850506aa2ffc48d8bf48063017409a8031009a0c1c070c23b04a900c602e81f700ea03c4279808503e603740708133026a07dc01840e1894e12ec40840318ca6021427984bd073200c410480e081e309043078085047a450202ec05d05ee235c2c584f3010a164414582f104762f8c083405d85d2017407884f3010a) (ReplayFast.packedGroup 6 0x4ce0018744823f011c0c1804e823b0ea44354031a1563d6c018411b8c06205208cc37703a607742b9411787d61d1a089c0031695042e30c84770a7212aa083c003006d041685b85a281e313bc2b040ef8c8a0dda073cf5b1d2d039633f868517dd03860f181db0ae5036e14b83010d0e15bc02187fd01c9032e17b83770c8e0d9c07d847681930d5c55b40c780062a5a062c6810a4a02e633985ea815f311c28440a380062a82002c00500da000c0d580c4800b03243d7881d01460314057861d162e02e40028bb908d2031c46c40c9956a028c0578003153e0c0405c8af9000a2b6c064817712d103263e287690df502be55a80b915f225a40bb8003153e0c0433e8001001e03140028adb093a1abc33788bb14920eec32580bb0ed21db458287f90f9215bc82580af162e120456440c581722be45928ab500062a7c1ab896902ee41b457540b9949203140078ab5052e25a4062800f0d5a02e4051800704122b243378047149103160628b250d56028c0028adb0172133c57584e30936032411040c5839a0312064c73b018f0e6436a40c5956a1ac4051857b0b420e64575800517722b6c05c866f19ca1ecc26788148173028c15380050172015c5dc40b9956a000c54f83010cfa000405c8b2506ae200205ccab5001e1ab4000800515b619bc45d8a4907760a5c05d8b050a5e242c2238b170da215bc575812f09360ffc2f6406d800615fa002c96900da2b24524809b001602a4267800501722c14623840515d500160028033161e02fe1db86d48173028c03688bb000e000c2bf82170432018a036c06d01470114587406d877a01b458280a300262be40128aea8147028c05c83bd09de317a051c0b901ea0ef42778135081a3da40518f73029502e60078aeb160a0ee41de86d50cde19ec350881b06562922012c67b077a1b54191802508ce0ffc75940af8a3614bc2838af8813f015c0b9402f8c0617fc521401f805e007c1114061a23e018204bcd811bb1024e33885ff1019024600180331fd900f601a803d18f101ee19e8aec80c303c4588405b9ae20d4202cc29d0bd5014e4e48a1f149500fe3418e630fce35ec18a86c28053025c7ad8029084200c620d80c501a602ba014c0590c8e00c4014803f06ea0bdc08d8179120e038201fc9070e2900c648385a28053027c2d1809f0b423d6c048805900c2025c02d803f08be381c289841d0cc619ac25683810c160b8401481e51b922ef43358663005200c4331805306ea0464352839901260fbc03d835910da0c5420086e080f702e405f807b00bb100402e409387f6137c04980b900f602fe84a899881731d144c7409381720d6463584fb01ce0b3418a912280f7024c1ab8973017e25c2018c66b0cc600a4029846b06ea046435281c719c604e403d81cb0e8a42546e188010062056c04e87290652250204fcf5b0cce15ec5c58512813b099413d8c92812b0b0c526409392fa25ec05f897e807f143c1c9803f00c2241c2d08d8f0c16369c04981c305ee0cc412d866d19561a5a049c45d012201842a1409180b2025c323845f120e16840be817b0a6211aa02cc003012215ec3a38093012a0fac38a83ed013a044c02c409d8a4615ec04e866d023e06d204ec1f902390256048874707d6024c2bd871507da1d1c0b5857b022e0162049c0910e8e0fac030860b0d521a5a048cf9508a62e9a030c60d1eb6117c20e4045800600ca018c6ab0bf500962728f748037126c11f4019893619fc29284e120ae02fc842883b107a21043d687b90fae328426b8553008a209c1e483a2801300ac00d82228007000c01280ef227a000c07780250032009c018868f0436002469c8007118500260018019004e009410d80ef00c20d8c00485a280c3009407780030032009c10d88e50d1e44b42ba84b11186232c6ca82208063000c077912d01960324317402580c200c42bc80030122009400c808509f2036c38a81368123018401882410006024c89680cb0192031c04b808522820bdc318836302da2ef428b4061806233bc001403180060184018912d0122032c06483630c5e0bdc43c40918006018434780c7012e14cc04f88c280630184001868f0032009c0188243125d018600180ef225a1a3c04984b10196032406380970122009400c8095020a0d8c0b6862f1aa20bdc2ba813706ee02740ac80610a2d041689680cb019218d2077c031114a000a070cedd0b4102e60ca8d99032a339c699407b931e26144cc90ed131501c6473800680c713bc0e88451075e12f2001c06300e2000c02b800b05e608740d480b9023601ec059406380c6000a04fc1e100ae13e4042822480e3000c0d48003013e01c407081e109f203bc2d881750dd901861b8806081c3000c179800300e205d407080d51d0501ee27c838d01b6052403d84c107da1682070c4f903c221e41af86ec817305d402590d108ae439c2a2409f800600c42058b1080e3000c05c834702a9018e0f084f9010a08dc0af81328007000c0388063013e100411780050062041457f80df01de038453a8212820b000c0388063013e100411780050062083406f80ef03d603847408d490a11027e27980dd043a002c03bc485076219447aa83fc80c701c40318b05000a01dc2008a4115c62ab430181d880ef01c40018063160a041c0ba80050cde439c03b816d099e)) (q (ReplayFast.packedGroup 6 0xc0b08075090a0b6430680df04e63604007831d00a60874525829700363f2415485ad1b9e16bc6ee401b8d622a8456e8b110602006a039cf0321ce3d9a020c075039a000c020861d00e60244099806d000202e433d8f4d0d4210ac39540738082187407c862700e6041c08c82e3150a057c27986571e0610f435a88050e9a18fc4e48a4b214209c409f4073800600dc29c86290006035c08c81dd00e5010603a81cd011a02dc27990e718c2010425284bf0bae02447a38053043a37cc07383fb01f603fc1bb40e782a605f46b340b78006058403a8f0301ce02dc19e8b1902be2b7402e8ab709361ac418082d71622003439d88ed07321d1c00740b781ce02dc781800302c201d407686db139203a601686a110ba24e44e189b9136a206c24d86df0d621eb4133810d025204ac07440e7816e3c0c001816100ea028c04884010d42206c5488a8d0f5a03f46728211022502de00180b701ce17a4075c5d30141039e07689db0b9e275a05bc08f0c422722047c33d213101d603a817a811b14dc3638663224101d603d89ba80e714dc29c90a30c79015662a805503ae0774099809105b6393436386610e3a02e400086a1006e208423b86dd01da02dc63d872a80ab0b6c1278377006e01cc38882fd0e22024423b860d0c8a070c05c800101ce0cb402d850900aa0df2039c09106ee1b1c33085a30b4204141048f6b059e0f1c039860d213a03ac31c8143077a053c636407385c60b6c05c8001065a05fc28486a100ea206c30c87490f8601cc395820309ee1b5a045c6831d8900ae015879d0e190226565896b0136292a043c00f159625ac57d8ab7096a292a016c155000600b434c866f011602340af888511161ac418088730c061432016c155005a20ac0a08090805b000c04781550066228c0aa8087046a001c7d188611c36085c058802d0112000436a857b0c160f7c84f8d6d0299023e0aa833d02b502260478089011a34741bc8d0a82b7000c4424155995623020a6c8a9011202340a681551ba234020a6c8a9029a02240468dd11a1505562d785f30641053604780891a2a340a091c35f0b1904860b78ab682370af42fa41138572057a07dc0d51b1a07ea049c371029900fe355803f0125034606180b921a2078426f80d101f6070c6fc40fb818602e4868804b08ae078426f811302360ddc269836301f618f208dc0b901860344868804b08ae000c38740d1818602e426f811b0242034446b41218096078408983630a2a21e432291388237030c05c90d10096078426f81b10c7a3d541f684bd0cce129c7b4800b0b420872068c0c101a2157417e4113a1a2012c7de85331eee0e1a061c0c30172000c2a48730818702e4271800303cd02e620080b909ca031a05cc00301720edc398886b03e102e6001803315c9029628480031d4d01962ea8b1880b314d40db90d880571ac408d401980321094300846d027a18dc29286810d6e151c82b85eb100620fc42086710dba1f5c32085550056318c1bf84590c66125c2d580fb186e1d8c13c90530dd100ae3c486d308ca150c0df8c530322064c62480a51881006600c802b032a048482e40199d7e0062015c0190056065409e85250d02016475f86370d9e0a642f5405985b2060a00cc065003204f458c8183201e0162032c01900560654292868100ca2f1c05c8c1080b3044c82e402b803206540c1852500b206a4015811310760a7c0ba815b0d1e2d42015c6370d6e151c20a812301860ed433381550e5a00ac15a41a99d7e01620adc6710bfe056c0628bc082eb05d433885ff02b607dc5a4417583ee2d42089c019032a1aac3e18175121e2fda02cc183027a065431b85250d020164090883b053e06a433885ff02b6044a0d4c00316ad048609e86ab0f8605d44878bf880b31adc090829900b100660ca8183027a18dc2d5905500ca20ec42087670f5a1f0c3eb890f003206a40d98bc917f213cc13741b383662efc27886630d4506ce35b80c30cc213f20d4c5ab0c6e1adc31541a7824a18aa05cc5f7017106560c18f4d076618dc35b87470c5506362798388830732ac09e818d03062c640ca901b17190656292868109c2393c3d68594831b04f40328b9e827b1aac09e8efe83071aac82a8065107620f442087670f5a1f0c40e87d7121e060c00c8cab17262e7c8738b8c80331494270849b003212dc2a7855283071a04272813d0d4106062728f5282fb132c1f18dec82f7000c54941758ce23ea20b6c0032129039633c80e482d745341e74161830a1b9a015c02b0715057e0028b2282b71abc0b041578c1210d20aac5810ac905262b5839f0e0103b60368a30813b027465182631c09032e076807f0196075c23b413783ae128a063c0c719562c1a06dc6af0331031e0638a41026e00040078003152e1d1458080db02762c1206dc5fd01b62ab209bc04515fe04940228aff0af625843378a411582001c1048aad0d62084408f40c78292000c0638b090cde290454b8137001e2ab41e88842826f031c09b8746818f187452080010d3219bc4b0800f155a17f4356875b0d6a20743b780c702ee2bc40018a970cfa1a843a284df00ba0e6c1c340c78c96031a0a4c04515fd04de1d9800704122b045208137001e2c24355866f12c2011c14b8aac826f0e645208b090d5619bc2bd896107662b040038209023d) (ReplayFast.packedGroup 6 0x9e129801b004e00f40018d4103fe068421f9008804f00f41298003003635040ff81a10b0a009c34882dd0d820d9c27980a103c201e2024ca4b12622ada01ec04f0136094c001804904ca097412b831500a600f402d80811c6900f6027804904ca095c04d831500a6094c1e3804904ca097404d8319007a35f400184d4807b013c024826501360c64131825300060b4c31c80d522720dcc17e90a301b203cc63e8c71062201241318265190e31e401e819700de320c0cf810880df0124132826301360c640bc8c7c80a7094c69a80cd1bd60b4c7684049809e01240378d5904a6219c04d827b00a6016c00180818c720f1c0a74053809201bc1b78d588093012464c8cab0102013c0af809b067a094c52582e71bf60b5417e4049809e026c12984b104e209dc04b8cab011e32bc040805301360cf42bc8c7b15962c9c355857918f625ac0248a4b011230f42ef40979956025c04e82530036026c19e80c9164d025e6ac84b1009e026c19e8253000632ac0af808f195e3d341608acb09f2031c2368c970e460442029c01b0c4e127a027c09b067a014c75f8a4b009e3d9c305800f0c262adc4278b2680a7026c027833d04a6000c6558b1116321734115821d00a6025a027c09b067a094c11a8cab118603747818add01ce2c9c355896b0146026c19e8a4b04a615ec84e874718f60ffc1cc804f1595028e04d833d04a608d446180e7164e292c00788d3156d026e001809b19562a8204dc00312aa094c33786990122026c0af80a3000e1cac1048a3504ea12e2051c2530122000c02b80a3152213cc0c680a08147000c1298057018e02447a681850d32026c0af85db09ce1a8440d80a30c0628d2051c0030cde03f4546409b84a602440018955110e0bcc06e80c7152228d4273814104a608d406f80030e56029c304809b015e094c0de80ea814332ac07182530146028403a8b070a3a12844b580db164e040c55b40e78036186424f40e381c6094c65580750142000c19e8091206e04cc443851d01ce057c06e8a91028228d4395860901ed039e28e84e504a6024419e80030bb60c8c3508ead08da206c0e4872b0f5a05a401281271be22a42071c0a104a632ac03a84a10272038c09984e50a3a06ec07580010bb6182c0af40e38142094c6558075160e147425080a301b632ac05180a1160e2c9c55b810312d5036e050833d12d6094c00d835501b62ada020c1c50081037e0018677030a184c0b640db82420ab2050c0a1067a32ac57d40a180062a5201acafd014200d462a8afa81af000c09d403595f2186411a84d3006a02e670d801a806b2be405c81410c1a08d4068861909a6002c85a8fa305e6184c0878645006a13441bb40358c8a198434985a11ada0fac1f68e171c6239046908cb5055e00d40c440c380662bca050c0a115f902ee2bd87470d960ecc17c40a198aa2bec05080b9808a2bca050c00301422bec05c80c3152a19f40d580c70176031c55f8071147e257c054809b188e101457040bb81720ecc0b5874715a23a4c05d40c38c6e17fc089860115e61d1c1d98abe817300042e7861d15e9028657d89bd000644aa043c5372241015629b853908d500a600080c30a11006e014801b18aa015457d8087160e147403a402998aa00a402a815f0006021c583801b006e2adc05080f9163236044e485d1017218e406a82d52146136a05cc1d306ee062c0e480b88143315402a8ab7003600a40af8087160e0b1c05081c906ea272405ccafb0b4a292c4b58121001a0b9c0088c4d15ba06bc071839711b9028600d8029010e0ddc31c80d50a79021e62a802900aa006c00181e106ee01d401b8639010e2bec250851b156e000c550896b02421a241568317202a137c0888c50810f04442b140558052315400d80030cde01b402a81e100ea021c046833d09ba07cc51a408d8cf619bc4de8939133626d416584a10c0614242ad81ae80ab00a4036866f18aa006c001813300aa01d401c84e5010e1a8440e89bd01b6266a043c0010b9e187405040558266000c19e8a350036000c19e8a950d5e3154014806d0bb6180c20280748053315400d80030c2600dc03a816101ce00a433780910266139402a833d01d61a8454a8a350282206c357812d151d00a60018037005202340e984768053184c0018e4518aa272462a801b0b4a02e4001803701ce2c1c3098b1902c201d457d84a10a3a035c0a084610c1a39e4014808681af000c03a8053043a035c550800304560d0c6eb81c302cd035e0018aa100ba035a05cc00318aa00dc0738b070c262c640b080750036015405c8afb00a6037a073c1e10e7a0dda06fc4a10d5e137c001851d1542035e5258b110c0e391c2e6823f0fb60c4c14940b980aa137c62a8613011a006c0a0860d014e00a473c9039010e000c0758d490991015600186130036315404680b905e605043068029014e39e406b861b00a9035e4a589b11596111400784a913c902e604889c8811b0bec36c40418c72074a00dcc550006010401b801b0122050405c401b8082184c0018037003602e4306808c817308d40148477021614e4379408d8006003c020861300a6087404690a11632360473c85011b9e2d5c1158a20811b010410e8053001e184c58c8ab7011a0a5c31685cd136102360018d811cf2373c6ed8265062a276a00dcb19156e))) (q (q (ReplayFast.packedGroup 6 0x19bc1d8813502960ffc27984bd0cce198c24c8031000e0c9c208807702be0014301839b004a1d0a01ec2e9024e015c16c80310006031c4b58ab715422bb45258121121e0c043e387cb0dba1c843b7819b06a6026415982af0ca20514126815e80732d645aa8b4d027a2d0201bc2f70d5a1a8441187d70aae07241bb83550a1220042fe8a4c8067001c7404031800632ac57d8031147e180c061800715fa1aac65581d50efe1e6c01980010daa1c9c2bd839907660ea4104811b051e39bc31d895f02ae2afa019c031000e2bf43558677006628fc65581d5018600dc823801909be26f4038808503c2086401d40378cee1aac01b80010daa1c9c2bd83b30752082408d828f12be28fc0238abe806f031c51f8ad1006b139c8234033800e2bf40188033018e04f45704033818600c431b80bf03c21524029403199562be457d800700662bcc01a802f05e6031c56884e7147e001c57e889b00162afc30482210062000201ac89b01b900be473848518f63d341d9857b02a2110a016c399023d00a62e48064803f29ac58c401180221a4c2a4801f0166004200fc037092211fc016401d87fe068a008c0070d161a4458c801f1e0619840638aed15ba00a40af802f162217fc0568acb006a0e6452581ef001e25ac008801d15f50046357851d0022019c0c888dc806b0f94672402f8d1600a40068add15da126c00f8661156e1ac47a5873a80531a2c56e8aed0d262a843488b19003e19d43308029162218342d0800f07321ab42b7806906022ada014c68b0052007c306882b15da2b7400786ad09363fdc56540298d1600644e4401f8d160172003c03d005e001c00f8039000600d4415857d00aa167c014805101e901561e28028806b00d401740398006007c01e803880a71a6400c806d011a01d201cc00101a240e403c8038807b001c092802e806b31ec003c003005e001c029803d003e01542bc803480ab001c0298715005d001e00f8007005d014e001801b005100ee17f86f68037000c00d40078176001a01ad03901a2000402784c8805f000c02a801f0066016c017800b043a187401d813b0a4e08e401a402f8122007c02a805b0c3a04ec042802f09e63b3c049866309a218f4363402f8066027c029802f161d016e02b800b0356087202ac0550006016c09d809080b7184c02ac0d11ce2000c029c01f00660eb401a404b8c4e18a4348848b08ea14d4255401f803e012c08780530c1a184c7498a7901a207f200fc04b003e14e447480550c3611f2025c0530122041c022801f00e60344029800300960eb402d86a080e714dc29c852b00e6077431240738d8a0dda02dc0530522206c3378e710fe5007e468805300b6007c363862306ce10a4005821d001209242698e13030e01fc0ee8513122a059200fc05b00e6014c331872d001618340e6861d003e16b42898009003e08740c381310e460ddc14183f707860ddc14184f307f501ce02d86630e5a002c0298367010232a202dc8d1006e00cc02982910002073402d8a790016007c004808700e601ec28c407380a623440198291000210743138072810f061c06080d3095610743318e2480b7016c30988d10066014c261800101a20a44264405b91a200cc0298291000239c402d862900e70344264405b839a014c468803300020a44738807b0a26016c1b3812f081e18bc03980818012061a03dc4a502e60eb4284407386ce014c289852906de073c143809080b703e4363862f0cc6021a029c00300a6006e01b801a80a7000c87380530c3a00a2029c07b000e014c10b90e7010a000c01b80b1005215ec36582a1082e0a2c387853906ce075c0a34053a1ce014c26f805b00e501ee8738053076605047a6801300521a4c1b18d3705be0cc40ac85ef08460dda03cc019001e17f44cd40398a12006401c40299d2600a2039c6990cde000c00c807500da061407489b280a70734873840100a61c9c36a859f000212c402d86cb08321c74037405b8002183430e862080a70734873869900a644b4291861d0c1a016c10a871d083202dc037c2e1010a0bfa02dc61d0af6148c0e686cb082a148c2bd81051f0a081430682a50d960dfc6e48fe880a7439c001803718ce006c014c04f0051006e30980cb0035013e34c8112805340dc01440358d6e00d435785090097000430e911e80830104024c0490096013c3588ab0809f000c0c2857b148a2c5c301866f0a121b54393839904120ecc562811f12c9012e38b82288093031c5228b170c060004749840515cd010600180190276270a00dc619046a134c00d403d876e183401e84a5186644047ad8141038100f601e8619046a134a01ec03d05e6134407780b8807b19842d0402d893e006a002c2311486180c0024025947a00940fa8a3e804f00b47834015805a005200cc09b067a009c6558b27009e057c01e80c712d62adc00c807a807b012427786a90092026c01e804f067a094c46181e100964344037804108b50126029809b067a32ac461805b0092075c0ee854c8093026c19e8cab009e057c0298253000600f40378889009217fc6aa8b108093026c19e802719560124593406f85ba0b441bb405b809e026c655833d004e2c9c08980499e060122029c2530006360401e4049a2122ada013c253000600f400d81a10c3a003c1aa809b067a009c75f80730091) (ReplayFast.packedGroup 6 0x1160d5801e806f187c745801e8067001425f403180f2011428e8048804f016c241805b004e002c0448e2b006601440f0803706ce019c0188cdc8067016c044806d08ce00cc009803b101a21547318d7b010e4344035405b83c2158a013c1c90ac6123c02e808900da009c01d81c9006600bc005801302be1dfc406879b1cc635ec043818f10b21c0c1ff806b00de3dbc002805a80d70e64041886b0121017601381c90066004c03b890b1dae158c233847b0efe203436e8e6300ae0194091902b02be004c320405780761a0c35d402791a2019400d815f00a20724019802f0016004c03b807521a200dc031836506ce1274033817706020ac474481a50ed61db43a5871f0f9210e422781ad00da0224735840300ae066c007828f017a04ac09486250576079406c82e5004d015e21c83ff093a006c0098e6b001e187410a8087012201843438148806f1b1c078801080671aac3578051007500c627f818a8043144c01840158a2e00c2009c02f0c0e17f43048091001e0494036400d806e00cc006815f00ce1ac402b8815002a1ecc018802100de01740318ce50732004c758806108ce377a02bc0251e0500560438033002a04940304015806600540928090802b00940318067001a1ac43ad87df0066057c0638d4b1aa6083c105839d002a12cc035800a802b0094031849d00ce1ac440a87b3101a1f0427f85e1084a01d46f8800b011a06bc09484390a3e41ec00a40378c3a00ca010c61d0042021c1cc83bd07a60242019c085001e003405a8091004a3c0c10f8f4d010d007e00c8008800f001c02b8037046600ca000c001003d02460008b10807b000401e408980020222047c00116e102360008120810f000458c408580024282006c0010019020e000911c8103000421d407f8002161a03ec001177501ee0008ba880f3000480340778002230a03ac001117901ce0008bea80e300045ec406f80022bb2036c001159501a60008b9080cf000455b406580022a82031c00115b9017e0008a1680af000451940538002302a027c001169d01360008bae809300045f740458002303a021c00116d101060008b8680770004593403980022d8201bc00113c900d600089f080670004501402f8002292a00bc0011361002e000896a801300044e440078002276a002c4a500610006002800b000e1a64000815f0006011400b80911626002401780c7027a2b92017c1e10ea6384c2244017802e000400284cf0082002c1048003003219bc01780c703c213e401986ab0a921cac4cd85df0fe60b8c41d837706aa37bc2b04033800a002c003816d1196021410b821900c500be00b8001000a133c020800b0152001c34c815f0cfa00d40178a4d159a025423680370066311408b8c42806f19bc01b8858805f000401a8005099e1aac02f8041000a002c3558017005e00042a380490af2082434c815f0cfa19bc38b87470732014c01c85250ae20f5201ccabd0a4228f201bc211033900d62a3869900ba1c5c068402f80020014267869902be173c01781810086001c577402f8d3200040af85cf000a133c00580a9000e19bc40e802f149a02546238198805f173c02140058002001c0028f4d034d001600b8057018e001c000867d008a19bc0028b130d561fcc0268e4e8003001c000882b005e0242000c2f3018e000c34c8007003219bc000816d13361cac03a86ab0bcd000600b803505e6031c00180070cfa04ec70d901b0c16119c2008001006e003a01ac007000601140488b13158604ec3558a430c161824000803a802f001c0018045006a02445ac86ab007204ec3058001002e00ee06880a4807301140018035000e00e400180350a92024201ac00300ca021401d8035004a0edc279808307f211542a480850e4603fc71640358076000c032808500e2086410b8007006a233c59d8b3f00c62b4c09e8b34806b00ec0018065010a01c410c82170082001c337888700c600d400086d5024a0e645518a35153e031c54786ab0a4100d60018065010a01c410c8217000e221c0318aa30d5600ec0018007154628d454f80c70cee00d201dc00300ca02140388219009e001c09d82f31c3621ac80d860b07d60e64000838f007604dc46a8163119d019600180191365013e0278007000600644ce86030c1201b401789ce809f000c038804f0b1e21ec09d8e1b10d604741f5813700dd013e003802f024a013a020c003008a01044ba894f00ca17f43048977024a25ba032c003008221340228975003224ec038821704320214031896100ca03744b84065800e000c4bc80c512e5018e0f084f900c600ea02fc001000e0292026c52515c901060038019008a25b449c89630d5601344ac802f1e9a0ecc092805f02ba25a402086d500fa031a026c04512c6006449c80710432085c4258065000201340228963003224e40388219010a256c03384df09ce00ec0f080c680cf25343048007044225b2032c04512c6006449c8071000e25b4425867d0e2e1d1c4ad83990752019406384e712ba14942b88ce480cb078427c806e80b7144401840559c0e00c2029cabb12b6047c51d40438d5601f200fcba90cae003c52580c7156e42844b58acb0112057c3bf804708da21543fb82090732010c00f4051839a00c2012c877004900f6063896b156e243c5764025807a0ba402b80c705b2)) (q (ReplayFast.packedGroup 4 0x3c0c00b802100460874092857b0e8e002c016806c8047006c17b882b0c8e01b4233804b004d00860438f030026003c042821e802f019c0af802f1e06182c007801b0076000c427806480130064004859102bd005600c8003010201ec00a8609019e00d200ac0190006033c00b4011800600e2000c0670d62015c2a38011006e0054781875b0f5e01bc00d806d00c6002c011802f0122011400040158036057a008c01500dd001600284f3006612f41d380110041005603380570d62006c0af806d001600f400280591b72011c01780890e3e066c015817107fe005202ccf67076e3dc201ec00b00ae151c03380370a3a128401e8177035e13cc3e58f670e42002c42981270112066a025c399073e012a02bc0c700a3006400185490011012e3a38090808f049c2798032806f006c0404021802a2e2c0104027807600bc2ac800a80230454080871b1901003600880250019004635880130ce21fcc41d803b000601941ab8056801b018c2c5802f00ee00340088051006e00fc025862901c201642b381ad00de137c28d8df10f561f0489f817700150076017800d003a146c0128f0300221b1c1aa8026803b00bc006802500a201f4781801d00a2004c20840458efe148c3cd820903da1be4023403f80c2057c001808701220194022803f0075) (q (ReplayFast.packedGroup 3 0x144004808701ca003c0488f67000a00c42f5801b1205002e01280088003007c004871700020fcc01f40018002035c00f40018012009438b80911ece01fc00e80210002014c02082330021000600480250002008438b807f010e02440728f67001617ac01080090e2e02440128f6700fe0074000851b0062149402a81710116005a005c00b011e09b2010c009004a000401d401d800201a40388073009211b401480aa8037101c02640138012003601280008013002431b80130002019c00e800d0121004e033803b1e06004c001910900c9005e001804e80172ab423680428013057c00d803b0d56018c01780090412) (ReplayFast.packedGroup 2 0x6558013001200040018753003d000600480012036001400480250102000c7b3800a800b00240128003000a00347b380150032001c02f400d80020bdc47980051ece0054005c06f0076031c033823300c90016004901b00030024006801f0012002c0f8800100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32341 : (runProg 6 (evenMask 217) (s32341,get4 s32341 0) p32341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h76 h94 h96 h100 h107 h116 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5160 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨(R u62 Z2786 62),Z7601,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4253 u26 26) u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1002,(R Z5303 u86 86),Z1002,Z1002⟩,⟨(R u100 Z2062 100),Z6773,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z370 71),Z4584,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5398 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6959,Z2310,Z2310⟩,Z3412⟩,⟨⟨Z623,(R (R Z5012 u78 78) u107 107),Z623,Z623⟩,⟨(R u1 Z1672 1),(R Z5575 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z7262,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u90 90),Z5181,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1922,Z5862,Z1922,Z1922⟩,⟨(R u119 Z2864 119),Z7654,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z286,(R (R Z4289 u26 26) u90 90),Z286,Z286⟩,⟨Z1049,(R (R Z5325 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z6850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4656,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R (R Z5414 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2404,(R Z7032 u116 116),Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u7 Z710 7),(R Z5063 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,Z5742,Z1730,Z1730⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7326,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z952,(R (R (R Z5201 u26 26) u86 86) u90 90),Z952,Z952⟩,⟨(R (R Z1975 u110 110) u118 118),Z6081,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2902 u55 55) u64 64),(R Z7728 u116 116),(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4307 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5366 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z6888,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z517 u12 12),(R (R Z4912 u78 78) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R Z5475 u107 107),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨Z2451,Z7078,Z2451,Z2451⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z5082 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z5763,Z1758,Z1758⟩,⟨(R u119 Z2657 119),Z7455,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4127 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z5265 u86 86),Z977,Z977⟩,⟨(R u71 Z2021 71),Z6579,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z338 7),(R Z4392 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1585 96),Z5506,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7202,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3585⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5109 u93 93),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u100 Z1846 100),(R Z5806 u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2719,Z7508,Z2719,Z2719⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5166,Z864,Z864⟩,⟨Z1893,Z5849,Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z7612,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4258 u26 26) u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5309 u86 86),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2070,Z6793,Z2070,Z2070⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z392 1),(R Z4596 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5402 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u46 46),Z6978,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3424⟩,⟨⟨(R Z647 u78 78),(R (R Z5026 u78 78) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5586 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7278,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,Z5186,Z924,Z924⟩,⟨Z1928,Z5868,Z1928,Z1928⟩,⟨(R u119 Z2869 119),Z7674,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4295 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z447,Z4672,Z447,Z447⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨Z2415,Z7047,Z2415,Z2415⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5067 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),Z5748,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7347,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R (R Z5205 u26 26) u86 86) u90 90),Z961,Z961⟩,⟨(R u7 Z1984 7),Z6149,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z7783,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4311 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5370 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,Z3317⟩,⟨⟨(R u76 Z522 76),(R Z4917 u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1459,Z5483,Z1459,Z1459⟩,⟨Z2459,Z7122,Z2459,Z2459⟩,Z3528⟩,⟨⟨Z758,(R (R Z5086 u26 26) u90 90),Z758,Z758⟩,⟨Z1779,Z5777,Z1779,Z1779⟩,⟨Z2667,Z7474,Z2667,Z2667⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4168,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z981 28),(R Z5270 u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2033,Z6713,Z2033,Z2033⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),Z4516,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u32 32),(R (R (R Z5386 u26 26) u90 90) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6928,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3357⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z4949 u26 26) u78 78) u90 90),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1597,(R Z5540 u93 93),Z1597,Z1597⟩,⟨Z2507,Z7220,Z2507,Z2507⟩,Z3593⟩,⟨⟨(R u1 Z817 1),Z5141,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),(R Z5811 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2741 u55 55),Z7533,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u26 26),Z5173,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1902,Z5853,Z1902,Z1902⟩,⟨(R u119 Z2855 119),Z7620,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z5317 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u100 Z2074 100),Z6807,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z405 1),(R Z4620 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1343 28),(R (R Z5406 u26 26) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6990 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3430⟩,⟨⟨Z653,(R Z5042 u78 78),Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5723 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2564,Z7294,Z2564,Z2564⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,Z5190,Z938,Z938⟩,⟨(R Z1948 u46 46),Z5872,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u119 Z2875 119),(R Z7683 u116 116),(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4299 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1082,Z1082⟩,⟨Z2136,(R Z6872 u116 116),Z2136,Z2136⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4696,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1388 u92 92),Z5460,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2431,Z7062,Z2431,Z2431⟩,Z3491⟩,⟨⟨(R u7 Z725 7),(R Z5071 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),(R Z5753 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2629,Z7385,Z2629,Z2629⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5212 u86 86),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6271,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7791,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4336 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,Z6897,Z2206,Z2206⟩,Z3322⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1470 u30 30),Z5494,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7173,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R Z780 u12 12),Z5092,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1789 u36 36),(R Z5793 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2673,Z7490,Z2673,Z2673⟩,Z3757⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4190 u26 26) u86 86) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z985 28),(R (R Z5282 u86 86) u107 107),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2052 u36 36),(R Z6729 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z362 71),Z4540,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1215,(R (R Z5390 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u100 Z2282 100),Z6937,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3376⟩,⟨⟨Z599,(R Z4956 u78 78),Z599,Z599⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5557 u93 93) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u57 Z2521 57),(R Z7225 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3606⟩,⟨⟨(R u1 Z828 1),Z5146,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1862 100),Z5817,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u119 Z2758 119),(R Z7555 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z5177,Z906,Z906⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,⟨(R u119 Z2859 119),(R Z7630 u116 116),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z247,(R (R Z4282 u26 26) u90 90),Z247,Z247⟩,⟨Z1038,(R (R Z5321 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2083,(R Z6816 u116 116),Z2083,Z2083⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z4640,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R (R Z5410 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2347 u125 125),Z7023,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5056 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨Z2582,Z7302,Z2582,Z2582⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R (R Z5197 u26 26) u86 86) u90 90),Z943,Z943⟩,⟨Z1963,Z6029,Z1963,Z1963⟩,⟨Z2890,Z7712,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4303 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5339 u26 26) u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,Z6884,Z2160,Z2160⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z493,(R (R (R Z4905 u26 26) u78 78) u90 90),Z493,Z493⟩,⟨(R Z1392 u92 92),Z5468,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2443,Z7070,Z2443,Z2443⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R (R Z5078 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1753 100),(R Z5758 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u119 Z2651 119),Z7405,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4120 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5258 u86 86),Z973,Z973⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6471,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2945 57),Z7834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4356,Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5378 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z6905,Z2212,Z2212⟩,Z3327⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4941 u26 26) u78 78) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1574 u32 32),Z5498,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2485,Z7182,Z2485,Z2485⟩,Z3551⟩,⟨⟨(R u76 Z791 76),Z5098,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1794 100),(R Z5800 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2681,(R Z7499 u116 116),Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4216 u86 86),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z989,(R Z5299 u86 86),Z989,Z989⟩,⟨(R u100 Z2057 100),(R Z6746 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z366 71),Z4564,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1227,(R (R Z5394 u26 26) u90 90),Z1227,Z1227⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6944 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3385⟩,⟨⟨Z611,(R Z4965 u78 78),Z611,Z611⟩,⟨Z1659,(R Z5570 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7236 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩,⟨⟨(R u65 Z845 65),Z5156,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5826,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2777 62),Z7582,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5163 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5840,Z1876,Z1876⟩,⟨(R u62 Z2787 62),Z7602,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4254 u26 26) u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1008,(R Z5306 u86 86),Z1008,Z1008⟩,⟨(R u100 Z2067 100),(R Z6777 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3031 57)⟩,⟨⟨Z386,Z4588,Z386,Z386⟩,⟨(R u57 Z1250 57),(R (R Z5399 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,Z6965,Z2313,Z2313⟩,Z3413⟩,⟨⟨Z625,(R Z5014 u78 78),Z625,Z625⟩,⟨Z1680,(R Z5576 u93 93),Z1680,Z1680⟩,⟨(R u121 Z2547 121),(R Z7263 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5182,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1923,Z5865,Z1923,Z1923⟩,⟨(R u119 Z2865 119),Z7661,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4291 u26 26) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1062,(R (R Z5326 u26 26) u90 90),Z1062,Z1062⟩,⟨(R u57 Z2099 57),(R Z6854 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4664,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5415 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2406,(R Z7034 u116 116),Z2406,Z2406⟩,Z3469⟩,⟨⟨(R u7 Z713 7),(R (R Z5064 u86 86) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z5744,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7329,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3914,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R (R (R Z5202 u26 26) u86 86) u90 90),Z954,Z954⟩,⟨(R (R Z1976 u110 110) u118 118),Z6083,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2904 u64 64),Z7770,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4308 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5367 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6889,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3256⟩,⟨⟨(R Z518 u12 12),(R Z4914 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R Z5476 u107 107),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32)⟩,⟨(R Z2452 u107 107),Z7089,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R (R Z5083 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u119 Z2658 119),Z7456,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4128 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),(R Z5266 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6677,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z339 7),(R Z4396 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨Z2245,Z6923,Z2245,Z2245⟩,Z3352⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 Z1586 96),Z5507,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7206,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3586⟩,⟨⟨(R u96 Z804 96),(R Z5111 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1848 100),(R Z5808 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2729,(R Z7510 u116 116),Z2729,Z2729⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,Z5167,Z871,Z871⟩,⟨Z1894,Z5850,Z1894,Z1894⟩,⟨(R u119 Z2852 119),Z7615,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5310 u86 86),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2071,Z6795,Z2071,Z2071⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z395 1),(R Z4608 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5403 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2332,(R Z6980 u116 116),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5027 u78 78) u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),Z5713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z7280,Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5187,Z926,Z926⟩,⟨Z1930,Z5869,Z1930,Z1930⟩,⟨(R u119 Z2872 119),Z7675,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4296 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5332 u26 26) u90 90) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z458,Z4680,Z458,Z458⟩,⟨Z1385,(R Z5425 u93 93),Z1385,Z1385⟩,⟨Z2426,Z7055,Z2426,Z2426⟩,Z3473⟩,⟨⟨(R u7 Z720 7),(R Z5068 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5749,Z1743,Z1743⟩,⟨Z2613,Z7364,Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,(R (R (R Z5206 u26 26) u86 86) u90 90),Z964,Z964⟩,⟨(R u7 Z1986 7),Z6245,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),(R Z7785 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4312 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5371 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,Z3318⟩,⟨⟨(R u76 Z525 76),(R Z4919 u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,Z5486,Z1461,Z1461⟩,⟨Z2461,Z7139,Z2461,Z2461⟩,Z3531⟩,⟨⟨Z762,(R (R Z5087 u26 26) u90 90),Z762,Z762⟩,⟨Z1782,Z5778,Z1782,Z1782⟩,⟨Z2668,Z7476,Z2668,Z2668⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4172,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5273 u86 86),Z982,Z982⟩,⟨Z2038,Z6715,Z2038,Z2038⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),Z4524,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1205,Z1205⟩,⟨(R (R Z2267 u12 12) u36 36),Z6929,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3359⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1598,(R Z5549 u93 93),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z7221,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨(R u1 Z823 1),Z5142,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),(R Z5814 u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2743 u55 55),(R Z7537 u116 116),(R Z2743 u55 55),(R Z2743 u55 55)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5174,Z887,Z887⟩,⟨Z1903,Z5854,Z1903,Z1903⟩,⟨(R u119 Z2856 119),(R Z7621 u116 116),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1028,Z1028⟩,⟨(R u100 Z2075 100),Z6809,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z415 65),Z4624,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1344 28),(R (R Z5407 u26 26) u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7003,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3441⟩,⟨⟨Z654,(R Z5044 u78 78),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2572,Z7295,Z2572,Z2572⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z940,Z5192,Z940,Z940⟩,⟨(R Z1949 u46 46),Z6005,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u119 Z2876 119),Z7699,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4300 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1086,Z1086⟩,⟨Z2151,Z6878,Z2151,Z2151⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z470 76),Z4712,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1389 u92 92),Z5461,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2435,Z7063,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R (R Z5073 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1750 100),(R Z5754 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2633,(R Z7386 u116 116),Z2633,Z2633⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z5216 u86 86),Z970,Z970⟩,⟨(R u71 Z2007 71),Z6273,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z7792 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4340,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6898,Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u76 Z574 76),(R (R Z4930 u78 78) u86 86),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1472 u30 30),Z5495,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7174,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5093 u107 107),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1790 u36 36),(R Z5794 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2675,Z7492,Z2675,Z2675⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4191 u26 26) u86 86) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z986,(R Z5292 u86 86),Z986,Z986⟩,⟨(R Z2053 u36 36),Z6732,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z363 71),Z4544,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1217 96),(R (R Z5391 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6940,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3378⟩,⟨⟨Z602,(R (R Z4957 u78 78) u107 107),Z602,Z602⟩,⟨(R u96 Z1640 96),(R Z5564 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2522 57),Z7229,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3608⟩,⟨⟨Z833,(R Z5148 u107 107),Z833,Z833⟩,⟨(R (R u100 Z1865 100) u116 116),Z5820,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u119 Z2761 119),(R Z7562 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z5178,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1919,Z5859,Z1919,Z1919⟩,⟨(R u119 Z2860 119),Z7637,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z267,(R (R Z4284 u26 26) u90 90),Z267,Z267⟩,⟨Z1044,(R (R Z5322 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1350 28),(R (R Z5411 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2401,Z7024,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5057 u26 26) u86 86) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1717,Z5739,Z1717,Z1717⟩,⟨Z2585,Z7303,Z2585,Z2585⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,(R (R (R Z5198 u26 26) u86 86) u90 90),Z945,Z945⟩,⟨(R (R Z1971 u110 110) u118 118),Z6031,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2897,Z7718,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4304 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1100 u30 30),(R (R Z5363 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z509,(R Z4906 u78 78),Z509,Z509⟩,⟨Z1393,Z5470,Z1393,Z1393⟩,⟨(R Z2448 u107 107),Z7073,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1754 100),(R Z5759 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u119 Z2652 119),Z7417,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z5261 u86 86),Z974,Z974⟩,⟨(R u71 Z2016 71),Z6509,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),Z4364,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5379 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2213,Z6911,Z2213,Z2213⟩,Z3328⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1578 u32 32),Z5501,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2487,Z7185,Z2487,Z2487⟩,Z3559⟩,⟨⟨(R u96 Z794 96),Z5100,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1797 100),(R Z5802 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2684,Z7503,Z2684,Z2684⟩,Z3775⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4232 u86 86),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u28 Z990 28),(R Z5300 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z367 71),Z4568,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1228 96),(R (R Z5395 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u76 Z2287 76),Z6953,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3386⟩,⟨⟨Z615,(R (R Z4969 u78 78) u93 93),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5572 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7242,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R u65 Z847 65),(R Z5157 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5834,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u62 Z2780 62),(R Z7586 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5164 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,Z5842,Z1877,Z1877⟩,⟨(R u62 Z2789 62),(R Z7603 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4255 u26 26) u90 90),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1017 u92 92),(R Z5307 u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2068 100),Z6787,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z387,(R Z4590 u107 107),Z387,Z387⟩,⟨(R Z1256 u26 26),(R (R Z5400 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2316 u46 46),Z6975,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3415⟩,⟨⟨Z638,(R Z5019 u78 78),Z638,Z638⟩,⟨(R u65 Z1689 65),(R Z5582 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z5184,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨(R u119 Z2866 119),Z7670,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4292 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5329 u26 26) u90 90) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),Z6857,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z436,Z4668,Z436,Z436⟩,⟨Z1379,(R (R Z5416 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2407,Z7037,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R u7 Z714 7),(R Z5065 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1738 u36 36),Z5745,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7334,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4049 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,(R (R (R Z5203 u26 26) u86 86) u90 90),Z956,Z956⟩,⟨Z1977,Z6087,Z1977,Z1977⟩,⟨(R u119 Z2914 119),Z7776,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4309 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5368 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6890,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u119 Z3257 119)⟩,⟨⟨Z519,(R Z4915 u78 78),Z519,Z519⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5478 u107 107),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R Z2453 u107 107),Z7101,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R (R Z5084 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5771,Z1765,Z1765⟩,⟨Z2659,Z7457,Z2659,Z2659⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z979 28),(R Z5267 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6691,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z340 7),(R Z4408 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1186,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1186,Z1186⟩,⟨Z2248,Z6926,Z2248,Z2248⟩,Z3353⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z4947 u26 26) u78 78) u90 90),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u96 Z1588 96),(R Z5536 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2505 u128 128),Z7209,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3589⟩,⟨⟨Z811,(R Z5113 u93 93),Z811,Z811⟩,⟨(R u100 Z1849 100),(R Z5809 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2738,Z7518,Z2738,Z2738⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5170,Z877,Z877⟩,⟨Z1897,Z5851,Z1897,Z1897⟩,⟨(R u119 Z2853 119),Z7618,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2072,Z6800,Z2072,Z2072⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R Z4616 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5404 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2334,Z6986,Z2334,Z2334⟩,Z3427⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5036 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2561,(R Z7281 u116 116),Z2561,Z2561⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5188,Z932,Z932⟩,⟨Z1931,Z5870,Z1931,Z1931⟩,⟨(R u119 Z2873 119),(R Z7676 u116 116),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4297 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6870,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4684,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,(R Z5427 u93 93),Z1386,Z1386⟩,⟨Z2429,Z7056,Z2429,Z2429⟩,Z3486⟩,⟨⟨(R u7 Z722 7),(R Z5069 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z5750,Z1744,Z1744⟩,⟨Z2616,Z7383,Z2616,Z2616⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z966,(R (R (R Z5207 u26 26) u86 86) u90 90),Z966,Z966⟩,⟨(R u7 Z1990 7),Z6249,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7787,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4328,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5372 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z6895,Z2200,Z2200⟩,Z3319⟩,⟨⟨Z531,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z531,Z531⟩,⟨Z1464,Z5488,Z1464,Z1464⟩,⟨Z2463,Z7158,Z2463,Z2463⟩,Z3534⟩,⟨⟨Z773,(R Z5088 u93 93),Z773,Z773⟩,⟨(R Z1787 u36 36),Z5784,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2670,(R Z7477 u116 116),Z2670,Z2670⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4176,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5275 u86 86),Z983,Z983⟩,⟨Z2044,Z6716,Z2044,Z2044⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4532,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2279 100),Z6933,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1605 u93 93),(R (R Z5553 u93 93) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2512 57),Z7223,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨(R u1 Z825 1),Z5143,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1857 100),(R Z5815 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2744,(R Z7550 u116 116),Z2744,Z2744⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z5175,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1905,Z5855,Z1905,Z1905⟩,⟨(R u119 Z2857 119),Z7627,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R (R Z5319 u26 26) u90 90),Z1030,Z1030⟩,⟨Z2076,Z6812,Z2076,Z2076⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R (R Z5408 u26 26) u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7016,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z657,(R Z5045 u78 78),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z7298,Z2576,Z2576⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R (R Z5193 u26 26) u86 86) u90 90),Z941,Z941⟩,⟨(R Z1950 u46 46),Z6007,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u119 Z2877 119),(R Z7703 u116 116),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4301 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z6879 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4720,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1390 u92 92),(R Z5464 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2437,Z7064,Z2437,Z2437⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1751 100),(R Z5755 u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2634 u55 55),Z7392,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5218 u86 86),Z971,Z971⟩,⟨(R u71 Z2010 71),Z6281,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),Z7812,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4344,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5376 u26 26) u90 90),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2209,(R Z6899 u116 116),Z2209,Z2209⟩,Z3325⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z7175,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3548⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5095,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1791,(R Z5796 u107 107),Z1791,Z1791⟩,⟨Z2677,Z7495,Z2677,Z2677⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4192 u26 26) u86 86) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z987 28),(R Z5294 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2055 u36 36),Z6733,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3018⟩,⟨⟨(R u71 Z364 71),(R Z4556 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1225 96),(R (R Z5392 u26 26) u90 90),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u76 Z2284 76),Z6941,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3382⟩,⟨⟨Z605,(R Z4960 u78 78),Z605,Z605⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5565 u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2524 57),Z7232,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3609⟩,⟨⟨(R u65 Z840 65),Z5150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z5821,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7569,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z5179,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1920,Z5860,Z1920,Z1920⟩,⟨(R u119 Z2862 119),Z7639,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨Z268,(R (R Z4286 u26 26) u90 90),Z268,Z268⟩,⟨Z1046,(R (R Z5323 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R (R Z5412 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2402,(R Z7025 u116 116),Z2402,Z2402⟩,Z3454⟩,⟨⟨Z705,(R Z5058 u86 86),Z705,Z705⟩,⟨Z1720,Z5740,Z1720,Z1720⟩,⟨Z2586,Z7314,Z2586,Z2586⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z947,(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),Z947,Z947⟩,⟨(R Z1973 u118 118),Z6049,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2899 u55 55) u64 64),Z7719,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4305 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5364 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6886,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z514 u12 12),(R (R Z4907 u78 78) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1403 28),Z5471,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2449 u107 107),Z7076,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R (R Z5080 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,⟨Z2655,Z7428,Z2655,Z2655⟩,Z3729⟩⟩,⟨⟨⟨Z87,(R (R Z4125 u26 26) u90 90),Z87,Z87⟩,⟨(R u28 Z975 28),(R Z5262 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),Z6511,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),Z4368,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5380 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2214,Z6917,Z2214,Z2214⟩,Z3335⟩,⟨⟨(R u76 Z583 76),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1579,Z5502,Z1579,Z1579⟩,⟨Z2489,Z7190,Z2489,Z2489⟩,Z3581⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R (R Z5106 u93 93) u107 107),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R Z1817 u107 107),(R Z5804 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2689 u36 36),Z7505,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3776⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4240 u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z997,(R Z5301 u86 86),Z997,Z997⟩,⟨Z2059,(R Z6762 u116 116),Z2059,Z2059⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z368 71),Z4576,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u86 86),(R (R Z5396 u26 26) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6955,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3388⟩,⟨⟨Z620,(R (R (R Z4970 u78 78) u93 93) u107 107),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5573 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z7246 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨(R u65 Z849 65),(R Z5158 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5836,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u62 Z2781 62),Z7598,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z5165,Z859,Z859⟩,⟨Z1879,Z5844,Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z7606,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z194,(R (R Z4256 u26 26) u90 90),Z194,Z194⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5308 u86 86),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2069 100),(R Z6791 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z389 1),(R Z4592 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5401 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u46 46),Z6976,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3422⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5022 u78 78) u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5584 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7275,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5185,Z917,Z917⟩,⟨Z1925,Z5867,Z1925,Z1925⟩,⟨(R u119 Z2868 119),Z7673,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4294 u26 26) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2117 121),Z6863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z440,Z4670,Z440,Z440⟩,⟨Z1381,(R (R Z5417 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2413,Z7041,Z2413,Z2413⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5066 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),Z5747,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7337,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4052 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R (R Z5204 u26 26) u86 86) u90 90),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z6095 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7782,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4310 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R (R Z5369 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6892,Z2194,Z2194⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z520 76),(R Z4916 u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1458,(R Z5479 u107 107),Z1458,Z1458⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3524⟩,⟨⟨Z754,(R (R Z5085 u26 26) u90 90),Z754,Z754⟩,⟨Z1777,Z5774,Z1777,Z1777⟩,⟨(R Z2663 u116 116),Z7458,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R (R Z5268 u86 86) u107 107),Z980,Z980⟩,⟨Z2030,(R Z6695 u116 116),Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),(R Z4412 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1195,Z1195⟩,⟨Z2254,Z6927,Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1589 96),(R Z5539 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7213 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),Z5138,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),(R Z5810 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2740 u55 55),(R Z7520 u116 116),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,Z5172,Z883,Z883⟩,⟨Z1899,Z5852,Z1899,Z1899⟩,⟨(R u119 Z2854 119),Z7619,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4272 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5316 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u100 Z2073 100),(R Z6804 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z401 1),(R Z4618 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1342 28),(R (R Z5405 u26 26) u90 90),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2336,Z6988,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R Z651 u93 93),(R Z5040 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),Z5716,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,Z7287,Z2563,Z2563⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5189,Z935,Z935⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R u119 Z2874 119),Z7682,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4298 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1079,Z1079⟩,⟨(R Z2131 u107 107),Z6871,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z462 u12 12),Z4688,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,Z5458,Z1387,Z1387⟩,⟨Z2430,Z7059,Z2430,Z2430⟩,Z3489⟩,⟨⟨(R u7 Z723 7),(R Z5070 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5752,Z1746,Z1746⟩,⟨Z2623,Z7384,Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u78 78) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,(R Z5211 u86 86),Z968,Z968⟩,⟨(R u7 Z1992 7),Z6269,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7788,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,Z3320⟩,⟨⟨(R Z545 u107 107),(R (R Z4922 u78 78) u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1469 u30 30),Z5492,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2472,(R Z7168 u116 116),Z2472,Z2472⟩,Z3545⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5091,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1788 u36 36),Z5785,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,Z7489,Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R (R (R Z4189 u26 26) u86 86) u90 90),Z141,Z141⟩,⟨(R u28 Z984 28),(R (R Z5278 u86 86) u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z361 71),Z4536,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1213 96),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u76 Z2281 76),Z6934,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4955 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5556 u93 93) u107 107),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u57 Z2518 57),Z7224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R u1 Z827 1),Z5144,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1859 100),(R Z5816 u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u119 Z2757 119),Z7554,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z5176,Z894,Z894⟩,⟨Z1911,Z5856,Z1911,Z1911⟩,⟨(R u119 Z2858 119),(R Z7628 u116 116),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z5320 u26 26) u90 90),Z1032,Z1032⟩,⟨Z2080,Z6813,Z2080,Z2080⟩,(R Z3069 u107 107)⟩,⟨⟨(R u65 Z421 65),Z4636,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),(R (R Z5409 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7022,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3445⟩,⟨⟨Z663,(R Z5049 u78 78),Z663,Z663⟩,⟨Z1706,Z5734,Z1706,Z1706⟩,⟨Z2581,Z7301,Z2581,Z2581⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z942,Z942⟩,⟨Z1951,Z6017,Z1951,Z1951⟩,⟨Z2878,Z7706,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4302 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1092,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1092,Z1092⟩,⟨(R Z2159 u46 46),(R Z6881 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3211⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4904 u78 78) u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1391 u92 92),Z5467,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2441,Z7069,Z2441,Z2441⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R Z5077 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1752 100),(R Z5756 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2635 u55 55),(R Z7393 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4112 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z972 28),(R Z5219 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2012 71),Z6469,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z7833,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4348,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5377 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z6901,Z2210,Z2210⟩,Z3326⟩,⟨⟨(R u76 Z577 76),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1566,Z5497,Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),Z7177,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5097,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u100 Z1792 100),(R Z5799 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2679,Z7498,Z2679,Z2679⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4196 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z988 28),(R Z5298 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2056 u36 36),Z6742,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z365 71),Z4560,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1226 96),(R (R Z5393 u26 26) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u100 Z2285 100),Z6942,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3384⟩,⟨⟨Z609,(R Z4962 u78 78),Z609,Z609⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5566 u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u57 Z2525 57),Z7234,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩,⟨⟨(R u65 Z843 65),Z5155,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5823,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u62 Z2774 62),Z7572,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u86 86),Z5180,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1921,Z5861,Z1921,Z1921⟩,⟨(R u119 Z2863 119),(R Z7641 u116 116),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z269,(R (R Z4288 u26 26) u90 90),Z269,Z269⟩,⟨Z1047,(R (R Z5324 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u57 Z2091 57),(R Z6837 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z428 65),Z4652,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5413 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2403,Z7031,Z2403,Z2403⟩,Z3456⟩,⟨⟨(R u7 Z707 7),(R (R Z5059 u86 86) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨Z2596,Z7320,Z2596,Z2596⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R (R (R Z5200 u26 26) u86 86) u90 90),Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),Z6071,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z7721 u116 116),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4306 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R (R Z5365 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6887,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z515 u12 12),(R Z4910 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),Z5472,(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32)⟩,⟨(R Z2450 u107 107),Z7077,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R (R Z5081 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,⟨(R u119 Z2656 119),Z7438,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4126 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5264 u86 86),Z976,Z976⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6577,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z337 7),(R Z4384 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5381 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,Z3337⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u96 Z1584 96),Z5505,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7196,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3582⟩,⟨⟨(R u76 Z802 76),(R Z5108 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1845 100),(R Z5805 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2690 u36 36),Z7506,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4244 u86 86),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z999,(R Z5302 u86 86),Z999,Z999⟩,⟨(R u100 Z2061 100),Z6764,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z369 71),Z4580,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5397 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2295,(R Z6957 u116 116),Z2295,Z2295⟩,Z3390⟩,⟨⟨Z621,(R (R Z4972 u78 78) u93 93),Z621,Z621⟩,⟨(R u1 Z1669 1),(R Z5574 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2542 121),Z7259,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3627⟩,⟨⟨(R u65 Z851 65),(R Z5159 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z7599,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32341 ok32341)
