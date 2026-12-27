import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98963563118603) (lf 57349) (lf 57349)) (node (lf 123156108132496) (lf 8265105214304626065460) (lf 123156108132496) (lf 123156108132496)) (node (lf 12101532530700077006856) (lf 1103490772705525816) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 811091) (lf 909809594409762838) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 126452897726536) (lf 1269899) (lf 1269899)) (node (lf 837764100167843978) (lf 954865381221662778) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843418185) (lf 7453205256490795139080) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260687) (lf 7305739406784581795878) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1053967664244621376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 6789095450437302304780) (lf 1794139) (lf 1794139)) (node (lf 3293511) (lf 909835982688829510) (lf 3293511) (lf 3293511))) (node (node (lf 6862900449933387776138) (lf 9150566931048665137180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 7674593213570546450452) (lf 15638241477) (lf 15638241477)) (lf 3539315))) (node (node (node (lf 1335429) (lf 102258876825611) (lf 1335429) (lf 1335429)) (node (lf 1876131) (lf 1053941276368257076) (lf 1876131) (lf 1876131)) (node (lf 8634058123378647646346) (lf 6789032397843495747592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 7674611231267590848538) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 1053954470104891403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 9150593969139103825978) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329734800) (lf 765686709752250376) (lf 123159329734800) (lf 123159329734800)) (node (lf 3522845) (lf 7453313361573549899818) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 8264952078723155656732) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1008922871206674504) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 7305676342096147333132) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 103914654638235) (lf 837764096207568940) (lf 103914654638235) (lf 103914654638235)) (node (lf 42336097181763) (lf 1008926170815397978) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454243941) (lf 828743701605318676) (lf 62129454243941) (lf 62129454243941)) (lf 810733704162213916))) (node (node (node (lf 1409392645) (lf 119852807749643) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 100063074844726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 134156258083004) (lf 7231871362397781671968) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1302663) (lf 1117009265149542484) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 981896874993221696) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 7453367386077380771848) (lf 186922681647172) (lf 186922681647172)) (node (lf 3506477) (lf 7305793455477668479024) (lf 3506477) (lf 3506477))) (node (node (lf 84023517546408279781031942) (lf 918820090991345692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136351858475188) (lf 126451354222664) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585320401457250336) (lf 5682272796012252938260) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 8117414157133615939732) (lf 819754095744565300) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 1117018059967430756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 199018786078794) (lf 5903651740395191353366) (lf 199018786078794) (lf 199018786078794)) (lf 85771236016156))) (node (node (node (lf 581639) (lf 136347495432203) (lf 581639) (lf 581639)) (node (lf 1515657) (lf 8634085132875273601078) (lf 1515657) (lf 1515657)) (node (lf 5436465227) (lf 5903651732698609958920) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 882793494203629600) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 123152819290123) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1035945568885194816) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 5903624713299868942348) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277113) (lf 7674737348549831868472) (lf 3277113) (lf 3277113))) (node (node (lf 3825377289) (lf 918820093407363100) (lf 3825377289) (lf 3825377289)) (node (lf 12685107381) (lf 1008918474234003532) (lf 12685107381) (lf 12685107381)) (node (lf 15504007331) (lf 7453178241490100633620) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 1302679) (lf 1116991671687970868) (lf 1302679) (lf 1302679)) (node (lf 1035941177349128326) (lf 1103489670777962516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7231952421693516349462) (lf 15906676941) (lf 15906676941)) (lf 98965106720820)))) (node (node (node (node (lf 548869) (lf 100059853537291) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 8265123228703135580212) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 1103490773510832196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 6272613645666841002010) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 7516782603) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 102262098165818) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 101553310987325458780586000) (lf 6789149491433807593480) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 1117021359777448042) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 126451354222656) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 120410684874907) (lf 8559982881516640485388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490121) (lf 936859779476357194) (lf 3490121) (lf 3490121))) (node (node (lf 8043618172539877081226) (lf 9150593952646429409308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97322144410151951708749891) (lf 9150639019429028773972) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 7453250299084138692628) (lf 57731273252903) (lf 57731273252903)) (lf 3449251))) (node (node (node (lf 1597575) (lf 102263910432826) (lf 1597575) (lf 1597575)) (node (lf 1417349) (lf 8264979114614571089974) (lf 1417349) (lf 1417349)) (node (lf 44535388921869) (lf 7674476113383164837896) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 7231952423892539605018) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1116994970223247418) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 7305703361494888349704) (lf 6107619411) (lf 6107619411)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943))) (node (node (lf 810733704834072708) (lf 810733702350274588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 981902372551442504) (lf 4362543159) (lf 4362543159)) (node (lf 8265136760400524181660) (lf 7674638245168773726220) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391829)) (node (node (lf 121506572230805) (lf 1026915279751872556) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 9150621008329054142554) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 882786897133862932) (lf 62129454243913) (lf 62129454243913)) (lf 85771235622940))) (node (node (node (lf 1122437) (lf 123154631229504) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 9150503894947532996662) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 5682272789415183171592) (lf 114912724033677) (lf 114912724033677)) (node (lf 925793) (lf 6789194540624220913696) (lf 925793) (lf 925793))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1117004865827602496) (lf 3959857203) (lf 3959857203)) (node (lf 14832804051) (lf 7453376393276635529224) (lf 14832804051) (lf 14832804051)) (node (lf 3309873) (lf 7674737344151785357360) (lf 3309873) (lf 3309873))) (node (node (lf 963857191810515078) (lf 1008892084880932892) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 172627285393434) (lf 136347495825480) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101206689) (lf 6789077440436839301140) (lf 15101206689) (lf 15101206689)) (lf 3277151)) (node (node (lf 1302559) (lf 8264979113515059462196) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 1103464381204840456) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726115) (lf 6789122477532624715798) (lf 15906726115) (lf 15906726115)) (lf 94562295316491))) (node (node (node (lf 1630343) (lf 112159514787912) (lf 1630343) (lf 1630343)) (node (lf 15637881009) (lf 1053942375879884854) (lf 15637881009) (lf 15637881009)) (node (lf 6375989323) (lf 7231817306008113594376) (lf 6375989323) (lf 6375989323)) (node (lf 3260681) (lf 891800693458386976) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 1008926169741606976) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134423) (lf 6789068428839538032652) (lf 14430134423) (lf 14430134423)) (node (lf 3440955) (lf 909828286107435064) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1035940071998275660) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 6493974571253223391252) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 4362346525) (lf 7822338320538517733428) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 1103483073842315286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 828744801116946454) (lf 1925351) (lf 1925351)) (lf 98965375221812)))) (node (node (node (node (lf 286731) (lf 981884780365135883) (lf 286731) (lf 286731)) (node (lf 1859747) (lf 8634085131775761973300) (lf 1859747) (lf 1859747)) (node (lf 129206509478091) (lf 1103509465343000646) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 7453205266386399789082) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136398098442) (lf 136348770959432) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 164929764409356) (lf 9150503897146556252218) (lf 164929764409356) (lf 164929764409356)) (node (lf 101553901350691461164236816) (lf 7674593206973476683784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195163) (lf 7453376409769309945894) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 12416639155) (lf 136347495825472) (lf 12416639155) (lf 12416639155)) (node (lf 990912328639266970) (lf 7305631306099873546252) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260747)) (node (node (lf 15944730714125) (lf 1035913683719208988) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8634085150467459645526) (lf 15235326147) (lf 15235326147)) (node (lf 15638257863) (lf 7231916391796985692180) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 1335443) (lf 9328721984) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 918834384642506806) (lf 1876101) (lf 1876101)) (node (lf 1495239061920104460) (lf 5682263782215928414216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712016057) (lf 7674728324857902694426) (lf 16712016057) (lf 16712016057))) (node (node (lf 647215) (lf 981901273039798283) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 119852807815232) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8560081958509419560968) (lf 14295916691) (lf 14295916691)) (node (lf 3162411) (lf 7674755355251759988778) (lf 3162411) (lf 3162411))) (node (node (lf 7822230220957683957892) (lf 8043600157037493141532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023605) (lf 1035947767908483144) (lf 66524816023605) (lf 66524816023605)) (node (lf 12913153249393756454942) (lf 7453313345080875483148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3539285)) (node (node (lf 103914654638229) (lf 1116987273641525292) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377182403) (lf 1026943867859796064) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 891794096388620308) (lf 66527500738633) (lf 66527500738633)) (lf 963856091224653852))) (node (node (node (lf 13221601413) (lf 126452897726528) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 9150539923744552026166) (lf 1515687) (lf 1515687)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 7231952427191074488352) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 1026937269984591936) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 7674755336560062316552) (lf 14832804037) (lf 14832804037)) (node (lf 3473717) (lf 8560199074089963962416) (lf 3473717) (lf 3473717))) (node (node (lf 2214780949) (lf 85769423683612) (lf 2214780949) (lf 2214780949)) (node (lf 12685107371) (lf 954875278705459276) (lf 12685107371) (lf 12685107371)) (node (lf 7181475939) (lf 7674521155976508391444) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 2080595991) (lf 954862082686713908) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442827) (lf 7674566193072293806102) (lf 15772442827) (lf 15772442827)) (lf 963864887317676076))) (node (node (node (lf 9740205138888510980100) (lf 117656804573256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 954865381221597242) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 693629115714191368) (lf 1712335) (lf 1712335)) (node (lf 3195149) (lf 8560199065293870940192) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 125351842578443) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447603) (lf 119854284357696) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711868629) (lf 7674512144379207122956) (lf 16711868629) (lf 16711868629)) (node (lf 3350935) (lf 891820484667686980) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 8043744272225569259548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532063) (lf 963886876006727764) (lf 1532063) (lf 1532063)) (node (lf 195719848542276) (lf 7453205263087864905748) (lf 195719848542276) (lf 195719848542276)) (lf 3285391)) (node (node (lf 6510092321) (lf 9150503893848021368884) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 1103492970118201376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161873) (lf 7674728322658879438870) (lf 7584161873) (lf 7584161873)) (lf 963869285364187188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1026919678603984948) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 5534653800828964536328) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 6494019610548032061466) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1008918473160097803) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992683) (lf 963872582355566650) (lf 12684992683) (lf 12684992683)) (node (lf 1008921229322190992) (lf 7231889363602151653384) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3375389) (lf 7231916403891613597738) (lf 3375389) (lf 3375389))) (node (node (lf 46732801187861) (lf 6715425576528734748700) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388647) (lf 1035940071326974024) (lf 12282388647) (lf 12282388647)) (node (lf 14832853197) (lf 6789149493632830849036) (lf 14832853197) (lf 14832853197)) (lf 3490125)) (node (node (lf 1279038238836817932) (lf 7822230229749414133804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1117010363386036310) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7231952420594004721684) (lf 127008828350631) (lf 127008828350631)) (lf 117656804573195))) (node (node (node (lf 1089541) (lf 116553870213131) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1008906378532094006) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 6493920521460625080328) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007229) (lf 7674755346455666966554) (lf 2007229) (lf 2007229))) (node (node (lf 1302673) (lf 1053958868151468043) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 128649974579264) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 7674674271766769500168) (lf 14698569923) (lf 14698569923)) (node (lf 3309867) (lf 7231952435987167510576) (lf 3309867) (lf 3309867))) (node (node (lf 5838659603) (lf 8264979100320919928860) (lf 5838659603) (lf 5838659603)) (node (lf 12416639157) (lf 1035953265466703944) (lf 12416639157) (lf 12416639157)) (node (lf 6510338129) (lf 7674755338759085572108) (lf 6510338129) (lf 6510338129)) (lf 3490135)) (node (node (lf 103914386137229) (lf 9150638997438796218412) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 1035953266137808996) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 8560199058696801173524) (lf 16712016103) (lf 16712016103)) (lf 1035913685262712860))) (node (node (node (lf 1105927) (lf 9060614208) (lf 1105927) (lf 1105927)) (node (lf 15637733513) (lf 8265123229802647207990) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 7453160220494521352200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3318163) (lf 828750298675085344) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 1117009263874179136) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (node (lf 3408183) (lf 7674728341350577111096) (lf 3408183) (lf 3408183))) (node (node (lf 3825475607) (lf 85769423749148) (lf 3825475607) (lf 3825475607)) (node (lf 12550824091) (lf 8265123241897275113548) (lf 12550824091) (lf 12550824091)) (node (lf 15369789635) (lf 6272586620770541846548) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 10805829783) (lf 1026919677798383668) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 1103509461182251016) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062978719843958954) (lf 7453232285785140805654) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94565516541963))) (node (node (node (lf 221195) (lf 123151745351691) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1035930175722225722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 6493974564656153624584) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 126452897808486) (lf 1812111379) (lf 1812111379)) (node (lf 12685090997) (lf 1053965465221333056) (lf 12685090997) (lf 12685090997)) (node (lf 136354475983060) (lf 7305586270103599759372) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162439) (lf 936856480941473860) (lf 3162439) (lf 3162439))) (node (node (lf 102814874558611) (lf 8265123215508996046876) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543153) (lf 9150566961834990714964) (lf 4362543153) (lf 4362543153)) (node (lf 130307497681093) (lf 6272640663966070390804) (lf 130307497681093) (lf 130307497681093)) (lf 3391859)) (node (node (lf 88521290514576) (lf 8486457135990288580660) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259970569) (lf 1103492970789290026) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792259289136) (lf 7674737329858134196246) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1026919680147488820))))) (node (node (node (node (node (lf 90117) (lf 1116991672695062580) (lf 90117) (lf 90117)) (node (lf 123156108116112) (lf 8412679166894570913844) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 1103492971728814136) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8560199059796312801302) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 126453166161992) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 981886979388538938) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192781) (lf 7674566185375712411656) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 7453313359374526644262) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 128651921064042) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 125351842578496) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7231817308207136849932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 936857580453101638) (lf 3342663) (lf 3342663))) (node (node (lf 8043492070650799079562) (lf 8412724189696705167388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1035944470044786772) (lf 4765294659) (lf 4765294659)) (node (lf 15906676933) (lf 6789167512429386874900) (lf 15906676933) (lf 15906676933)) (lf 3252619))) (node (node (node (lf 1597573) (lf 954865381221548043) (lf 1597573) (lf 1597573)) (node (lf 15369347235) (lf 9150639001836842729524) (lf 15369347235) (lf 15369347235)) (node (lf 8634058124478159274122) (lf 7231754255613330292744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 765696605356900378) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 112159246647372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 1026922977138868282) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 8560054936911655288840) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 7674674290458467172394) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 8412526031313100505116) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 1035944469373550664) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 7453250294686092181516) (lf 14832804045) (lf 14832804045)) (lf 3260753)) (node (node (lf 121506840682651) (lf 9150422824656682041388) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734143692867) (lf 9150593986731289870426) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755045) (lf 7305793440084505690132) (lf 66527500755045) (lf 66527500755045)) (lf 819740903416971292))) (node (node (node (lf 4630618117) (lf 119856096297024) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1116992771199598646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 7674512142180183867400) (lf 121509793849485) (lf 121509793849485)) (node (lf 991345) (lf 7453232291282698944544) (lf 991345) (lf 991345))) (node (node (lf 1695879) (lf 1008923973335646294) (lf 1695879) (lf 1695879)) (node (lf 11879678096) (lf 1008918473160097856) (lf 11879678096) (lf 11879678096)) (node (lf 186922681647124) (lf 7674728314962298044424) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522861) (lf 7453367408067613327408) (lf 3522861) (lf 3522861))) (node (node (lf 118209782145171) (lf 954848888547180572) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1117019159478976584) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 5903633724897170210836) (lf 15101305041) (lf 15101305041)) (lf 3539291)) (node (node (lf 8117414157133615939724) (lf 9150404814656219037748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172895966150788) (lf 1117019159479058534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 199018786078762) (lf 6272586621870053474326) (lf 199018786078762) (lf 199018786078762)) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 136348770959424) (lf 1122439) (lf 1122439)) (node (lf 1908921) (lf 1008906379606097974) (lf 1908921) (lf 1908921)) (node (lf 5436465223) (lf 6125012661583527231496) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 8560172043696106668064) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 123154631360608) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 1053959967663112256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672278) (lf 6124985642184786214924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326265) (lf 891813887597920312) (lf 3326265) (lf 3326265))) (node (node (lf 3825475593) (lf 8043735265026314502172) (lf 3825475593) (lf 3825475593)) (node (lf 12685107373) (lf 8486529206778466173004) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 8559982885914686996500) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 1318945) (lf 1035926877187407924) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 1103492969312894996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 7305739397988488773654) (lf 15906676909) (lf 15906676909)) (lf 98960341893131)))) (node (node (node (node (lf 286727) (lf 100064618414134) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 981883682330198068) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918090) (lf 1103496271069052996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 6789122479731647971354) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 9329049672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1116994970222919738) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 7231871349203642138632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3408153) (lf 7305793449980110340134) (lf 3408153) (lf 3408153))) (node (node (lf 12013756563) (lf 136348502524016) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 1117019159478976576) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 120960977617098) (lf 6272613637970259607564) (lf 120960977617098) (lf 120960977617098)) (node (lf 3162443) (lf 8560226109981379395658) (lf 3162443) (lf 3162443))) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1117009263874408532) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238713586335814) (lf 7674611227969055965204) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3473785))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 1876141) (lf 837769593765707830) (lf 1876141) (lf 1876141)) (node (lf 42336231399437) (lf 630578720930889736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 7305739400187512029210) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1117004865827602443) (lf 647185) (lf 647185)) (node (lf 12684992653) (lf 112155286896704) (lf 12684992653) (lf 12684992653)) (node (lf 14430150867) (lf 7453277314084833198088) (lf 14430150867) (lf 14430150867)) (node (lf 3260711) (lf 8560172049193664806954) (lf 3260711) (lf 3260711))) (node (node (lf 954848892909928580) (lf 9150395794262824747036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 117655261069384) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690034775) (lf 8560081960708442816524) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 103914386186381) (lf 94565516705836) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 1053962167089184858) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 8560172037099036901396) (lf 66527500755017) (lf 66527500755017)) (lf 85771235688476))) (node (node (node (lf 13221568645) (lf 125353386082368) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8043735279319965663286) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 5903633718300100444168) (lf 121510062301325) (lf 121510062301325)) (node (lf 925761) (lf 7231916398394055458848) (lf 925761) (lf 925761))) (node (node (lf 1140957193) (lf 117656804786262) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 963886874261880896) (lf 3557187619) (lf 3557187619)) (node (lf 14295916741) (lf 7674737322161552801800) (lf 14295916741) (lf 14295916741)) (node (lf 3375413) (lf 8560181059691454447664) (lf 3375413) (lf 3375413))) (node (node (lf 963870385950048390) (lf 1026906483658850332) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 172627285327898) (lf 8265096220299510841420) (lf 172627285327898) (lf 172627285327898)) (node (lf 123709823778976) (lf 7231799298206673846292) (lf 123709823778976) (lf 123709823778976)) (lf 3318163)) (node (node (lf 2214846491) (lf 9150422829054728552500) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 1103469878763061256) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726091) (lf 7231844335302459260950) (lf 15906726091) (lf 15906726091)) (lf 94562832187403))) (node (node (node (lf 1122313) (lf 116557292929096) (lf 1122313) (lf 1122313)) (node (lf 15637815433) (lf 9150639002936354357302) (lf 15637815433) (lf 15637815433)) (node (lf 6375989319) (lf 7305604282303086018568) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 8560181050895361425440) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 1035953267681312868) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869908) (lf 1026940568519524416) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430036119) (lf 7231790286609372577804) (lf 14430036119) (lf 14430036119)) (node (lf 3473723) (lf 936849883871707192) (lf 3473723) (lf 3473723))) (node (node (lf 50031738724379) (lf 8634031075386093895708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9150639015030982262860) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339076) (lf 6789122476433113088020) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 6509830173) (lf 8265060178308352278580) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 1103492969447112726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925327) (lf 8560117995003019984918) (lf 1925327) (lf 1925327)) (lf 954862086109429812)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 1008905280094470196) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103496271471706186) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 8560009910810986151962) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 954875276826345483) (lf 95118293082253) (lf 95118293082253)) (node (lf 164929965760524) (lf 8265096210403906191418) (lf 164929965760524) (lf 164929965760524)) (node (lf 123709085573325) (lf 747672311242735624) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244315) (lf 7674737338654227218470) (lf 3244315) (lf 3244315))) (node (node (lf 3557007381) (lf 7822194192156302082076) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957911) (lf 963882476215304264) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 7453205258689818394636) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 18143888187405) (lf 9150620974244193681436) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1008923971792142422) (lf 13624729795) (lf 13624729795)) (node (lf 15638257831) (lf 7305703368091958116372) (lf 15638257831) (lf 15638257831)) (lf 3416479))) (node (node (node (lf 1597587) (lf 112159246352448) (lf 1597587) (lf 1597587)) (node (lf 15369412781) (lf 954863182198341686) (lf 15369412781) (lf 15369412781)) (node (lf 1495237412451287052) (lf 5903624711100845686792) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905574121656) (lf 8560172040397571784730) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 123151745351744) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 7231952413996934955016) (lf 14698602707) (lf 14698602707)) (node (lf 3195179) (lf 909820589526040618) (lf 3195179) (lf 3195179))) (node (node (lf 954862087519248516) (lf 819740901605031964) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639541) (lf 119854284357704) (lf 8120639541) (lf 8120639541)) (node (lf 12913153249393488019486) (lf 7674674273965792755724) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359063)) (node (node (lf 121506840682645) (lf 963864885774172204) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377247941) (lf 1035951067114553440) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 8560181044298291658772) (lf 66528037642313) (lf 66528037642313)) (lf 981870486713761803))) (node (node (node (lf 1220741) (lf 126450682822667) (lf 1220741) (lf 1220741)) (node (lf 1368201) (lf 8043744286519220420662) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898132676) (lf 6789077433839769534472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3195139) (lf 7305739403486046912544) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 119855828041818) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 1035944469373550656) (lf 12550840499) (lf 12550840499)) (node (lf 14832803989) (lf 909801897828368392) (lf 14832803989) (lf 14832803989)) (node (lf 3506485) (lf 8560226095687728234544) (lf 3506485) (lf 3506485))) (node (node (lf 1543675913) (lf 1116978477548437532) (lf 1543675913) (lf 1543675913)) (node (lf 12685107355) (lf 9150539935839179931724) (lf 12685107355) (lf 12685107355)) (node (lf 7181492323) (lf 675621314274443284) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 6375596059) (lf 963869282075672628) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 1103492968507588616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442795) (lf 720658410059857942) (lf 15772442795) (lf 15772442795)) (lf 1008900880973791243))) (node (node (node (lf 79174032212100) (lf 119855827861576) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831877675) (lf 981886979388473402) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 8559982879317617229832) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 8560226086891635212320) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252833928) (lf 125353654616164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622771) (lf 1117012562409111616) (lf 12416622771) (lf 12416622771)) (node (lf 16711950551) (lf 666609716973174796) (lf 16711950551) (lf 16711950551)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 8265105201110486532124) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499295) (lf 9150548947436481200212) (lf 1499295) (lf 1499295)) (node (lf 195720049893444) (lf 7674566191972782178324) (lf 195720049893444) (lf 195720049893444)) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 7896161325630509187124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 1103509462792863776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161841) (lf 882787996645490710) (lf 7584161841) (lf 7584161841)) (lf 963869282075574283)))) (node (node (node (node (lf 1106053) (lf 100064618741814) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 9150611980239078457396) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 5682227753418909384712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 6789167515727921758234) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 1026932874287022156) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234445) (lf 8265123232001670463546) (lf 11611234445) (lf 11611234445)) (node (lf 114912791199888) (lf 7305676339897124077576) (lf 114912791199888) (lf 114912791199888)) (node (lf 3440925) (lf 7453277332776530870314) (lf 3440925) (lf 3440925))) (node (node (lf 99516339626131) (lf 810733699129049116) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388631) (lf 112157702848584) (lf 12282388631) (lf 12282388631)) (node (lf 14832853149) (lf 7453232280287582666764) (lf 14832853149) (lf 14832853149)) (lf 3539277)) (node (node (lf 1279039888305586188) (lf 9150395803058917769260) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 7305739396888977145876) (lf 15503777959) (lf 15503777959)) (lf 9060614155))) (node (node (node (lf 872488965) (lf 117656804573248) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 1026920777310011446) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 6789068426640514777096) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941725) (lf 8560199061995336056858) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 116557293158484) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 7516782656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 828737104535552008) (lf 14698569875) (lf 14698569875)) (node (lf 3375405) (lf 7305739412282139934768) (lf 3375405) (lf 3375405))) (node (node (lf 3691241495) (lf 837755300114546716) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297269) (lf 1053967664244621384) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 909804096851623948) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 121506572181645) (lf 1116987273641852972) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276964839618) (lf 9150621013826612281444) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016101) (lf 936830092662407188) (lf 16712016101) (lf 16712016101)) (lf 1053928081825431563))) (node (node (node (lf 73735) (lf 7516717067) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 981884781841825846) (lf 1515697) (lf 1515697)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 1026943867054456843) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 981902372551442496) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 1044909887320735752) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522871) (lf 882806688343162936) (lf 3522871) (lf 3522871))) (node (node (lf 3825393673) (lf 7822338307344378200092) (lf 3825393673) (lf 3825393673)) (node (lf 12550758555) (lf 8412697194487219961932) (lf 12550758555) (lf 12550758555)) (node (lf 15369789603) (lf 6789095454835348815892) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 1319071) (lf 1035926877187342388) (lf 1319071) (lf 1319071)) (node (lf 127008023044291) (lf 1103463281961631756) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726117) (lf 7453250300183650320406) (lf 15906726117) (lf 15906726117)) (lf 1116987273641295883))) (node (node (node (lf 352267) (lf 125353386082376) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 102262098100282) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843434573) (lf 6789122469836043321352) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 126451354222603) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 123152819290176) (lf 103916265447573) (lf 103916265447573)) (node (lf 16644751572) (lf 7453160222693544607756) (lf 16644751572) (lf 16644751572)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543137) (lf 8634085149367948017748) (lf 4362543137) (lf 4362543137)) (node (lf 15906676963) (lf 6789149498030877360148) (lf 15906676963) (lf 15906676963)) (lf 3424627)) (node (node (lf 1008894837821505680) (lf 8634031088580233429044) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874249) (lf 1103483075587145776) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 891795195900248086) (lf 974947) (lf 974947)) (lf 1026919680415924276))))) (node (node (node (node (node (lf 155653) (lf 1116991672963498036) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 963869283820683316) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1103496270263746616) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 936831192174034966) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 128649974579211) (lf 1663115) (lf 1663115)) (node (lf 1053944578930204810) (lf 1026922976333332538) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 62128917192777) (lf 720650713478463496) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326223) (lf 7674674288259443916838) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 128650377510923) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 1117018059967332416) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275482) (lf 7305604284502109274124) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408201) (lf 8560226107782356140102) (lf 3408201) (lf 3408201))) (node (node (lf 8043618172539944263818) (lf 8486511165991677591580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 7231889370199221420052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375481))) (node (node (node (lf 1204359) (lf 981886979388424203) (lf 1204359) (lf 1204359)) (node (lf 15369412771) (lf 1116991671688364084) (lf 15369412771) (lf 15369412771)) (node (lf 1679437) (lf 7305541231908302716936) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 7453277323980437848090) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 112157702848523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15906250925) (lf 9150611983537613340730) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 6789194527430081380360) (lf 5839167571) (lf 5839167571)) (node (lf 3162407) (lf 7305793452179133595690) (lf 3162407) (lf 3162407))) (node (node (lf 117110136348821) (lf 8486313007608072929308) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 116555749425224) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 7674611223571009454092) (lf 14832803997) (lf 14832803997)) (lf 3342673)) (node (node (lf 86322065875085) (lf 94562832351276) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1026940569324912730) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 7453367392674450538516) (lf 57731273498697) (lf 57731273498697)) (lf 85770967187484))) (node (node (node (lf 9463472261) (lf 123154362794048) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 100063074910262) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301381) (lf 666607517949919240) (lf 121510062301381) (lf 121510062301381)) (node (lf 991329) (lf 6789167519026456641568) (lf 991329) (lf 991329))) (node (node (lf 1695903) (lf 1008923970718318603) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1026932871938015296) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 882780300064096264) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178801) (lf 7674728336952530599984) (lf 3178801) (lf 3178801))) (node (node (lf 118209782210711) (lf 963856087936139292) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 128650377510984) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 6272568606372032331796) (lf 15101304993) (lf 15101304993)) (lf 3211615)) (node (node (lf 8117414155484147122316) (lf 837768491032854580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839556) (lf 1117021358502314090) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 199018785882154) (lf 7453178242589612261398) (lf 199018785882154) (lf 199018785882154)) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 112159246352456) (lf 1237127) (lf 1237127)) (node (lf 1908873) (lf 1026920778115612726) (lf 1908873) (lf 1908873)) (node (lf 6376005711) (lf 6272586614173472079880) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 7453376406470775062560) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 117655261069376) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 6272559594774731063308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3359035) (lf 8560181064089500958776) (lf 3359035) (lf 3359035))) (node (node (lf 1261038684136980500) (lf 8265096193911231774748) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 12685107357) (lf 1026932872743518284) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 6125039689778361270292) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 2214846493) (lf 98963563282484) (lf 2214846493) (lf 2214846493)) (node (lf 1035945575865442438) (lf 1103496267847827476) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906480301) (lf 7453313350578433622038) (lf 15906480301) (lf 15906480301)) (lf 98965375156276)))) (node (node (node (node (lf 548871) (lf 954863185621057590) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 9150566944242804670516) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1103509465208782916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 7231844337501482516506) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 136348502523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8412634134196832010298) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 7305658325498614562824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3522841) (lf 7453367402570055188518) (lf 3522841) (lf 3522841))) (node (node (lf 14161240211) (lf 136347495825419) (lf 14161240211) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 128650377510976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120960977617050) (lf 6789122472035066576908) (lf 120960977617050) (lf 120960977617050)) (node (lf 3195211) (lf 1044949469739335760) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236565) (lf 1026906484464451612) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 981902374027870294) (lf 13624713411) (lf 13624713411)) (node (lf 15638257891) (lf 8560054943508725055508) (lf 15638257891) (lf 15638257891)) (lf 3539321))) (node (node (node (lf 1335435) (lf 9060286528) (lf 1335435) (lf 1335435)) (node (lf 1482885) (lf 9150422830154240180278) (lf 1482885) (lf 1482885)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032761) (lf 7453313352777456877594) (lf 8121032761) (lf 8121032761))) (node (node (lf 385055) (lf 1117004867103031372) (lf 385055) (lf 385055)) (node (lf 15906218125) (lf 116553870278720) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 7674638242969750470664) (lf 14698586323) (lf 14698586323)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863))) (node (node (lf 954862087519248530) (lf 819740898383806492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639543) (lf 1008926169741606984) (lf 8120639543) (lf 8120639543)) (node (lf 52232909938767) (lf 7231952416195958210572) (lf 52232909938767) (lf 52232909938767)) (lf 3473749)) (node (node (lf 121506572230797) (lf 1116987273641459756) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1117012562409291866) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 7453376399873705295892) (lf 66528037642341) (lf 66528037642341)) (lf 954848888546885643))) (node (node (node (lf 10000375941) (lf 125351036977163) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 8265096208204882935862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 6124994647185017716744) (lf 130306155323533) (lf 130306155323533)) (node (lf 794689) (lf 7453277327278972731424) (lf 794689) (lf 794689))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 981901273039798336) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 891787499318853640) (lf 14295916693) (lf 14295916693)) (node (lf 3391797) (lf 7674755358550294872112) (lf 3391797) (lf 3391797))) (node (node (lf 963870386419851398) (lf 1035913683047809052) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414162721943142426) (lf 8412670172889455689804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7305586274501646270484) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 2214846487) (lf 98960878862388) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1103483072902791176) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 7305631311597431685142) (lf 15906726059) (lf 15906726059)) (lf 918828887084204043))) (node (node (node (lf 4899020805) (lf 116553870278667) (lf 4899020805) (lf 4899020805)) (node (lf 15637880969) (lf 1116992771199991862) (lf 15637880969) (lf 15637880969)) (node (lf 14027448523) (lf 7453178234893030866952) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 7674755349754201849888) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 1035953267949748324) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 1035947767908483136) (lf 169328347856916) (lf 169328347856916)) (node (lf 118211594469526) (lf 7305577262904345001996) (lf 118211594469526) (lf 118211594469526)) (node (lf 3506491) (lf 8560226100085774745656) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 954848890426392604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 851282596235411612) (lf 1117004865827897420) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 195720049893474) (lf 7231844334202947633172) (lf 195720049893474) (lf 195720049893474)) (lf 3506539)) (node (node (lf 53330676293661) (lf 8412634130898297126964) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 1103509462121775126) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892559) (lf 7305793441184017317910) (lf 1892559) (lf 1892559)) (lf 954862082686615563)))) (node (node (node (node (lf 286739) (lf 1008906378532012043) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 9150593965840568942644) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1103509466014089296) (lf 129206375243971) (lf 129206375243971)) (node (lf 134155586912434) (lf 6789149501329412243482) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 112710479126669) (lf 963882479503720524) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 954865383100809274) (lf 11879686315) (lf 11879686315)) (node (lf 123709085556881) (lf 8560036922513145774088) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277083) (lf 7674755353052736733222) (lf 3277083) (lf 3277083))) (node (node (lf 5704491029) (lf 774704905331245084) (lf 5704491029) (lf 5704491029)) (node (lf 12416639143) (lf 981896874993221704) (lf 12416639143) (lf 12416639143)) (node (lf 15101305051) (lf 7674566187574735667212) (lf 15101305051) (lf 15101305051)) (lf 3440973)) (node (node (lf 1279039888305635348) (lf 1053928082228723740) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 1026938370301657174) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 7453277320681902964756) (lf 15504007367) (lf 15504007367)) (lf 3383707))) (node (node (node (lf 1597603) (lf 112155286831115) (lf 1597603) (lf 1597603)) (node (lf 15369412741) (lf 963870381587300406) (lf 15369412741) (lf 15369412741)) (node (lf 114912724082885) (lf 6124985639985762959368) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007277) (lf 7453376403172240179226) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 1008922871206674443) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 125351037042752) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7305739390291907379208) (lf 14430134467) (lf 14430134467)) (node (lf 3244331) (lf 8560199070791429079082) (lf 3244331) (lf 3244331))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 1117012562409111624) (lf 8120705081) (lf 8120705081)) (node (lf 12913148743045081579550) (lf 7453376395475658784780) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408215)) (node (node (lf 103914654638221) (lf 8265123224305089069100) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289221) (lf 1053965465624068192) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835916005) (lf 7674755343157132083220) (lf 136904835916005) (lf 136904835916005)) (lf 1008892087498440732))) (node (node (node (lf 13221666949) (lf 128651921014848) (lf 13221666949) (lf 13221666949)) (node (lf 1908903) (lf 8486466144289054965814) (lf 1908903) (lf 1908903)) (node (lf 8117504253868195217548) (lf 7231799291609604079624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227907) (lf 7453313356075991760928) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 119854284357643) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 1053958868151468096) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 8560199052099731406856) (lf 14295802005) (lf 14295802005)) (node (lf 3522869) (lf 7305793459875714990136) (lf 3522869) (lf 3522869))) (node (node (lf 3825393685) (lf 1008892084880998428) (lf 3825393685) (lf 3825393685)) (node (lf 103916399583387) (lf 963882477960216652) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504023779) (lf 8559964871516177481748) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 6375596055) (lf 981883680853590068) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1103496267042521096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 8560009908611962896406) (lf 15772246187) (lf 15772246187)) (lf 1026915279751708683))) (node (node (node (lf 1138699) (lf 119856096297032) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1008908577555349562) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 6125039683181291503624) (lf 1695947) (lf 1695947)) (node (lf 3260685) (lf 1044923081460269088) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1026943867054456896) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950549) (lf 8559955859918876213260) (lf 16711950549) (lf 16711950549)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 963856089681149980) (lf 102815008792731) (lf 102815008792731)) (node (lf 12483739806) (lf 8265123246295321624660) (lf 12483739806) (lf 12483739806)) (node (lf 128108474425541) (lf 720657310548230164) (lf 128108474425541) (lf 128108474425541)) (lf 3482023)) (node (node (lf 123705863954589) (lf 8265096207105371308084) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 1103483074916057126) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454063665) (lf 8560172038198548529174) (lf 62129454063665) (lf 62129454063665)) (lf 981883680853491723)))) (node (node (node (node (lf 1138821) (lf 1116992772206690358) (lf 1138821) (lf 1138821)) (node (lf 1417379) (lf 1035926877858742324) (lf 1417379) (lf 1417379)) (node (lf 8634004080183119200394) (lf 5903588682303826657288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007221) (lf 7305676349792728727578) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 1026932871938015243) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218155) (lf 9150566947541339553850) (lf 15906218155) (lf 15906218155)) (node (lf 1008921229322190992) (lf 7453250292487068925960) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3473693) (lf 7231952432688632627242) (lf 3473693) (lf 3473693))) (node (node (lf 117108525670547) (lf 7527082315773431414812) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282290327) (lf 1117004865827602504) (lf 12282290327) (lf 12282290327)) (node (lf 15101305045) (lf 6789167508031340363788) (lf 15101305045) (lf 15101305045)) (lf 3178833)) (node (node (lf 88521223397525) (lf 819749697698054188) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044962122311188646) (lf 7453313349478921994260) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 136348502523915))) (node (node (node (lf 1409359877) (lf 117653516058635) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1035927976698970166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 7231790284410349322248) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941693) (lf 8560226083593100328986) (lf 1941693) (lf 1941693))) (node (node (lf 1302667) (lf 116555749425163) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 136347495497792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8043744303020015894674) (lf 8560117987306438590472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440941) (lf 7453313364872084783152) (lf 3440941) (lf 3440941))) (node (node (lf 5838725143) (lf 9150422815860589019164) (lf 5838725143) (lf 5838725143)) (node (lf 16711622839) (lf 125351842578504) (lf 16711622839) (lf 16711622839)) (node (lf 6510338081) (lf 936825694615896076) (lf 6510338081) (lf 6510338081)) (lf 3440987)) (node (node (lf 6936696433977169445004) (lf 819754092523339828) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 954875284410613892) (lf 1053967664647323748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093924) (lf 8560226080294565445652) (lf 136355080093924) (lf 136355080093924)) (lf 85770967580700))) (node (node (node (lf 188423) (lf 9329049664) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 9150566945342316298294) (lf 1450121) (lf 1450121)) (node (lf 8707854109071898083468) (lf 675614717204676616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3482023) (lf 7453367399271520305184) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 1053965465221333003) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1008923970718318656) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 5534689831825006821388) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178809) (lf 8560172056890246201400) (lf 3178809) (lf 3178809))) (node (node (lf 2214764553) (lf 8265060165114212745244) (lf 2214764553) (lf 2214764553)) (node (lf 102816351084699) (lf 9150566957436944203852) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 7231817312605183361044) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 10671579287) (lf 1053941275965259828) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 1103483073171226636) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 7453277321781414592534) (lf 15906726093) (lf 15906726093)) (lf 1116987274916986924))) (node (node (node (lf 614411) (lf 125351037042699) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 1116994970222854202) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 7231844327605877866504) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211535) (lf 7453277330577507614758) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 126453166243942) (lf 10134659219) (lf 10134659219)) (node (lf 12416622741) (lf 1117015860944044096) (lf 12416622741) (lf 12416622741)) (node (lf 16644833494) (lf 7674521151578461880332) (lf 16644833494) (lf 16644833494)) (node (lf 3227975) (lf 1044942872669569092) (lf 3227975) (lf 3227975))) (node (node (lf 120409073885339) (lf 8486484144393913319452) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362477601) (lf 1008922872280514644) (lf 4362477601) (lf 4362477601)) (node (lf 15369789637) (lf 7231871355800711905300) (lf 15369789637) (lf 15369789637)) (lf 3473779)) (node (node (lf 123156108132508) (lf 954862084565925940) (lf 123156108132508) (lf 123156108132508)) (node (lf 12101532530700077023300) (lf 1103492971191943216) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 974931) (lf 8560181045397803286550) (lf 974931) (lf 974931)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 286725) (lf 100064618348598) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 9150548929844295155764) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1103509464403476536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 8560226081394077073430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155085) (lf 9060614216) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 1035930175722291258) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 8560009900915381501960) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227927) (lf 828753597209968678) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 1117021358502264843) (lf 12013723795) (lf 12013723795)) (node (lf 11437233557518980268054) (lf 1053968763756265536) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1558295504352788506) (lf 7453178237092054122508) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 1044943972181196870) (lf 3457353) (lf 3457353))) (node (node (lf 8043618171440365453450) (lf 1008892085954936860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1053958868554301524) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7305676346494193844244) (lf 1892455) (lf 1892455)) (lf 3408249))) (node (node (node (lf 1335431) (lf 102262098051083) (lf 1335431) (lf 1335431)) (node (lf 1482925) (lf 8043618185729653817398) (lf 1482925) (lf 1482925)) (node (lf 44535388921925) (lf 7453115184498247565320) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 8560081968405024210970) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 112159515082828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 9150620990736868098106) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 7231916385199915925512) (lf 6107603027) (lf 6107603027)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 117110136283269) (lf 8633886960198017777692) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 1117009263874179144) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 7453277316283856453644) (lf 14832738461) (lf 14832738461)) (lf 3375445)) (node (node (lf 103914386186389) (lf 954857684640202796) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 9150612001129799385178) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 7674728321559367811092) (lf 66528037642343) (lf 66528037642343)) (lf 85766202163211))) (node (node (node (lf 10000343173) (lf 123151745286155) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8265060179407863906358) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323589) (lf 8559955857719852957704) (lf 130306155323589) (lf 130306155323589)) (node (lf 991297) (lf 7453250305681208459296) (lf 991297) (lf 991297))) (node (node (lf 927828394321723526) (lf 1026938371845161046) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3691421747) (lf 112157702848576) (lf 3691421747) (lf 3691421747)) (node (lf 186922681532436) (lf 8560172030501967134728) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 7453376415266868084784) (lf 3211569) (lf 3211569))) (node (node (lf 819742003734659206) (lf 981870486714056732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 172627285393450) (lf 1117021358502264904) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709890896033) (lf 6493929535256949604372) (lf 123709890896033) (lf 123709890896033)) (lf 3244383)) (node (node (lf 8117414157133615890572) (lf 7822257255745224917044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1103463281693196296) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 6493974572352735019030) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567060209708))) (node (node (node (lf 1368199) (lf 112155286896651) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 1035927977370370102) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 6789095448238279049224) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 1117015860944044043) (lf 10805715081) (lf 10805715081)) (node (lf 169328549208114) (lf 1117010363385823296) (lf 169328549208114) (lf 169328549208114)) (node (lf 14430134471) (lf 6493920523659648335884) (lf 14430134471) (lf 14430134471)) (node (lf 3391803) (lf 7674755362948341383224) (lf 3391803) (lf 3391803))) (node (node (lf 1261038684136964104) (lf 8412670146501176623132) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 12685058221) (lf 9150611993433217990732) (lf 12685058221) (lf 12685058221)) (node (lf 8634112179769926238370) (lf 6272613642368306118676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 4362346527) (lf 1116991671688036404) (lf 4362346527) (lf 4362346527)) (node (lf 8486466157489704943750) (lf 1103509461987557396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1067481769849749676) (lf 7674674279463350894614) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 98965106786356)))) (node (node (node (node (lf 155659) (lf 963870384875814966) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 8486511179185817124916) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 1103496271203270726) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 136347495497739) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 918836586081779770) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 7453232278088559411208) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 136348770959472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968597014) (lf 1117021358502264896) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 120960977551514) (lf 7231844329804901122060) (lf 120960977551514) (lf 120960977551514)) (lf 3244363)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 9150566962934502342742) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 6789194534027151147028) (lf 128108608643271) (lf 128108608643271)) (lf 3187075))) (node (node (node (lf 1597579) (lf 4832362507) (lf 1597579) (lf 1597579)) (node (lf 1876149) (lf 100060390490166) (lf 1876149) (lf 1876149)) (node (lf 1495239061920104516) (lf 5534689829625983565832) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1693419988264484920) (lf 7674674281662374150170) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 647199) (lf 963886874261880843) (lf 647199) (lf 647199)) (node (lf 8707709976289488486540) (lf 117653516124224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 792708307516522504) (lf 14295916739) (lf 14295916739)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247))) (node (node (lf 954862087049461892) (lf 7822239228152575868956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 1026940568519524424) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 7305739392490930634764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490133)) (node (node (lf 88521223348365) (lf 94565516771372) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 8486529217773582450784) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 7674737328758622568468) (lf 62129454227529) (lf 62129454227529)) (lf 954848892238331932))) (node (node (node (lf 1155205) (lf 125353654517824) (lf 1155205) (lf 1155205)) (node (lf 1450151) (lf 954863184077553718) (lf 1450151) (lf 1450151)) (node (lf 121509793800333) (lf 6272568599774962565128) (lf 121509793800333) (lf 121509793800333)) (node (lf 1729448235124916288) (lf 8560081971703559094304) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 1008922871206674496) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (node (lf 3424565) (lf 909823888060923952) (lf 3424565) (lf 3424565))) (node (node (lf 7896026205551422750854) (lf 1053928081825726492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685107379) (lf 8486457149184428113996) (lf 12685107379) (lf 12685107379)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 6375612447) (lf 918833285130879028) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1103489669972656136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 7453205264187376533526) (lf 130307900137643) (lf 130307900137643)) (lf 954857684640038923))) (node (node (node (lf 4899086345) (lf 117653516124167) (lf 4899086345) (lf 4899086345)) (node (lf 1044936280432230536) (lf 102259413745722) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027448519) (lf 7674539163777948139528) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 909815091967901728) (lf 3178765) (lf 3178765))) (node (node (lf 14027071633) (lf 1053967664244621323) (lf 14027071633) (lf 14027071633)) (node (lf 169328549208084) (lf 1053962166686400576) (lf 169328549208084) (lf 169328549208084)) (node (lf 15101255893) (lf 7453151215494289850380) (lf 15101255893) (lf 15101255893)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532087) (lf 8043744303011894837332) (lf 1532087) (lf 1532087)) (node (lf 1603338648727339076) (lf 7305631310497920057364) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539307)) (node (node (lf 6509830161) (lf 918833287546896436) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 1103483074513403936) (lf 57729796874311) (lf 57729796874311)) (node (lf 15705358542) (lf 7453367393773962166294) (lf 15705358542) (lf 15705358542)) (lf 954862086377865268)))) (node (node (node (node (lf 548899) (lf 1026920779659116598) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8486529193584326639668) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 5460866824533992112136) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040053) (lf 7453232287984164061210) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 1008918475777507404) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 9150539925943575281722) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751244) (lf 6789167505832317108232) (lf 123159329751244) (lf 123159329751244)) (node (lf 3326235) (lf 909818390502785062) (lf 3326235) (lf 3326235))) (node (node (lf 5704687637) (lf 9150359765465805717532) (lf 5704687637) (lf 5704687637)) (node (lf 12416639127) (lf 1008918473160097864) (lf 12416639127) (lf 12416639127)) (node (lf 14832853205) (lf 8560009903114404757516) (lf 14832853205) (lf 14832853205)) (lf 3457357)) (node (node (lf 1279039888305635340) (lf 1116978477548830748) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 1035945569556414550) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 7674638249566820237332) (lf 15504007335) (lf 15504007335)) (lf 3342721))) (node (node (node (lf 7158066364012550996100) (lf 116557292929088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631024772) (lf 981884780365217846) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 121510062301387) (lf 6272559592575707807752) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007261) (lf 8560181047596826542106) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 126450682888256) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 7453313342881852227592) (lf 14430134419) (lf 14430134419)) (node (lf 3260715) (lf 8560226092389193351210) (lf 3260715) (lf 3260715))) (node (node (lf 3691175955) (lf 837755296893321244) (lf 3691175955) (lf 3691175955)) (node (lf 11511308769138242404404) (lf 123152819290184) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 121506840682637) (lf 9150566939844758159404) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 1117015860944175200) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 909808494898135060) (lf 15638257893) (lf 15638257893)) (lf 1008892084880637963))) (node (node (node (lf 1613957) (lf 128649974513675) (lf 1613957) (lf 1613957)) (node (lf 12416508041) (lf 963870383332311094) (lf 12416508041) (lf 12416508041)) (node (lf 8707800064226900869260) (lf 7305586267904576503816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3252619) (lf 7674674284960909033504) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 116555749425216) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 936823495592640520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359031) (lf 7453367412465659838520) (lf 3359031) (lf 3359031))) (node (node (lf 2214780937) (lf 1035913683047874588) (lf 2214780937) (lf 2214780937)) (node (lf 12550824107) (lf 9150548943038434689100) (lf 12550824107) (lf 12550824107)) (node (lf 15772459235) (lf 5903651739295679725588) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 10805829787) (lf 1008905279020466228) (lf 10805829787) (lf 10805829787)) (node (lf 118211393151171) (lf 134699301978120) (lf 118211393151171) (lf 118211393151171)) (node (lf 129207851638955) (lf 6789149499130388987926) (lf 129207851638955) (lf 129207851638955)) (lf 1053936877918584843))) (node (node (node (lf 106507) (lf 123154362794056) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1026922976333267002) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 6272613635771236352008) (lf 1695943) (lf 1695943)) (node (lf 3293453) (lf 6789167522324991524902) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 1117018061242564708) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 1035951066443415616) (lf 12148170901) (lf 12148170901)) (node (lf 15034138836) (lf 7231799293808627335180) (lf 15034138836) (lf 15034138836)) (node (lf 3359043) (lf 8560199085085080240196) (lf 3359043) (lf 3359043))) (node (node (lf 120407194837147) (lf 9150548916650155622428) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953509409) (lf 981901274516242516) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638241507) (lf 8560009907512451268628) (lf 15638241507) (lf 15638241507)) (lf 3359091)) (node (node (lf 123705863938193) (lf 8412670159695316156468) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 1103492970520854566) (lf 44535120437257) (lf 44535120437257)) (node (lf 7583965233) (lf 7453376400973216923670) (lf 7583965233) (lf 7583965233)) (lf 1008905281637974068)))) (node (node (node (node (lf 1204357) (lf 102263641604154) (lf 1204357) (lf 1204357)) (node (lf 1482915) (lf 9150620987438333214772) (lf 1482915) (lf 1482915)) (node (lf 8634058124478226456714) (lf 6272523563778688778248) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 1035940073541779532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 1008908578629353530) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329751184) (lf 7674611221371986198536) (lf 123159329751184) (lf 123159329751184)) (node (lf 3490077) (lf 7305739408983605051434) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 828762948696850582) (lf 981901273039798344) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 7231889365801174908940) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 88521223397517) (lf 9150404810258172526636) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8634085152666482901082) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7674674278363839266836) (lf 1908841) (lf 1908841)) (lf 810733698323546123))) (node (node (node (lf 4630585349) (lf 119855827861568) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1053942375476887606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1810621) (lf 6789149504627947126816) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 954875276826345536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (node (lf 3457325) (lf 7674674293757002055728) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 85766739329052) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 1117018059967332424) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 8560226075896518934540) (lf 6510223393) (lf 6510223393)) (lf 3473755)) (node (node (lf 8117288054694580748428) (lf 7822239241346715402292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 9150639028225121796196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 1044916484390502420) (lf 1925227) (lf 1925227)) (lf 85769423388683))) (node (node (node (lf 319495) (lf 136348502523968) (lf 319495) (lf 319495)) (node (lf 1908913) (lf 8412724203990356328502) (lf 1908913) (lf 1908913)) (node (lf 1695823) (lf 8559964864919107715080) (lf 1695823) (lf 1695823)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 123154362925152) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 1026938369496236096) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211577) (lf 7453376419664914595896) (lf 3211577) (lf 3211577))) (node (node (lf 3825475605) (lf 8412634117704157593628) (lf 3825475605) (lf 3825475605)) (node (lf 846779546229620890) (lf 8634085144969901506636) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 7305604288900155785236) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 1302683) (lf 98963563216948) (lf 1302683) (lf 1302683)) (node (lf 963883583311200390) (lf 1103483073708097556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 8560081966206000955414) (lf 15906726061) (lf 15906726061)) (lf 819754097288069172))) (node (node (node (lf 1155211) (lf 125353654517832) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 918836583665827898) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395977) (lf 7305631303900850290696) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 12685058197) (lf 1035953265466703936) (lf 12685058197) (lf 12685058197)) (node (lf 16644833492) (lf 6272586616372495335436) (lf 16644833492) (lf 16644833492)) (node (lf 3260743) (lf 7674755370644922777670) (lf 3260743) (lf 3260743))) (node (node (lf 120409073868947) (lf 981870488190664732) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187618644951072) (lf 1026937270790029396) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 130307766132933) (lf 7453232284685629177876) (lf 130307766132933) (lf 130307766132933)) (lf 3506547)) (node (node (lf 1008894837821505680) (lf 9150539922645040398388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101532530700077023240) (lf 1103489673193881656) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 974899) (lf 7674755344256643710998) (lf 974899) (lf 974899)) (lf 98965107114036))))))
set_option maxRecDepth 524288 in
private def p34599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2200cc6550031194e32980189fe7017c7f94f6981063da27aec0831eb93c960348f248837021420d40a780fe029a051c07f01451076042841c88430214210424d80ce0932144c08305110a0604182808507020c1414f1b81063c6a143c083050d3c760418f1c87c301a41f0414780ca051a0a6c0650299053e032814e814301fc050409f80fe027a052c07f0149052e032814a829301940a445858c32161226bc61b09ad0c0630e83008c67185c3194f1581023c520c1c081030506060408180830f02040c343e380d20f8a1f2c06907c90f7e03483de9e9b0e4c7a6502580963d02811c1af201d40862268640a03f0aac32046b18d6209da33ec49b1cd919ee2758d34816711ac05987930cf619f43c787910cc6194c03883cb003140760ec8f9780ca3e5a80dc563006d40662ee8640a02f098c75a50158da21afe3ba86bea027155c2ec5011889a3cc2807c0e103f13fd62f086408e97038403f80a1013e07ec2f282ab1e3106fe03281d9028d06f60df863f03791b1e363818f031a33ba363cd13032235c235cc2770d721d2c33b8ff501151ace36386b2a01b01147a0500b80923d02804c5e508a5401e0228f3e80e7011403180df00e540162c083bea007135409950018a9207f21f3c06907cd3f3e077849e8d2b3f3c34a4f8381de126a389c6f10e251a3e3c7868e8d5b0acc0678f83051a1ab27ffc1d9018d0a1604182849ffb012c794423f80be08fa340c68101653fee078846f018d3e7e7cf808e8dfb01a437e4ff98df2198a32dc05b00fa196c7f34ff78d221bea7fac18b03f11de62c587790ec13e867d080b29fe70ad47c14ff181e23fb2386c7910e193fb604180c6883f021420f46fd89d6052229cc5390a6119fe059867b0cfe1e3c3c186630dfa3fb41e74423810a108a7f7c3f709113fb600480709fc73f8c2114feb8076023a7f3c46100b60e1c7f34fe980b63f9e1f883d08caf035423585890cad3f9638e848a9fc700a40634fc1856a3f02342c68501653f86059867b0f1e198c0384fdf89aa13fa79ac53b1e693e4633387208caf0fcc02d865692d719ec05947939f2208fa3bcc7930ef2181a356c08b12d61ab27eec549093d3d2e0298f4a9fb714ec2474fa19f4209027ccc01901663e643294fd98e961ae27ebc0fd1f891c0e37887029f173e2c7e44f9f9f3e02ca7eac67d01653cd6059848f1e6a19ea7e9c6670ce53f46254852b0a0909d603d82748dcf1e4c3734fcf8ee21ada7e6c7250de219e24fdc6b912d71d2c33b46598cb21c92493c96b13f60454493496b8226045c4b546838d0602ca394c7930e513f2e16482e88d8b0b241a446b18d621b1415d4fc985920b9a3b9c0e10ee53f1e23880c68d4b037c3524fc580ca078418b81469f7f0b247df4fc38f1e1ac27e0c0b31f423e0a354c7830d51199e3c186669f4701740598fa302813efe173821706911b963ca86e49f7b1acc36382bc9f77011c7a046718f2219c27cac6071f2a1d4a7d7c07b00be081c7d782770d4e3ee63c886b29f433e843544fb780be3eba7dac1cb031e02cc0468f9f8cf61e3c33746a580fe011404f465b8e061966059865b0d09194635286ad0ca2196433187011f3d3ece33f80b28caf02cc33d867f0ca2195c33186fd1f3f3e7c0384fb18f061bf27d7c207047d3eb60d781f89f570e1c26f83d49f5303bc7d3c54904013e9604582bb0ce21b1e3c886c68d0f1e0c3434fa38d0e3e863c1867e8d9319643644f9f80120f423b9c07f035e1dca7cec7710d293e6e3c786a48d231e4434846f98f1e1be27ccc7910cf91c4634a87710e21061604081849f2f03f40a346898d121dc43554f958f2a1dda7c9c6590d591d9e3c987669f231ab405986590d05062604081889f07081c11e4189820a06223b9c04d013d197632e87728db702040c446618cc21b6a10bcf830dc9085610a82170c293e3e04a845c9f1b05ac0ca4f8b8f0e1b363c986cc9f0f18747c34f898c4a0f342704f8785a20c027c2c211006d1b5e3ca86d69f071e543654f81894e130a7bfc13f06151dee3bd86069efb1a6c395c7890e551cee39d87950d313dee09f81648e831d043a886ec9ef31c9c7bbc7950e751cce3ca87329eeb0ba4369865f8cbe1cbc2614f739eda18527b8c2e91edf1a6c367c7890d9d3db601880330acd3dae293809503ee070a7b4c21b0505138e314813f09c53d9e29185e10766114a250c5dd0a32105c2294497892e02ec2504f65894a13027b1c01f00660ef27b0c35f1ebf020c10682829ebb083414c82809eb7147c0fe4f3387263cca7acc08508e60e4c21146c58f1e1b127abc36306bd3d5637f8f538ee21a227a8c3e10b1f163c30a4f4f817e030c01b4211841e084430a4f4d80d211cc1ef4f4b85fa04a27a4c63109fd3d1e0ec81f89e8b040c25e4f438a3e11627a0c0e71e7f018c0394f3d85fa04ca79dc0fd0255080e28f845c83fb080c05c81fc9e7326b41b18a7c9e6f03b41614f358f1e1c72799c08508e6106a798c5470c813c9e042838d1e4d3cbe2378f2d80d20e2c1f04f2b87260e2c6d24f2980c603ac0394f27886a11b420d4f2588de0f7a791c235044a00da790c52706d6190278fc5270c813c762e682849e37084c14047558f261d5278cc51f0c813c5e20285069e2b04340c14f13895e12c401b4f11859a0d1a787c3cd07f9) (ReplayFast.packedGroup 6 0x9dc7dc8fd508ca19f2248cfd71b9e03ec0e8804d01aa081c02f82b100f612441818ff30d4e1aac7c986911f723d4c341827702820a2c04f818b0a5912467eb8dcf009a2fc406a82b120b2062c0dc81bb0d6e0a2c05184250c82407c2268e5d1cda00fc13183f700e239c4335866d0bea1b2439282bf0c9a124235bc0fb03a2081c15882770d6e3e743b5816ca0b32fc482940b380be03e401e815302c2373c72a831703c205342758e651cde074c0595057a04239b2296c16f0a5a39ba34ac16d0d2a09e282ac34302d9414e17e804f13f6028409982ad0556413e2918640a09339b45f1c4651cdd1d2e798800b03b603848248fad01c2076c06a805f056201ec5f181611806013c81a874b036e080429b85491dce3ba432081d308ca0ab480f870b0146413c76b5051842208da5f1c0e103b6035402f82b100f62f8c02790350e9606dc10085370a9236d46db864103a61194156901f0e16028c6d2904f8e3a10943c4504981c2076c06a805f056201ec10081f90a4206bc0da8fb5209e013c824504f81c200f40a98beb0a9237fc700864103a6119480f8def1f660fdc826c66700e141260708be31a9e15246da8641209210945f1853703a236dc320846508a21c2c6d2871d0f11411e2328db6a07311dc79650338b0209ba808c61d0c2e0d02806c6550d953cc6005820700f63cc48068d13051a033c81c500da01a03240679046a01b081c03d900b207e309a7cfc207056201ec69c8ee7051a09dc7cf86b09e633cc40398c809f3f0ca47cf4f319e6203748068cd101c2403e0ed8fa69e6303840ed807f001640345e990231882013c81a900f036e3cc414580a3202232dc0aa8c59204201945e981db00be0ac403d903306063fcc7c9904b818e117c34181d319a540ce0a38109020e40b42f086150afa114a808c425206a2f4c07081db04024044668903318b23ed618b8fb4a06714dc02f82b100f6074466984650e161c74819848c9e6340d40278bd301c2076c10382b100f609dc3588fbd0d6a1aa4100823d065232dc8198cd11e624044824c2ad0145411e7d08c26a08b1134051504381923cfa820cd13207f0a3481c503d83c23e5a81dc477018d40e6358864b1f7940de0ed90229f7b0ac47de8276a06b013c07082ab036a027a819c5f504c63352818c1d3205f11ac341502d8062041c1808236a0572fac8108dfe9fb716041e04f518e721dda3b5c34306e9002e0058e430ed6323c7a5cf5102ba35fc7eb81571bb13a5e33086069d1b039422480a29a371604589c38b078127ee02681330252027c053803101ca3d9c11b476b8016390c06c80731a36063c3b5837704c23a0a3b5c28d056201ec79e80070d6111f62ef82ae857b022c4fd827680173f6c68d80cf051a076c158807b057a35fc0c88041011619bc7e182770016402c647816102a63a0c6ec8317029a13ac74b8e9103a611ac38542bd9a360af47418fbb191e00ec067828d03b61dac0778e9502b6376407e81491626062c04586730cce11f40384b1380a607f42778f3a8ed700ec0fc82010316022c339866700e2056c6ec854901fa052474a847d89d60fc474842bd9a36033c14681db056201ec7eb82611bb2323c02e81d1007640ac05d80ef1d2a1dac0c5808b0ce619bc33b86670e161b24038847d05791dae74a8261191e346c7a5876b03fa00cc28e84d509de3a3422a83df1d2e0fdc2168e9109be2c4a815c03b00ba033c14682b100f607e4100818b011619cc33786770cce1c2c3648071057a11f42a48e949fd306d40db86409fb73fa47ed50298a3e07fa813c391071e185280fc04f055a11440515017855a407a7f4cfe91d06076c8118d7f201a05846474ffb83a611947d94fef83a61c2a7f4c1db062e408c6ec8d7f04c2054c6474fdb80e6323c0ed8fdb1fd205847414feb88a219027edc073191e076c7ed8fe9a04635fa7edc0e103b607e40da81531bb23ed67e2810706be0dd27d7c6d70d953eae15686409f4b03bc24c4fa180923cfa7cfc6b50d523fca7adc657202d3d460b18e828d630ac43584f3d80ee3e92356c0770d5925ae03b8f9e8f27017c3c9479780be3e823cac0cd1f691e460348f508f1f011c79f46578566195a32dc4670cb5194603086508f13035c7f7478388ca3f6a3c0c4691f551dfe2938f5a8efb01a47fd477b88c63fa23bac0771fd51dc615a8fae8ed7014c79e407180b601c20b6c07902d908f602f823c811f01dc047427780f609da0b7c07902dd05c603c817087a301841e8408b80ee022a204c07d08110f3e03083ce87ab01841ea43d380c20f4a121c05f0485090602f8240828301740a0440780fa101a205c07d0815023603b808c812301dc048427980f609e2206c07d08191d5e3c4877a8e6f1e2439b47518f121d5a00cc78300311c2e3c7896a8deb1e3c38546f38dea1bca377c6f50ddd1b5637a86d48d871bd436146a18dea1a82346c6f50d191ce63a887388e5f1d4439747198ea21c62384c7510e111a7e3a8869e8ecb1dd43b547638eea1d8a38bc7750e2d1c1e3ba87068eb31dd43ac46558f2a19521c4c79507111d7e3ca87648de31e543af464f8de2193a3a6c6f10e991c9637887248e931dc43a446e18ee21b82351c7710d45194e3c886528c9f1e5c32746078f02181a3bbc77f0c0d1bde3be86068cab1ddc30343898dee)) (q (ReplayFast.packedGroup 6 0x14b466443cb89221ae473e83cb1c9a09848238caa87973a6c1038e2500f20ad46938bfd03b6098465580cb00761dac6ca8fd71bba074407d83cb031606c40d98f5b0516014c8338ec3206e0ad41fc90568797076c10382b500be07f40fc854901763b34767903108ca198c7d9879300e200642c383cb07020f84763476b83b6081c15a80f90322054c6ee83171d9e074c3b586949eb700ec06582bc8d73124400582b30d723d6c70f8d07040e412c6b08fd71b8a09840ab8c6ca09703640c980411c713d6e7ad904b02ba055c6c48fd71bb5416e1648346a0970acc103904b00763d22825c15d19de3f5c0ab8cfaa007014c8014f5b9eb6098464e5021885a02327adcf5b20423d6c01c820701b20acc0a88261184e3104146818f008609dc6608fd905fa135433b812f012200cc21283bca04309846138c5900823f5c6204f5b840e0acc7a48261184d3d2606c818f1c730a3415e46b980160acc2488f491c3e341c7088207051a033c0ed82770d6a3f64333867704c231b401d80710eea3ef424086b901de38e27a4c00b0566017c24880790166348c72380cf03b6098464e8f491bb60c5c0a684eb1d663ab40e98f5a9e93076c03c81d102a636247d48d2300763ac4810870b0cc601c41fb83fb07e23a9c75a8ead00aa0e2c26a8f49077a40ae1e085e11e85002e70b800b1cf112460398491195640ac726904782ba055c6ca8fd71bb940de1318ed0a05727ec81b8ddd02a63652248c073092232748158d891fae376c81b81571c8d41060dc8640a05740ac0ae8e46a05727ec0a98dda93f703840ed81f9036a3ed2225c0e50376112c050449193f603940399047209627ec072904701b24104248905b1fae055c8318fd7009a039423c90650516027c05181b9037640aa832c207056209dc3b88fbd0d6a161c2c485a90cce37dc0388f2f007e37ba82dc0e500fe05740ab8d4f1fcb01940f08fc693f73f94070807320ba412c7f280e120ba410424880c920b601347eb815717d637fc832828b13f606e40dd90671bde00fc83180c901720ac41fd9057a0ae01c2833c2fd09aa04bc01882370b061902832c2071f7a17d4831c2631c0541861c583bc93f70bf44fd505f806a0efa82dc1cb019202e402f82b100f6416c0ae81571a9e0c5c0a684eb09b236b423183f10cfd41760598e10a0b705746da4fe580e6411c7f2904b98da05746b08fd702ae37127f2d04720821244027826320963f5c7f281571c053f967eb81cb01b2081c02f82b100f6055c6ff83fb0bea3ef414580a3084a3f9482cc4651c01414e30b8640a097412c0ae8db8a097072c06c8207056201ec0ae81571a9e0c5c0f0814d1f8613ac3c985891b59411e03980b318da38440ed81f9204606d46b08fb502a63712820c00b1c2d40fe26f8140a04311947594fe58e163f927fdc6ef0c0d3eae01882368cfb046c10f8036892302cc005867d0172037c0728cd101b2072c103805f056201ec2488be38d063e4c7ec8be28cfb002c059867d1ff62f4c02680d90396081c02f82b100f641046688fab0d063f6413b828b013e028c0dc81bb20413eae8208cd117a6013482981b9037640fc22f8bd30ee2161c2f78fab0c821774051504197a60134103805f056201ec24886830e163f6438e82770516027c05181b903761094320901f1982098c66a85f507ea122a81fc28b2042028a7fdc04d1e7d3f0e8238db48cfb072c10382b10cfa02e406f8c41031a03e434a834302a2316418b83748cfb081c158867d04f20d0c8038c4102a231647cfc3171e6307841ba467d80fe036402f82b100f63f648038c4102a2316403281e1209519ee2ec85570aca08da248c46519a502ce005820700f63cc406a80b3208202cc798800b092203bc06a8207056219ec33e8f9f1f860a3401d82771f7a1ad47ec86670cee01c424087749f87017c03d8d3102b633ec80e83031fe634ec3548ffa8cfb19ec06a8207056201ec7eb903f03b6081c02f807b1a7233ec0e88fc306860dd41818ff31f2619f43414fc380f609e47dc8fd50cfb119469d467b840e0ac433d867d051a41647e182768cf7076c06a8207056240c4331905919de34e401e815300e233ec1f883170cf6053282cc6630cde0354146803b0eea022c7de8071032212046da50578cc640c61038f9b1f862f8e11e827906061daa248c0b31e62002c24881db01aa081c02f82b100f61ae43a58d3102b633ec80e80fd060605247f984eb1a763e4c8188d348e97076c103805f00f63f5c1008cfb0a6e07442a48d391a76119434186811f261d2411e813f0a6512460ed80b31e62002c10386b919de124433e8153062e33ea248c0b309211ae606a82b100f60a3401d86b88cfb33bc0b08d308923076c10081f90a4207141b2837481673cc406a800b040e017c158807b0e9602cc6b8866b1caa3f5c2488dcf017203940e88e6d0cfa0c0c7f98f9317c61a0a33ecfd71b9e0744103805f056201ec33e86b78ed609e233ecfb917c63f52335c07b040e02cc6b8805f02b6373c0f080fd028e052418184eb1cde3fcc73281d30a5b3e4c81744918e9601ec158800b040e3cc406a80b31ae23f5c6e781d109220314737804d17e2035482c81b9037614b4051905717e2035402f82b100f611947d986670c82407c72e803f07ee01c2296c20700be0ac403d828b013a) (ReplayFast.packedGroup 6 0x99c66880d120ce309a022c00b008a373c6b882a502aa3952022c1c9015203245fb82b5040e002c6ca80d10cd61a540ed80448d2b097462c404583f2062c07d869506860dd418f86130c220b6c16e86b502aa31040228cee8d6b32dc698804580c6409403f8045018e00dc23b839c8cd7076c6ca80d1019207e410085210cd6099c613466b84ce06d45e98dd8879737fc0688cfa86273b9c0688d30854b099c64041c987960a940e48e1102c605740ab8e2d1ac23f5c6e2427989d6052c1898f2483930a941e58bf7056a017c03d800b04f2072433586b501fa3f5c0f0814702923ba472a830309d6073c3b546b58cd60ad4103807b1d7a1df406286b502ae2fac6f28e0104d2380c5f187930b121dc25f1cbeb08d61dc63b88df68d6b1df4062866b056a081c03d8bf11caa09a435a877181e20b0c24f849b051617942a187711ce2161c797845a8efb3af407882b51b6e055c700903117c619bc22f846b1bee1df4161849b00fe0a2c212877519f536de75e866b01e20ad4103807b1caa09a45f186b508be1df401783e120de0b0a248c5652035072615a820700be01ec3358db7017207240f08f0102ae12443418fd91d853c0612d8e549b6f19ac13c82b500be01ec78080fd1fae05247748e551dce13640e78db69e033af4780815709222f8a780d04917c519ae15a81630cd53bfe780846508d63bfa780cf0908c63c027a3c5950c2936de232853b17fb41c4340427997fa36dc13c80f11f8a3b3e0158fe484f3017c10382b51b6e2ff403d81e1062e3e7c0a6834304f23ee413484eb0d6a072c0ae8fc31fa936de6db816102ba39526dbcd7102c636725fecbfd1b9e05746a74bfd82a6055c6b842a587962fdc00582a51b6e358407682b5040e076c0fc818b035e2ff46834db781da05840a98e2d1d9e37123a5c4a91ea21392152c00b01da403c0058bf7079636dc07682b5040e076c0fc8201035e06cc0d8874b1e8e3d2c07e814909de0a947adc053025d0a9630e82a49e97076c2488e0103a62f8a7a3c0ed03b607e40c5815b17fa34c23a5cdb703b60ad407681f9031606bc103874b17fb2ff47ad4db781da096c0ed81f9040214846db90629da336d40b08ee69b6f3b4403f8fbd08be2f8c0e98ee902c236da768ced11bca05846a74ed182b6054c6ce4e95836a376632082a90585124682c8dfe87972fdc15a820700be01ec0058dd9079631b464081cb1c86096c65b815909223162738c0f11ce13a4629286409ce30b0c737c2a70c81390e64081cb188241740af81511c851ad67388e651cde16240e986b49bb3002c6ec80ed201d390e65b8ed118b137660058bf71b2a0f2c63681db19a6074c2328be29b2b09746684bf78796323c5fb8f4b1c850c4e1898d7f872e0e5430a4bf7801603b41e58c8f1e8e35fc6ca8e8302b6376407e81d9029213ac7488bf707e23e9c74a4bf78796323c6ca8e8302b637640058f471afe03f40ec814909d240740768bf7063608040fc86150a4213cc0d886410b922d1c19a8ab8a0eb1c0c1e74f4781da05840a98e831bb23b3e0ec8f471d9e3e7a839c0e90f1d3fee7fd8346a0e31d24299506f8516161c3b8506da04e0ef2835c1b50c8141a609785250385419e0ed8faca08b0aa48225065a0ca033406d8d38a0cb344c0688e6ca0c707141b58f36a087011c821505d98820634640505789d6052a825c47707c1411e15a9030a06f1194385502f8c92243a7ffc0e305853ef603281e1018d3d262ee85d89da33f5c7cf8c41068603e434a42a58c820a941614ecf86ca3ed2766c5570b093b1e7f986a71f723b0e5fe82769d7b072c0e88dce9d37007479f4be3856a081c03d805f17c539f612e8c6c9c9b01947ff4ddd8a9e15c26cac25b001534ee0ed81f89a6b15742ec4d2787060f3a655c4d902912ff614582c287970974005c3cb001639f47128e9b1d7a017c15a807917fa32ac0b1815b02c239346ee8d9503b6408c80e80fd1a4e0c0c0a480cb1fe63b3c2758f9303a640bc7634bfd97fa03247d04bfd9cfa3a6c1038079056a3af48058e4d0396057c0ac8d951bba03f40f081491d9e09942758ed11d8e162435ac46b0f2502ce02b83bc80170f2c005805f056602cc5fc8e1f1d4201e435a8c9d01aa058c0ad81611c8e376c6c481db2046407407e8d230636052401d84e909d63acc30a8ead03a611ac32b870b1d6a198c03883ed1d4e014c2bb84d50d73409c1e046b59d42387c03c82b32016391c06c81cb02be05646c48ddb01fa07840a4814709d60c0c7598ead08d61e5c2c482651d691ac600f8f3e8a5b08fc00b83d088f70c6c30a40b380160acc1e5807b040e14b414680cf04ee1ad435480b31c5a1ac41948ff28167002c10382b30a5a0a3413b8fd90cee033c03d805f079602cc0e5818f1e921a0c7ad8091008611ec1bb86b088f732dc76b8ffd1dce11ec7de452d879614b46838e2d0d7241740b1807318d91ae60ed80e1204635840b0900718d914b603d800b0566017c1e580b301b2072c35c8d3102b2057c67d8cef03c203f40a38149060613ac69d8ff30a5a34d235cc0b30396036403d800b0566017c1e580730d7205740b181571b3a37940f080fd028e052418184eb1dd21dae7f9852d1dbd1ae60e580d900f60acc02f8cb702b2057c62c8c410923078407e814702920c0c2758cd31fe6))) (q (q (ReplayFast.packedGroup 6 0x322473f83ed1d0143262a8856d1d7b3af43ae50c7880a3b5a414c82910554316139813f1b8540ae042807f005e00748158454a18704547a550c18222130a67ec0850102146c2874cf7a18233f42138cf6a18310a42158df0a17f0ad438550bd817e02d4042807f0bc2422285dc15b198542be0428083015201fc017801d0bba42ba85cc777216f1cbc26050b58e5e1dda859c52708b142c66b58d5b031e33a26acc5151ab142be1e0845aa15b1d6436850ab858e044c17450a9858e0ba2853c5510ad9342e1398d0a9ab30214040850e9a17020c6ac8d0b031e06446b34d0b9ab201fc0418ce5031a342a84dc4050b811fbe04280810a2e426a3d7c7af022a044c3f747af8f42045c3d74f7f8c523dfa852c55104e610142e350a3894e428608b8f74a13f0ba484ec6d50e6141a603f802b003a020483481bca13712b428850998b1a1852817c7650dd523a681788e8a12f1d642b54d5980fe020c0408cff1c12064c6ac509584e63822849c03b0ee3119c3b85091810a0204847c4b30a25423637386d8a1171bbc1a45089893e1162843c085010212cc28848298c8620a2842c0510145420e10c821b0c29420630a821b06bd41fe763836b014141f620e842320f71464780507983be0d6c0c0507781da418e0ed80c6a087147c21f86409b1b367c1fb8d989af311dc1f248d788de126a45fc20d050122a62d885ad168121ee2d385ab0b462cf2187c1db03f2080427783750a420c3c3bec4b31cdd0c3e0ed826320860d0483181f906d208041ba8521061e22a443d85eb06d218743208227045e1df42f348a9906e191c45f48658aa215c2187c22f03b60da4290861d0c820dd40c584d90efa0eec83b835f010205a40ce819f02f206fc130825b04a2089c2f385490bd6031c43288d70b7e0c3a3bec1db06d2187432085dd0bca1df443d847508e23d8430e819f08aa226e02b86b890f73fb4063808106bd1df6032806700d2030c27685ef0c1e1672187c4a7061e13043be87271eee141c45484291846054c67b486590f621941d4889a90f70eac1d2887a8efb330c0a98df0861f01a425384c30e4e3ddc283830f115230dc6218d9719e2369c6c0877d007e0a340f748a99152191c4194c378852109c675430f9af2361c6728d8b186e36342c4803b01960c3a83bc5cd053a179a46bc8d70c8e20fa837d06f161e41ce3218b0ca0df191c833c64b178941963258baca0c70b4c820504383b6410a82ec5b907c1416607780e119e10c3e23183f10d6a0f4a183c3070bfe0c3a1cbc3970b2a0f82824c503080d41162cd824ca08713cc100504183b60dd27c8cf91091540c628d81c4a037042c36d501380ae00da359c55f0c2909d615882bb0d6609d2803c4eb03ba04140a74ee988e63ba27fcc2d106d20c027ebc1df06b60dd27e1c35b05013eb627783bc9f4f149c04e81c69f3f153c2b64f4b894a130a784c6f10ea53c06259850c826703fc0c0412d8266007c096449d81ca1272774c39307c13b462b583c58ea21da21ddc3bb00460f12763c0e501453b0e1c683bc9d7b1b541734eb585a60d7a300c7290eaa15ac30084c09d6712b426b4ead8766135a753c60f0b0a015c1c783bc9d2b085c7e54e7d84fa3d5a73cc519082e142a738c51b1cdf05f42864e5580f201f45fc84a70e7a390e39584c29c07048c26b4e018ab6156401b4df7895a142a6edc3630c8137660fb81f5018d371635f86ea9b6f04640cc48fb8d860a42429c8fb0c96214a6cac6e50d313626164834c9a7301f403b8d389ac301f403d8d129a73120c2184d2980f201dc0f681969a2715442e34c1388ea17ba5fcc4a70a0d2fde38b869c97e3017c3808fb11f263ecc008823e97d701fc07080c697c714642884bd387160f7a4fdc41f08460e3410146fb8ce21bea3bec0d7019603546944771870e0fcc3b5c3d10d6b3fe403846ab8a42071a34ac4710bdd19ae259850a8897077408281808797179422d431383ba051a15ec4b30a2a142a154c0ff03ae06740c041ef856a081c15e41c981a2010c216808e8153176c809404583020614086850a8017002c0228e7904ba32740548e4702c6096c75040a984ba327412d8ea102b605846ed8d8903b203f480e814909b213ac2748eb31d5a11ac0548d23007607bc06581c883df03b41f88fa71d6107265fc80710cc61be41e983cf0b120e041c18eb51d4e0c6c02a84d50c2a15d41e040a981da3eb2022c00b0392032402280d301ae032c0548e6d1a2601fc12d8e5502b63f946e740a9a01e02a2055c1d9040102a669c80a920ce3b42054cc1313f637fc0a98db50ee606bc15482a703fa151432040458392032402280a918da384406690071a0d02a602281c9015602a45fb800b06260f2c225866b190232dc0f7815918b203f40f081470292334c18184d91fe641c4355466ba0860722225c0c904ce32040668c27009a4114225826717a641048228e6f013d0f2e15a820704ba390a189c04503922fdc005831320e6320406d8cd08627419406482b5040e401c7214045801639f40e480c9201e0724064800b008a36540ec80d103f20804290825d17a63a5461342a583b60802022c1c90016011406d8cd11bfe099c0ac8ee6808b07240648045054a1e3c64042a5808a07240648bf7056a081c00582a503b607e40d7831307960c1476342a58192) (ReplayFast.packedGroup 6 0x30c05b849a988b018c622517b8c5e19543c24fdf8a6e3f7a8b9c3eb19853f7e7ef80c3016e127c8b948eb8b5616c44755179804a006c097812b22ef187478f517380c622cc66b4137856601643418f93026e08f28b6c0c3016e127c88f8e5e9fbf45b41319173116645dc8bc83f90a8201a47ef910f1ddd45e6034910f1e0945de45983ed07e645dc8878efaa2ef45cc2a08fdea2eb127c6de51739166443c6dd5171840235ca8b6c8b3018602dc8b6849f1b3d45b6459854100d213fc26a916ca2df37840ab8e50a2db443c8b5cee122d30fb476c4fdb8052006c7ed4d118372027a682cd051c1e06446884d0583260634682516780d201946e681531add3ab62918eaca2bf179404e845c916712142a088b2a2ab0bec1a0489f912a0f3444f5113a22230cc60b818f186144468888c1d03223182888c193031a306a459c64512151fde06080b7040244ca2a0c0c1016e018c2a088b30c6244443fb9113040245541f883e91966135489951558c62448a889c06900c600a400d9155196a444c8ab515580c600a400d83f107d245527ccd15719691fde888854122be1fdc19488128fef1504888915f22420cbc3ff84850fed204e7cc8812a2bf211424288589167150445984f12222030405b8201004a006c8af915b22c205640a89135025e0cfc8b2c06900c632d41f78cbca26b01a40319134a2c70cf43195135988e0fbc61f48b3916644423b5c017000e1daa459c0c1016e08042a0863322be456c89a9161027e0cf4459516180d201940318c5f07de315a8afc06900ca0fec1f88dfd22bb055c735515b80d2018c64383ef18fd21461b28850a2b3153c2b5515787e20fdc76a5155a22632ca8a9c06500c632cc0aa8c54a29b01a48a6915187e2453e1fb8da2a29b01a4031914b987e0fa461e513380ca018c8994f99890a206a09bc13b026e3e6237dc6fb01194526324848aa28f0fc41f78cdaa28b178c32051438e5e44fe08b84c6a2430cec8904ebd9d7a3e7a899c689226644fc61d914182b230ba89fc06500c6057c89cc15118a544ce032868900c6312c619815518f544c6012801b02560da409746898d12058c0ab815d1a911a263448d6b02b6350a344c15302c23722121c2430d1205023dcc7fd1e3e1ee2897cc5b02a2310a892c16102a6379a72cc1571cb1447e0608fa7816e08026bac15302ae35d273ac06500c6317464281511889230e19f812e90ef0dac7d348518a3605f40e0454190ee150488f833d067e018c012801b116621440f887f72266030c05b806500c613c4461813f093e316a428d11f0c620cf443b88b30a820cfc0338063004a006c3f08e7510a244c40979125227244ba898c06900ca018c278883b105a04fc898513980d2018c012801b025e449408b8c3f0b12311a73ad11f067e18c43f0833d10ee22cc2a08063004a006c88b884b1cea44ce0979125022e311273ac859018602dc03284f1107620b424f813f0b5e381a459c81303e2201a43bc541018202dc10080c300c61d3e24f8c828a83447c190833f067a44cc89c88b31cea21dc40587e70a820b1c08b874ea27b1b3417448b39166193441b51399cea44e289dcd4d0b12355289cc87703e220b273ac0250036447c19f9133025e030405b86310402019473a815702ba354a73ace7500d20fcc734513782ae05746a8474f85d21b3c3a75133816e447c318833d018613c424f9132a26b230c0f8883aa267030405b820100ca3c348998877105a202c43881f1027e3742899c0c1016e0804034806507e637e40ab8e66a2630f3462b512f822e30d2896c3610c813c7e1b48f1ea257146c3205129822e4434893d09d1f95449645981f1106d448e034806500c6378c65a81571ca54486033806505a20c7a88fc0c3018202dc24f911d8402446e03280632232379c65c81571cad446603280632232316c0ac8c82a233058c0ad8dd0a22f01a403391158aaa1672889c5bb0781444643b864d10593d463128f511f11443e06180b7093d443608b8f4aa2170acc3c946518ca208fa884c1dd0df9441e28d81c6a09b12248268720a20b3d3c1f05103818a02ec1005101871a106a87fc0f9032205ba87ec3651e3d43ee2818170a1f3074407d8140a1ef01740ea8682a1eb12d4879c39b0c2943c61b581c30d5643be07f86daa1db2c242f48b0ca1d711d42e8839b0839259e6ec90de8bff1d9439f45fb8c3e188431185ff0bf61914321864712ce1dbc3778afb15ca43ac5788a410a2a3c041b78169069229ea875c8591612217452085ed0bd20dcc1b780c7161a29ec1a3834904e605a40b589ab12a20dac04985211bb2070a4b3cafb15ca259c42c8b0910ba29042f685e906e60dbc0638b0d14f617042e18405080609cc56389ab0a3e125404b85e508b1259e5848af10bd20af458684030b81248e4918113022e259a491c923022a27da874c065029200ac06350e78a0a1cee39d8196a19f022486750e589561852175c3a9098e1cb439887590daa15c430182eaa1c70ea4870c5510ad517f62fe85ff1ee9437e290854aa1bb12cc2858ee909d9436e1d48600a1b318f431d81c30382013405150d78b4a153c2b5842f0e321d6a761c58500ae3b0a768c5511da2170286ac5510ea61d7c2e050d38aa61702868c63d08b1433e0cd8f7d0989433602880a69a6b02140418d34a197)) (q (ReplayFast.packedGroup 6 0x32fc61f83a1199e18c46158c25008637cc17d8db11c8209a40c5836522aa32a414083030d5a326a6f9c06900c632fc6158c25008603340e781e30a9637cc3204c2b83c630ac2a591350c810e86034806307ea332c1d08c25226344d43208c2b9b6230aa1d0c06300d20fd4665806518ae073c02c802700ee03340218df30c820bec8988db11c8213d40c58365034e45541408c6b0606326c07d82b5040e08f435386710ca60e840464df3818602dc034806300b2009c24d84250bca177421c82831992326c23482b512d60a3412d8ca8802b196411d88e50a6e37cc27a84ef002a1f4426f88cd055716cc8ca40158476196489182ab03c6152c00a9135818602dc226849a802b098c11d8063002a30b26f9c1e30cb208ec89182ab0a96018c6f98c3d07d645f42268015182d37ce012801b1be5448e012801b0a861474290812b1b750aae47286590476392c1558cb10c8141c6032806318aa3eb61f48c5a9cbb0fbc8b94dbb80c645346214cb180c6009400d861d0c3604bc5e340158cb208ec0318015026f098c6634015819a01dc47286590476392c0e787d109be11ac03180590706010c12d826319620acc34281370e0600523e8c06500c631541f58dba855711ac0e7806500c61f441558dbb84c6317a3e8c0630b120fac61e82fb1c8244c48c281b909ea01ec15a8c23068203346dd42ab89be018c01382f90556098c6238c2d1c8244c412d8db106ca13bc65882810fa20a3465142ab80c60aac61591969c9708ec32c806900ce018c6468c8919160fac1318c949c83009400d8128995f32bc320423b9c9639041fb823b0cb201a48b5879d2245392e72083f907ee08ec034806504c637f4782879d22b9352627f8d4909f91e762a4910e8f371e6c321879c9c83196411d80691daa390477783fb04c63bca720d10f00d2196411d80651bda15240ab8e5a9a9715542c24c358f16463a11dc65900d201941f683f1226a08ec8b58fad1bc108ee1f983f107da1964838913507da196403285490476352c0ab8d6c847744d42a48c350a3e14dc1f983ed0cb223948c1916d09be055c731823b0c8245e46d884ef232a09a43e88e4b057220ea11dc3ed0cb20fcc89a854902ae398c0338e4111ca137c0ea846b22fe397403e838704d208ec725516d80ca098c6fa513587e20fb432c806522da055c8878df0a0e3098c77d4dbb86061e5a61acc3504c636ea7d6c1570a9239426ddc3f10cb2030c05b8069093645aa6a4c4cd09d930d61f983f107da196406180b709363bea32cc8e5018602dc0328029003636ec32c83bd09aa466c61a83f107e635546de9071093130d6031802900360ef426a83bf018602dc0338065185e30d489a8c4709be310c2c484991f5a445c4644659a30e1962620c06500c6073c0ea8c4a8cb323946dd8d49233219648ba919b18820fcc6de90718a92055c6bb4c4189be075429b846b00ce018c02c8c43186a311c21a858918821e0483886fea337098c6a4517580ca018c61783f304c6355232cd1991b76352432c83f304c645d211dc2b301aa01647d9806d1f6204dc00ac3d5002a08ec7d15175818602dc8ba465980c6443c621448d8cb212328cccdbb07e235241f78063232f098c623519591be13bc4654dbb9a9201a48ca8dbb1b5e01a40318c3f07f6098c6d94f1184e63c428cad10f232a36ee26a8dbaa32b01a4031854900ca30fc8c88d4ca327030401286db06ca060a8c8c1571add462e39886d505dd35268c58d491b75462e8c580c3016e127c2a491329ab7140c6ad4d49a316030c05b84d51a923f746b54d4980ca352403181571875462e0348063231613548c6cc3b1b360fc46cf518ba31636ec6cf518ba31a018c1f8918a8a671d34299518d80d246328c7c5fb0c5d46366dd8d9aa31736ec61d51898c2613b27dbc83b0c8e23326fdc4df119616cc4664db1804a006c1b3836b0251354e10387929a230ad47db4cd3818602dc223849a995f009400d82fb036204a2650c51f077931161b18180985702dc00d8d1097af00a400d861b0c320f02472c8e5188a01a403180290036354c6fd85490a8632ec6668c8517ae336c1f58db097af018c5eb8269195d2f5e032806318ba073406c80c3016e126c318806300ce324c5eb8059004a006c0139187198a334c32082fb02520d040c5836b03720d941818c2b0502010c3568ca099a71094031806719260acc0348ccd00b2009c8bf85e50bba113466982831856119c6508043051a25aa8c3c4d5230d37ee6a98c4500c600a400d8dfb19ae0fa46d8cdb11989461e8bc84d522e1460e012801b0c3a460a8c2c063004a006c01382fb226204a426a836b06ca0a0464c51838c3604ba8c0ccd1085630a26fdc0631aa601a46664d5391ca37ec6a9517f818602dc21c849a9bf70fb41fb806900ca45fc2a48dfb02ae39a28bfc0691e05354e4728d53188945c6014801b078217841de4fdf9cae0fc47294e619cb60fc472f4db189aa36c26f9c2fd025d36ee014801b1b630f041de85e122f1354e01480250036354c26a83c1077a04bc0958d758c32178478f4d5380d201946a983f11de1354e77c85491be6055c73048e59fbe1504472864311bd225e44b848111bd311662280691b6131166228d53221e0fc406080b700ca35440ab91709aa731141f880651b76354c2a48d74a2fb) (q (ReplayFast.packedGroup 6 0x7e446681a11e861434211454197ae00a400d83c1077a45c488b806700c6194c2a0858919221e7463a4541916e045c08a87b8887f13d4278854109be10fc46386530b5e232a329c06319b21e74643443f818602dc03380630766445c24c88c919b21624648443d82a2005207bc01502a203dc15583ef07e22f5c3da80630d0e10f41318c2d08a2233221ec7b505560fbc1f88bd700c600a400d83bf087a098c616443d816e006c05185e3119903de155801501ee1ed4020843d087e311427785370052006c32983bf112a16dc44f8481232a0f3447c489587de0fc40318cd5228e10a426f88948ca70344043807707de118c1f8847900ce018c02c80271e8617942ee828304c6325466a8ca3228e0e1c15a865303aa3f5221fc2ab0f6a10fc622d11f0d0f0fc4131915a887f005415587b5087a0344020807707de118c1f88bd701ee030c033806300b200a429b84f51836456c64a914703aa137c21f841b083a14042ea852f19461d2415a8680887f10fc3434c1b84c61ed221ec0d10082021c1f8847917ae03dc014801b077a45c460d8c4518a618c427d84d90d0e10f42a54687884a030405b8063208607e40c581a11e3e02341a0867306061a1c87c814103aa31c2629cbd707e200a40438c1b00360ef4622842501a201dc1f78463018202dc033806300b2009c8ad8c952086451c0ea81f903160dac1b2808d050219bc85f8ca2988b13fc318911f22b5306e8b8802900360ef423c80c1016e306c7a1852709fe07ec318915a983700a400d83bd22e21162451c5430c811f0e1a88f5c8f7b01e403b807b0182018c01280270f7a306c60f835505020dac0c047bd80f201f405b80630036121c83f843b18d91ec61818fd6854f030405b8063004a1904161836b054e0d8c0c091110f861ec43de84df0b66336a3fbc543093d14ce5eb85328f6b0054088913300c60aac03287b518a60fc43ce91248f6b0054155806302a6228c3da87f69147018c00a811122660aac8a983e90f3a32e23fbc063002a054c08891330f3a32e400a8153022245947ed87f709de13d47db47b589be32ea299ccd3018602dc00d8449093241fc2998640889f00a400d844f0f690aae155801500ca01a44518c2582a6378a451c0150556228c3ce826302a601a40328df907f637f2604cc0907ee0fe47824c099dde0fec7794bfd818202dc2939028919b030405b911f03f2151483548b387f23022451c015114604448b382aa914700540ae82aa8f3314dc3cc47b589a20ef23cdc7990f69121e06080b7004a006c0d58c45013d0aae0348063002a019465a8c57090e0aac65747998a7622ca32cc1930cb1194e03d82070ca51966066808c8557447c031806900ca315c29b8549199633340ea8db10cb21e6446684fb0f3632a413482ab199d1e6e031806900ca315c0ea846500ce323402c82b301ba2ff232cc06900c615240328c57199a07546d88ccb08ca03dc32c8521016e13bc3cd8c6b00f2228c61282fb04d232a406e8fa306060c3a612c06300d22f44014801b077a45c478f864106820c0c6dd48a380c601a46658067191a2f4405b82b319520c3c134830305f636ec6a4479b80c601a4665818b00ce32345e88059033e0684612864100ee01040689171197e0bec81082690cde32a4159870a8cb3030405b81f88a6700a400d851d1941121e03180691962332c32c801500ca315c0338c8d196a2f440618029003604fc0a8813d18fe151466684651b6236ec32085330bca178c2ef83bf083a32fc17d8cc90f36109c13485bd114632a42c3848705661e5a299c46500ce01a40318c8d016e390429982b31be514ce64d806700d2018c6468059004e3ecc3548ff30a65326e0348063004e01ec03e8c9b1992173c1414e41816e01a403180dd1be70b0c6544dbb80ce01a40318c8d018202dc02c802703f206d41b2836b184a0a0403b80d11f82326a6d8c06300d2332c66684650a8a019c6468bd1018202dc02c80290036009c31884f505f645c41de8641084a07e40c581b506ca0dac612828100ee0104068808d193642fc3374d49a2e21902658c65900c601a40328c57002a1524657c15118fd30ae2c2860f09ad196600a806300d2019462b80c1016e05441008c7e8477162415980d917e20f540098017221500560618015016e127c11d865900d2018c6158cb519660fa465c4c2b8cb208ec6dd82fb0c6201a403280151a9130a6034806311cb31f464183e918fd0bee0348063026e32fc66583f5199d04de72e8cc707d2336200ac23b0cb22394060806900ca018c02c80271c96005417d8cb1224604dc65f8c7f18ae30fc2a48caf03aa332c811846507ea3094667804301a210b41348ca9056625ac145828d0a67326c2e68282826f018c2998c7d0a92397409b453380c614cc2a483eb04c6321a299c3eb07d211ac29b80c100c601646dd9071190633640ea84df204630a41348cad0a660e8603b82b3019e1a1217dc015047619640348063196a32cc63d83e90a9232e200ace4b0a6e08ec32c88e500d2018c0e78015179a30ec65a8cb308d60fa465c854305f60e848988c20874319e406180b700c601640128077019a010c34282b50936325c212808d0316063c83c8c6685f7018c0348cb500ca314c26f846b0a650056725823b0cb22394034806300b2009c6589123002a) (ReplayFast.packedGroup 6 0x65c0cc811903c6044445e86bd08da152c470853d0a7e34f235ec41f083a12b41c684d6850f11d420f841d006a0e647378286814b1e64147863b0d7a029407280e10a962384326885a814b24142e687b5084a18ec03c807d210a0294051804d0fb21aec375873f0e2a209c3dd88d50a0e2fe425184d711791eee0be850e8d7b1e6414789050f6a109403c807b0f7a02ec20f841d0046173435e87bb014d1ef63da842500f201ec38d80a501460084011842105061eee3dc87d9104e1aec16486eb06991ee631e863b0f3705f4286861306bd1c6e48285cd8b9a1ed238ac07900f6362235ec0bb050600d420e46bb80ee01ec35f82908b9b01f403b85e311e235843b684338e3210cc1d38888851f1e6435d85cd051e01e403d864b10ae20842ef82c90d7a37141a646bb8f6a01f403b86bb08621204325882e8d771aec2ef871b0d86192c35ec07700f60a443e446bb851e1ed43dd88570d7a1aec69c8bf71a511af614787b50d7a1c5445c45cd851e1ed421286490d761734147864b10ad173631d807900fa01dc03d879b08f2152c2e585cd1a46067c70f479b8bbe01d403c807d00ee01ec2e585cd0bd63ac46918e1f1d8e03940ba801b018d1c56442807d00ee12041d284310e2a1cac89f46bd851e1ed403e807709ea1af42ed879b0f721ef424083a708621c543a885728f7b190c44747b98b5e16b4447479b8c8623d235ec643120d1aee3da863b00fa01dc03d88dd0bbe176c3e988db05221af435d86c10d9e3ddc38c8433073e0e9c1d588b50f36135c3dc811111ce0ccc177479b80f201f425184ad0a0e233a2e2c17d090d0a3e03e807b0b8a1ed403e80770eda1c6421884810c860a3c3cd888f00fa01dc3b68719086212042198d390f7321e427a887d075621b23cdc5e30f950a3e03e807700f617143b7876d0d861c643cd828e8f6b1ed42f088a50c9620d23dac7b500ee01ec44e85e50bba1f5447888ef0f720a3c15c884c8f7301f403d86bb0ebe17123dac07700f61ed43dc88a50bba24143ec8d6111f61dba3dcc5e511491ed63da87bd0f72179443347bd8f6a01dc03d82910d761d7c6b088670bba22123dcc7cb0f6b1ed43dc85df0bba1f323dcc7b50b5e190c32487b90bca228444c88ab1ac21da43a890e309ea224a3dcc7d70fb61f4c6b087690ea2438c27a87ce8f6b16bc03b807b05221af435d87510ebe15cc6b083a90c8619243da85dd120e22e427a88dc8f6b224c44c84f511551e762dc86328f3717dc21847999002192c3f147958c2216723b5c613063d1d3e23a85d50bdd19463b586508e23014c098468f87562192343c5af0b5216cc5dd466187e23022329c35f052a3d822a0c33506662732299c5a10b5e16b45a144dd967e21ec59c44db808e3cea24cc515090f12b4286444f8c2a409c21fc561006d10f61c58f24859f0e14213840685571644825429f820a3f12104c20b049905b6028809e81ef012c79f405980460f7a00ac06500c603dc1558209002a016488f8c4a80b3030c05b849f07e2019488f8dd0802b00540ae81e300b2082407b82ab002a044406180b700ca018c014801b02da30640c9829f093210f462d83bd0f3613440e3429f802a03dc032806302da30640c981e300b2082408881cb0f36443c62d41cb8a4e071a0b6c06301ee01945e4805904120aac887843d18b6113c3cc8feb112d016610480f70556030c05b8059073e0fb424f907080b31ed4104911f00ca018c07b82ab002a030c05b806700b2009c1678c4d18960a7c62a843f18b612642998425086a306462c80410326119c1c386590cde1a3c37a8407081214042df9193189203e40e5879502da0ad41a18289189d10fe07b8540859f01941f883f3221e098c703420981ee1ed41558015087e08241f9854900ca05741318dd4841310fc2a4806500c603dc3da82ab002a2f246258c5d1882194c45182cf0f7a082460c42cf88d6019403180b7003614cc83f848718aa109421d8c490706316407c818d0a06101c388816e8413019403180f7087e1ed42a48c5d1882312c066826318be018c07b806500ce3134155858908d61ed412d8c5104760acc88584dd09b61e5c16782090c0e1984185465399a61f4221fc0f7087e01940318c5b0a831ed41319160853f0194031802700f601dc03c8c4f1832312414f8355050110fe07b806505560fc41f98c1b1c0d10f6032907107da0fc46f842fb8c36185c27f41378a46135a07bc01502a603dc00a87b50556018c0a8813705f611e42a48c7d07d6098c32943a187d2335a17dc7b501ee098c17d42a7833e028209bc137054e13f209bc0630c6204dc23c879d0ca60fac63e42a78222030c06080b7054e13fc25584d70a4a148c0fd849918510a9e0318631221e04da07bc7b504c603da0d0c4a7098103de07b82ab002a044406180b700ce018c21e81530ca6150421f81a1054e31d4641858911fe23ac1d9849909de232426f8e74854f019c031879d1922162447f85b311f106860a98541087e194c03181a119a6320c88f84ef1bf6335a0d0c0290036068488b83be8343054c2a08587018602dc034806700c616742ae81a109de447c3a741a197ae054c2a084d10c8210fc265811100ce018c02c84fd034231d46418533086a30746408e75054e119c3c081d518f21c0c1d041a18186030405b80290f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x21128b3c04d025d2d865b0864b15854596574864b17414586112817d0a363c0427b515f9566192c59b515d822e215a84fca3713aa427c163811718d9456e4e690f9139d45561128bbd22aa19343248b0d158e2bc456b90f9157545561b28bbd0c32146c320851b02fa0a1c2875153802a221a89ac4b50c2944c6201839f08a54496879912380a2071288fc28d0b85327e08b8c9ea22f0e947b2511189663de2887c5ab1611442608b8f80a1f71e1c31750f9894e0e9423f8405098210bc38b872c8a0b129c28250f38382071407080a2a1e3008401a83bca1cb42242f7509f95620e9456050898c32155430a45418a82279c1978abca09b01fc04280b5017e42227d3c0150fcd3c8e040802d1d5d1086199832f209908d60bc8f60844b0d94292823507660ec41dc842105a6049483882251ec2427c85781751f4d08d62928365177a08d4210c4211111156e2a985c2846b049426b9071095e12c411a8f23016e447c2ad50d786ca40ac0ed81c0a17f16cc4f1455b8146071a210c42107720ec41b285250c3219042bf85790996185426a855b05c241c47a790af222e17ba85bc0b5017a080483450af86ca41fc01b81791d5d427e1b29071038e07048428179016e00da83fc2df05c200da838c08100fe0712210c5c5084141ae3118621146940b610081c29c0b13c4322442186de1084292902d09ae04745de864509e23812826c325148540b61b78421096212ac5de8e058296125c326864915e2290455d8ae5158e04fc295847f1c0940ae0e081c501c208025dacbb508b540a622d80e5093d10862e28420a0470c9481044218a4a108426b836f022204745de9021064a21f4322902109e20b1c0a5849705d21b2c36b90231b7640a2811cf7f1725108625784b109560dbc43e8bbd0842052c24b9021205208c481150298c962ba45618ab315ba1014240813f1bfd408e46f88e304423c4a810ca630c9628e27f5c62b0c893f6e1ce80369f830ecc7dbc38d0839156e30c82df0ab618527c7c5b50c653de62ce8f7188ee0f7a5dec6190bc243f239ec5bb0c651cde39e873709c52cee5de85ad0b662cea5decbbd0b622d127b4c14709d93c0e77c8f0307da335a79ec1eb03293cee1e683a7027e37b278fcaf3192a2972758c5610c29026e291809b076a1172757c28306bd3aa6163832505cd39d61638113064a3dc40cc4e6f8c9a262272eccaf10c9392e28b84ad1c87015c720c05309ad38e632389fe9c0737cc8704dfb8752438c6f9d0b70eb5371625384a5171d36ee23a841e9b630c846b0c59f0c65352e2938f8e9a93015c1e046018756180269ec4a70cbf197c3ad4d3981c2027a3dcc4df19e50a1e31d82870f71344e1388d129a5315ac622cc450eb5347e1a98f0099a70b1c806887a90d700544354cb1858e0b9a657d0ad05dd328e284861498b30d940be8c5898bb025462e4ca191ae15b264fd09f2219326e2d890e2992b0b1c19182e698eb013c053479b8a360d943cd4c71873243ca636c2e9188a1b4a62ec12f03893166286860b0c81314e36a82ec98931d6c3ae86d50e5e31241764c4f84921672624c6050989311639784c698830e6c2b34c2d897605fc2864c2988da107260dc3ab1ec9306616c86b297ef0e4c239841c97af046472a4bbb890a395a5dac42308da11725c3c1eb12952ce62d685af168d288e29183b51c05285607f8128903b223440e832300290d363a0834c8c8b191432586470c9a2eda322ca150c8a190c57d4a159622192457e49078aa62252482c9050c8a191c4eb4905942a19344f048ff9446191c4ee48f98066008c09748f5a13a1302478c647161923be25a803691d70e6c21148e781de070a46ec21720b5236e26288d78e5e1d6a46ac475051200d421148cd8f0e2326366872905d2181426148c7896e03f427648bd8b6a352a45cce430ed122de3188c7a90db189c43648b58ed21b3c17748ab9e8a1852454c03705c2229625b8614878b15441e290e29143129c5fc8f790981227e25b814309d9171e6c482171f910f161e285c6913b2e1c3258ad49133274432589fc912f0f342c548958eae1da42e3489387523d92444c889111f192c3268a129113275c442c64913bd21f643e864d0c962ed243ecaf90c922c3243dc323215121e64cb8119171521b63ab876890cf27743258a2090af462c263421384260a22426c64d13bd20d605c828900620602417c5a11d79209e06b904c9003148487847db80ae401233ec22d0cf91f5e0678e388fab03f481647d1819e3cf2356c05f0d591f3e1d390d68cb7035c32d466188f219823e6c0ed01551f2e1f98e5c8f7f147c81547bd83a643ea3ddc61b21c91ed62d188a88f070344810478181e2235a3bec0db0f051dd603087808e7f146c3dd45c58a2e1712167c461059d196602086588e37149c8af46eb8a3e42ba360c1d902911af608291088d7716847cf469d81ca41fa2e6c51b0ef90c4e08283128a7f032c3ba44338ba63da2147ceaf1d520fb464f40a5814a0a3c2ed88f10f6a01dc03e807b0bbe1f6414884330d810296147879900f201f403b807b120a029429f8d231a0e17343ec86bb0dd61c541ad88268a7f02943cc828f0f6a109431d807700f61c6c3ec86bb0d3a1bac38a88270a7e1efc14387b91eb2107c2108d2108da0e346928d1f07d2222229fc07900ee) (ReplayFast.packedGroup 6 0x45e47d78615107e22ec01389dd1076192c46589030e6e206a41dc855100e1cdc41d49dd82ea185c14383651e4606a48af91870ace00841e0909e804f129c30b861513ba192c013902117562882013c0270052159c3ce832122a52eae1b28f232042461c50e89e50752169470149dd8c2e18548da902113be2eac4ee51b5804e00a42b3879d234720b419080149757129c30b86150a9a0d940d4817502d23c8c81091872346276a45dc83f06ca0a1c30b917906de22ec0d483651e4608d414391791f5e18542a68bab2367192c527900d16e12eae0d483651e4608d414391791f5e18542a68ad7106e28cc5658629058e12a48c386f715a61d6435d48bb9756192c4fe88bb20412eae41b902113a120fe1b282870c2e45e41b791a5107e234c577caef0c962eaa469c8d30c962e3439b8a5a91a728dc39b8ada907f0a1c41f864b11a64084505483f850e20fc81089d4a34b2b343258b76962b0ea458a481d903a217a8d1c5a11c06465c1cf84031e2d461e0d4817518b245c686f85ed1bb1459625384a916e5457e813839b1e2d456e00a882ca04305d41b28f23035240848c3509f9e2e11d4211502198b2067486f4faf82ea12f4014902707323c5e2908c5908aa067c86f4c59892a124c063428783520d94791852102fa3abc1b8873f18b2009c1438f6b233a031a2ffc5ff1e2d37ee8d184d694c329841734db18c2a10fe2af843e98bb3c4c5bdc3ad09ad2d7e579832314b92c8610f822d006d1ace25a86b295f335fc2764a239f9a1222508ca25192a29b245cc6f50cdd21963c38755214d06a60d486449093427426244e387560ea458d4225858e0c9464f41a98352138c1128af50c962ec2347cfaf05d1138e11281a90c92193458141a994461734271884903520dbc278868f15f228445bd468f89e2219462e88b90d1e1d7436a8b9123651a3e3478b2091732d7c52c4865a3922d2c36888b90eb2219262ecac3159e2ba45c8c3ab0d1e2936526875a9447212430b822506ca288c29291d096bf28248e08c9514c342b44324a2389c621240d4836f14462be45bd8b9114232d7c5088a61173e0eac58bcc950da6293639781a09447293427181a906de1544511864b237d293630b884923a522e61d588b89447275c56e8acf0e6e28e245cc3a9162d21260d4887d06de408427188891092192c64a86d10eb2219445c84f116fa0ea48af48b989c622240d488490c96238c30b836f204221f42a8884522e246fc39b88b916f921260d4836f09c621f457d88490b9a13c45269165094e288a424c4e3111206a4424861706de4084422887d15ba1cdc56788b92379288e8e38ab28e6f0b1c2a884a50c52181c37b86d50eb20b9c6d890a689c70d941698a2303521cdc27191650c9621f45be84a71bf6457a518c8d710c91cde169836503521cdc5678a23824a461a39bc1a906ca138c8b28afb05a621f425391c489c70d940be91cc8353185c11283650352149432085e703521934324861710b221f442e836f0aa2290439b84f111122b94163862911722bc429584a90eee1ce427148b98a4a05f42568c5d0a22288c8d24737a36a13c40b4817d15ca1cdc57841a9835247548e7864d06de22e451f89dd23062bba45cc36f035247548e788b90c9a427c8ad8a3121f2460c517509f946e2754192909e835322e40d451d59172185c8e9c22506ca146c8e8c5e70c81473e326864915ad06a611281a8917319343248ad706de290445c8af1239e460c44451cf8c92193456b88b915e2129c43e8abb1bf737ec6b0c33f1ac122e632485270c9a185c1b78a4110fa15440be85cd15ca435c31484a502223d2c3938655058a22e28e6c2d31ec1472e1cf854d0ae12e4657c8a1106de298464a86d30e5e2d7c2e68b9118362dea590c865074e2c828e4c9eb1586325452351b3a36627d28d0c6810e9214ba175c11705d5293656789f5149a46842d78b20a38f16bc6fd51c5867e2acc18085af075204448c2423586ca08d28e1c32f13e947065ac83a7165946fe5318ba114262e4c806c2c7095218a48068c94a37b154451c8ae915ba2bec4eb8ab3095218a416385af237719543a990a6a37318a48dbc2c7201946d6292812521ad46ce5678c9514993f8e0428fe2a3630ea485c51af858e0c9446f51ad858e18a43ab51ab82d207027d5c0531f5522e61b290d706be42040888271094622e48d4c5510b854056148901505dd42068408eaea34f1b0c3ae51a5882641fa8d1ca23075a41fa8d0cc95215a429a8cfc6cd0d153176293919d06ca3c8c757835f0042009c018908306e2031c2568c5ca33b103c287519b804200c4097519988ea31c4211519797f217fc2e0519580d240ea8c9c0350979461e19f8300a30b131446b90e0a3070b1c19290a2a2ff16947cf4d13880a10ba518caab14620ea408b832510ad10063ad87090801228620283ab0342228439681690eca344c1af41a985a6185c1b2833f0602179c7b081a90c811cde2548736a2f33abc1af803122f11cde29587371fa145f66bf83e6a2f300d425e9082a2eb0eac8b9c1a122ab235c2b94b618756380a112c22522aa2d848b5cacf0c962df28b0c2c71eeb129c7ba4b61a2aa0dbc117916122ca2ef45b0916b22bd45c656e916d8c962e4a8b5d02111120b1c1d2902303421cc436a88df822e0ba2422c8df0c96)) (q (ReplayFast.packedGroup 6 0x2e22849c0cb212531460ae815118a1472602086aca38b129c26251c183ae1b6a8dfc1c7038603fc7ad51bd80aa04ba8ddc1db037946e604086db018200da89cc68918f644e461d51b786ca28823c6c6d50f1a18ba8dac3b308b946ce1d884af09ad46c6040808306bd40b605a80bd205945c60429170a35339648d24b5f82f62d7a8d2c4b30c29465e1398346a30f07740a4478380861e0a8bcc2d3060145ce0ef86daa2e30e3401b50a38592428a77fc4691dfd0e661cc841aa2cb135c277861309623c4c8afc20b228f0c7c857c1e102913a7674e8c9707da3a7a5b5c6130c222daa850c173038207640874ec984e60a42656ccad1d8a0fb47644fdf9fbe31ea84fc4b7021d41ce0bb850ca0cf2ba40d08acea0cb396430a503b863e408608486149e0f3c1c8a38f0c9fc70fbc1fd8cb49f5f046c01b4f6b85aa0b5c01b4e5985b63962746c0511d193b2e2748614975712cc5d54e5985ba00da6efcddf09be3b2a6f4ccbb1cb237a2791c4b705ba185278fc09d21653c5e2408f0e9c0701541de812f05a2409a6fdc52120a537c608081030c2937862ef864098bb3d6c0e24bab8a36142a514c2c9058e28a25c7c201037920066ec80c7012620025afc4bb0a1929762ef836b1443148432048f589721072450c02b1039200e21c86408fbf37c462a83f11bd916b6557813f145d08d609f8de4804f009c0d488f5058a200c11a861b0a420d9432085e70fbe0ccc52e8b5f11421e1c32385fb0b5a18ba450c11122791f7e0d482d90fbe228247ac36f11e916b62d885ad157523d640188f1100606a401384ef0b8a28845c786430c8e17ec5728af1148212a447a4b8f8aa216c42d68b2b16662aec8068a4494430dbc51048f18c8623c25c4c335065a26f2510c027046a200c3ef862b068228823efc7df1f4e0cac3f04b73865e2c425b5c39d20fd2c5e213882694d70e2c1f14803846a009c0d484f50a420dbc40183650c3619042f388a114d5270e21089c2962b15442e048a18a422d7c3098e710c360d941b883591ed62c5445081c2962b14847d48b15162d2d7e309836520e237ea58bc4d5035e115258ac4751fc529ae0d4802709ea08d41b78341100628861b883651e4606a4290861b0c82179c1b784f518b228840fb82c314d62bbc8b8820895df3e841374a6ba2e216f24e1c9e10652270a510c37118b2437a4d8c5a5178508d60138a2105a60d940928301064208d479181a90c36148432085e7045a26c452ec0150c8e20b2510c02706ca06a430d85210c82179c1b282d3024a0c0419082351e4606a429084f5045a26c4508c015111926c610f8c5d1641240e09f83cd09c921961d48aba804f009c323886520e523ee32386431355219632186470bf60dbc52088fb065a219431748fb8b622aea469c4a7094a2b6a44ec6431037191c56b473787562882013c0270e6e18340d4852106ca47440d4889d103522862908641089a437a44ec2d905a60b84309836506e20d647b58521103a051c27688032075206e16c82d3058a184c73888fb0dee22742a8881b22ca108417384210d96195408b85fc90372e3c252881a913b2dcc5c48a5115b22de42548a10903b007409790708e6f06a4279873705b20b4c3098e71113a219c577881d168a29a458683a9162d20763258ab9075216bc8b94737903a0b6416982c50c2639c445088d314620ea439b864b16560cbc64f4737955e1cdc51748d3894e15444698a0513ca270431491b091a7192c8e389cc9143234c44cc9d50c96282a40ec2d905a620748d28551113246cc5658aad15ae28cc25485af120520763098e70804f009c4d888fb14d6207401389b1035217341b2836f14ba129c4508b1d238e2db252ec521162a2972535c027136222ea40ec81d004d26c627981a8903b06a4279881d11f7419c587481d83520dbc27988bb0b9a29ac52e84a711f626ec8e389b09007207440148fb8aa20dc41b28f23035223ec0b4919708062d7c518ca3103412d7e1cf83a9111a3c5a47dc235035214841b28eaf06be0084138812f235207143b7808711f529765068a5d166a2d7c16383a914c129ae0d4836f09e60dc41b28f23239a29ac86f8c591217217c325890a94d707dc0ce830f0601277616390a0920718a447a48ff827e0ca419f8de091eb154416391ba907f3e5435d402786ca009c4ee883f22ca23fc5d5836f12062c3c5b58a6b075623d464a49038aa222845648b57120629225d5cb7317122b642a8890306de294247fc02713ba20fc0d483650a4222ec47f8b158c3a4742510c3a9163923fe4f888a111fd27760d483650a42179c82948cb87562c52143cde10c6237d2013c027107e4594143861d0dee232c325836f13b928462a8890293bb2f145cc8a1114da15448dc49038c5246dc64a48cb907e4594143861d0dee2b645878ae70aa20dbc5218629058e42e41d48abc8def27843258a24850f20fc8b28287035208d41b28f2322f23ebc30a836f0a9a232c17286f70c9629b45cc91b914211bde2a683651e462c44521885f15ce18a416386f7230e1d6435d8b0a91970d940d48f23046a0a1c8bc8faf0c2a05d4481864b1216232c51249038c2a0d940d481751e46217c4f088cba2be08b410890ae91772b643258b8a907f0a1c41dd06515e5206e52e91b91e3d009e14381a9046a0d94791861706de) (q (ReplayFast.packedGroup 6 0x23cc183c30712021e8c3d0830906ca41a23d0c0bd0056051c05a801d010204a40fc806b0f42054c0ae8dc08f4702f448083748f4335046ab43078b3e02f4183830920d20d943b8d16306e90c262cf9163017a02d418482008d8f167c1f98c088613148405e802b06ea0d9427a881c860f02f405a81f9017e02f405a83070f5e0c2427890e886131fbc042815302ba374c6e78dcd0a0621d2183c01d005604a4042807f01020c1c62686c707e61fa41f9883100fe00b419781e919c235ac065803b067a1dc42c38589049a3592183c01d005604a42cf87a10f52458c19780bd0056051c3d18d45058e0ba436586d700d602142cf83091d36034c0ab83071a9e353461782b508ce194274dc08500fe35bc67090931ae10c263138309061616248c8487587e621d26a2c0831ace055c6a24d5f83d2044c6b44d0586d641a2649c08301020b647ab4c4d9a0a357a43fc87f189a323e9408c63817e17ba626c87f0b3e318c88a8c4d10c5318e43f859f0aaa16744798c4d84a218ca43fc88310fd224605e8374910702d474d487f90fe2244441928f1203167c8b148838b3e458c480487f912221fc626858911053136016824d017a00ac63181471899318e016824d1926020463181d1010a323c1c38467005e007426f85030a6a1d1c3a28fb10e1a0f3c20383eb084a0efc6454d3589aa0f0247ec227058609ba47bc86311e7192c48748ed8dca1b12460c08301020d8475a48918b3e23043198890918323cc44847758eea3fdc3de489191ee243c2d7889090ff02140408cc918d621fc94888f711da18ec69a8909248a23643f7851911fa2302476c08118d6021447648fd915a4a3447e52918b3e18cc479c59f067e0cf41288081010602f400e802d0b3a184411b8f5706e921fe44188f310fe168444548f38b4a16a4479528f91ee1684487528d805e007445683c3080a1fbc46c48fd875632fa476c50f248a2362441c8ed110616bc47e528b806a00cc17152058bc216128d6c4a9080a46b43b485c09b9348146e452898972142a940c083010a02a28d3cbd925023052149c293234e15c293fc3f107ee49fa943c64313bd4a1619a89d8a507185c30d84faa4ff49fc608528187e2304291bc43b01ca48da7cacf950ad549fe606927d80ae49ba93dcad924f3190c56b5277964a190c59346fb81a240fc21486faa4eb083490352738852209a8d8c60d0c7246c41ba527180962c4a937c6190c362c4a936c96f022e24aa935c61b06d63a42934c61b063e078481d87bb0291417e010905ea3af475c01b526787fa1c140d048978b52225a932c6191fd211442f19084a4c7016c02e806118ad07ce29d81f2a4c3016c06a82b10d01497e31d863d0385496630d85170c81382e0278ec69947328c1af4d01a4b234040c88e0aa4bb03fc081850ca4b7149426b52598326340292bc61d0c2949562c483d0a4a7032c038525188de0f92706c3a70ad5343e30284e49a07340c0c8818d1a1d340e68181931c19357e6af8ceca49f35740c78d6c9abf35bc0c78d5e9a0334340c68d00a49b35dc67a818f1ac5384e0c981911c25492e01783be811700ec04552499be204a207dc0fb02dd491e0ef835b0089491666685031991490e91a8148a4831404298523f9b7a0fc46d94c2f985e0fcc6aa523d9b7e137c6d9523b8a02060a15dc28d05620aea91cd083050148de236849aa46b02e4062849a9f6f11b47db5233830248b600f922ca46300cc00f85dd0bb60efa8a0c2cd069131460af91408fff1ffc6288c389a8335040ab8c30a283078c3449141227148be02b80370762485267fc07b00f233fa916c033077d48ae01a803305c6409a914c9330c8624d2913c15102b233a2912c5e30b09488e1b585df1bf526164c281f11299255e4ab85af132102ae07380aaa30f04148c35221808e04ba358c0e7040111ce0a6814b01721ac21f3c47307260f9a1e8cbf107a21e4e00980170f2525160f881eb12892f8e20b8be2a43f1454286521d81fa052a90dc1e1029944f608b913ca433046485452178a2e3c02245c4610915485602b8236a427045426352118abe0f6c2ce520f824a3fe2906c4190a15482e31f854aa40f015c8b8449d8876127288cc1d7030106960d281829fc3016c7f0503f88ce0e1c1e74d4783aa40fa3ffc15d02ae351a243c517090d1c1639487048fcf211406180c1016e481c90582010ffe127c88c87e6900f0c941978806a417030405b8201108a030c05b832f10b2127c88c882ca41303540385207a2b6193442252058c623752901c3a91b4d374e0a9815d1ba544662429118a4033dbc0ca51ff8baa10727e8c16b1fa1138625284e0a3fb0fb477d51fb896613b28fcc15302a2321a8fbc611063d1a3e163868f061947d619f8632a33b14648ce48d58baa23528f9c5151e012d7e28d8b5ea2f30d848bc4fb581fa1b0222bc1e11f69115622b863b08a947c60248f84a3df14542a551ed80aa3d8c09551eb83d23df28f4c3670c810ef602a83bca3cf0b5c18051e581de3f1a8f1cf8d1ede3f2a8f0c40f0a153df6253811509863df47c651df80a201540de502d810201fc81651dd80fe021422d51db8102021428851d982860c7a8ebce59114947560408b8f80fe02d405e8b8ea3a715548e651d190c60cbc40251cd84923de24e1c55907621612210c9c30842) (ReplayFast.packedGroup 6 0x16fc35b47b9801e33b414a8cdd19ce33cc26f80d903a202c403c805d06a21a143a680330a6a14042818cef0baa108a329c00f19da3ad467380d90f710c16012802b252630dc03c829519ba0744058805d0ca60d443408f53001e33b407a8031049a0c0c18246539a8e33c414a8cdd004a00ac94984710ca5351e7908587052a33740e88079001e33b402e80b108c61a14381859319ea0fbc94c8cf28f73003c676829519ba01e40e880f501621ee47d146538eea031a182cd4719e5003e182859508ee003c1818033003e0094015803125262f6c1ba88a907bd0d461a88c1708be00940159293018e03ac858435188be0a5466e802500564a4c0ab8ce11fee031a182c03307c2003c181829519ba00cc00f803101760934671830519d20f8c79f830f0ca5003e23b801f001e33c41a88f29182d0d460078cf1052a33740ab8ce120b23f72007ccf301ae00cc1f0858707be12dc26c829519ba02c407a8bdb03aa11947d18079001e337c671810b06a1373e6e78070a02748246e7c00704791ef6063901301da194a29cc20119c110366e78cf0852b00ac01292930a72031c064829519c6017c0828cdf00f2042408380b101ea00cc0188bdb0c2a33cc0e98ff119de11a428186810d0a3e743a487130f7a14d41a184d9081a0a246728d530b0e17ba206c5bf0aba10341f1838719d93fc62e88f549d9f11dc67645399d9e33c414a8ce31e42117c02f810519be01e4058847519e633bc0e985030d021d2429c4ecf81763b3a7aac423083a14642864f21804a00ac9498c378192035c063847119e10a5618e82948b33058c60b43518b32185214acbdb0212041c01882b5049902c614a803101620d442f4824c8eeb33c482c80eb0ca733840ab8c1686a302c418e831519ba33a40ad8c172016489c67041418eea050214ac0b101ea00c414a847108ee11d46788ced19e633bc1a8824d0606102c3298cdd09be351c3bacf55207d194e01880b106a2165e18e824c88170fc47908c1686a317b414ac0b100620a541448ce505624a3214ac02b004a02c4019801f17b641fc14a85ef056b165c30a429580660d0c05880f50062042425d810d19ba108c66f8cef052a161c2cd8ced0eea33ca14ac36f049902c6019801f004a00ac67182b3056a339c672929120fe0d6c1a8865319e6338c15a8ce50baa33bc2df929106b6337c1a182b319ce00ac14a802520ee33847f88cf1016202b407a853b0a061ef434b87130e9a1034205852f070e30dc26c8bd319d94a4667182b319ce4a4c01582952026305c012907719c20ad4672803117b60a241ba82dd255e0424948429599c60ad467282b319ce00c42f5829505053fc694984711fe14abe2e986148dff11949498bdb053e0c5c7e28cdf029a041c25b84d909d633b430a83f1255e33bc281903f0dfe1d2429a52af9f8a00cc9498317029a0a7c23a85d120f93cd60e78f34a53b0754679502185ba408206bc0d701b64a72956c3e91a4d4aae0ab92aa84db33d41369226a557097460b52a980463cfa949c0b925263e8460b52a788d633b42348cef07260aaa952c1571fba3382841d08305114a8e21a849aa543055c6705031a062337294fc0c50172127a06cc0d901aa4a76670900b182d4a6e28e84d6a533137c1e95297982e40c60ad9030a52b095467a529383b60784670929182ae3372947c0d71fc14a361278ce6a48b03b472651f588c20e14204519184c233a2121c25d19cd003e00780110485442e03d8207221545be18e8cdca273041c81050b19f6e33c284dc14719b9053e26c84df029d424e825889ea0e7056c6744f3588ca3cd2818c25119d1404e03180e9018d3fc615982b519ce3fc46724ff7a0b23ede2328cf29eaf409c8094f2187de099467a414f829e337275ac46b19e5123e06b807081bb03742fa848e9d370fc41f48c17204a33aa6e9c0bb052a0b0a6a9c07b1aa5373e0248f289b83099460b4db5886a3eda6b2ccdf03a633ca6afce950d892d6e1b58093038d2d367c38a8d80a604aa4f8c95f16b62d3456291eb1519273e4e78333065e2b224e7c9cf066a27c2680cd012161353e273861493332b644a9811913c1244e1b686409223266448981171221266608981151331353628d90729a8b149c2294d41a2de058c0ad8dca98a330dc6d34c39987236d42158cf0987310b42138cee986301340984c2f80aa04c2245c427091525a60ef8f568a8f151c7d2492592d2045c4924c098c2a0d5c2ec48fd82160602479c0eb0f1d1a26344913918a230cc0aa8c4a91d30fc41f48cc691c73b0c1dd48c3804200d41e0488b8aa6426a3f4c1250fd121fe05a88fc8fd30da429290708fcb01fc04090308f5717843d547c1894e045426147ab8a460ecc8ee47a186660cd43f241ff83fe0c1e323864310b907fe0ff87a111d107fe2cf86330f420c1c05a81ff003a02f405f802f07be080403f8081037a00ac27888c283ff02fc017830707be13c42cf91630f4221fc05e802b028e02d40ff80bf0b3e127c8fa801d005604ac05a8f3f0f5e1f043d591371ae51eae1fd88310fd2222c3d585f51abd1f0603f8081186230cc60b8c391886063c2fa87c090ff167c12d863290eb0fec1fc8da6903b192c3d1c64d11c51e8618380bf005e23dc27983de861317947904307860e167c8fa88f6860f21fc183886310fe)))) (q (q (ReplayFast.packedGroup 6 0x17c60b92a1000a017c60b80ed19ce000c1598ce3002e40c2001c0031f6e02ba001c00301ae338a001c01719ba001405b805f182e003c0ab8ce120b20044331826d19d6000c7c9800700f601f4672927519dd001e002801719ba032487b8cf28007001400b8cdd00be305c0ab8ce120b20044331826d19d6015c003871d01da339c0ad8ce9019208fc11e8587027604fc131800319ea33b42fa82432095001e02f8c1704da33ac00280b7016a003c1028007006e0afc1c58cec8023017c60b801719ba055c67080050192016c0078bdb1f360044385813b03a208f47f98cdf040a339483c8fc30f86068c14e8640802301ec03c801119ca337c3d8823c81af005c66e805f252d02be00b8cdd0eea001200bc005002e03b467080f119e2017c60b8cf3039e058c37f8ce8802f0f4405780d701b2198c7cd86f919ce053c67182b307a21364007929319e611ac1e780170a6a08f206bc0d90cc6339c0a78ce305660f4426c805f182e0fc4678824d01ae33ca06cc00f2526051c673814f19c60f4426c830319e60acc02f8c17000a11ac00181cf19c2416474d82bf2026002483a86ae80070014064805f182e016c1a8824d19e20fc433f8003057d035e23586f9000a032402f8c1700b60f4c1ea83f1002641643c9870a800b001406b8304815f13ac6764005800a33940578ced00d24a4c7f680af1d9d00161098cf1039a02bc676824f000a338c159805f182e036402d807b1aa63ecc2c3866704da40e4675426d807e0fdc2474213815e33b4034929308de09b40ff80c6839b035c66e845f00be305c6798465254a33c206bc213015f035c05781cc82770c0c00792930276426a06bc0d719e2017c60b824f01b2001467182b3049a102c136440d88da4a8a182d29d19b909362c4826c839b035c678824f000a338c159805f182e03640e6858704da3ad420541cd81ae33c4127800519c6017c60b826d0b12214c32b8cf281af0f1c127800519c60acc02f8c1701b24a4c06b83f108c619442c381cd19ca020c063806519ba4a74182805b1f663f8433f86a9000e04fc11e41cd800a093c1e380d7039a4a7466e8fbd010235920e6c00519c6081c03d846300be305c1f8824f0566036402d800f25263ecc33f86a909b208f409f81cc8283015c1df4005800a33c40339295252607fc7e3400580ce017c60b929304aa33d40ff83fb018e103423b8ced041611d41268cf319de0c0c329916f09be050481f80050e0619b415f440d99ea10342cd8cec881b161c22f805f182e0fec12785f5252611d46798cef1fce3ec439080dd0efa14dc29c424f849e339a15fc3f1091d093e127825f19e9093e12782bf03fe4a4c2c4919519d90afe15f805f182e019466e825b20e5093e1278ce288170fcc32842bf83fe017c60b9293016233c4063847708ea33b46778fe70e023e4c1278ce31a22374c672424387160e4c6758cef07ea122a02fc05f048507360a48cdc80bf10348058ce100be338c12b81cd244e33720e6c05f19c6053e0079293063a051a02fc26519ea003c949805f19ba053c0e686fd19d90736159846307de162406e87211f621aa4296405f856603641328cf5201633840e6805f19da118c1f7925480bf402c67081cd0566017c1328cf50bea03642058fb70d061b2415f83772321102e03e8cef0726099467a81ff00c6003c5ed8f4d09ce47c21e8c00f25260522109cced001e4a4c37e414fa016338429d8cf281af33b467182b300c2035c22f800f252611d46778cf300fa0e1c205821307a21a0c3858fb30b123e4c3318fb119ea0f3c0a783031b9e3702109c00f2526073c0ea8ce119ba402c1098c17207e1c043818f930cda14d46e74793839e3382329c1d522dd166606480708a6b0c0c0a343058e9e01f4677426d99ea098c136429581de403a136cce9052a33d423c826d20b203ac2cc8ce084db09b467442b587160aaa136c471093e126c67392930a9233cc67092a7039e095467182b50b0e0c142f7826d018d0c160318065182e056c66e42b581b24a4c885816319ca305c0418063018d0a5667a847101e209ac60b849f04d233a42a4816319c109b694086eb047713d42de4213801e4a4c65540b181e23f1a007c00f19da3ad4679830519be02c418180310476338c1268bdb021a042c15a40b18476338c14a8cdd03aa003c67684df060a337c086810b016203d45ed8f211f4601ec03e8ce519de0d6c10985d70c2908ee11d8ce7052a33740ea800f19da137c1828cdf016203d49498f210a6a3e8c136830319c203b41ba817903f114d61828cdf006600c403d807d19ca194c677426d8476339c14a92ab19b908ee14a8cdd03aa003c67684df0a6a305c8058ce1047609b235bc5d5051114d606c829519ba07540078ced09be02c41a885890a6a33d2329c4750baa0a240bf84228a6b0a5466e815b04c633a21a8cbf10f260f52182c305052a3374012802b25263c843de829519ba074403c800f19da0174058845f08ea11c43428cef19e633c43818534860b0a5466e81d100f2003c676805d0162339c06c83510d0a1c0c182847508e233bc6798cf10a6b0e1c26f840b079d0c1667380d9052a33740e880b100f201741a886850e9a3f547dc8653060633cc3dc8ce5060a338c103800f19da0a5466e84df03a202c401992930a6a14042818cef0846) (ReplayFast.packedGroup 6 0x7ac7be4905834a0dac1b389051256275c0f48920925707ac0f8891a920b24140d28f9d06ce0dac1b184f1125619344e4892113ea2822495c91b125627124facf7d13e9093631f863d049924b649681a50c89085e43d8217228124b67db8e39125a29cc0d28fc302263ce42dc84f10c6623b45674f399e723f767e586d30d3e07ac7c64fc394e624b47db8e391f8616e431983211fb73f2c369869f03d23e327e3c64b14c53f0e49681131c713ede0d283631f6e193454f4fb794ea192453d4a9f8c962a7a71cc1a506ce0d8c71c89c90c9a271279cc3210f3938e649681a51f3a0d9c71c89d709e207ac4954e3986ce06944968a7309e219348f589f494e724b40d28f9d06ce0d8c2dc822b09e218cc1908a731e7238e43268a9a9c7338e47db8f530c9a2cb27dbc64d173538e63268b7494e70d9c1b18a7313aa2ac471c8f5315993e8e3248af09e731934504492d9f3a0dac4968947034a19344bc492d9c2606941b5892d1e721a1c4c4492d86c60d9c1b581a51c2624b432689391242262481184f12146259279cc36706d6384c326892d92a61a1c496891b230613c44a14e3984562baa3c6c78d1f95384e0d28fea920b06941b389049a37077c0c24d179c26345c0c68d0896f300749254a9d92a2044c4ef4a97805604a24c0c6110c1e050c087496f865e25ba49ec0571a35087610e8229006d24ae4ea8f7d13a123b61908936834b23b427784f31f3a0d9c1b1892b127a26043238f9d06c60cbc54b8b35153a06941d4822b174d2a5e19781190c8e0d8c49b89cb8c962aa24c0c32f03d2044c3238a9723c62de249ec93d1c7125be19a89ca927b24f432389ca927b191c8f58a0c925723b4279836b06ce24f4323892a927b0d9c279836b1f0623b42778f9d06c624f4323896e927b24f43238980927b3ce4323893c9e7324dc3238f92926f449c7c048ed89de13cc7ce836b06ce0d8c14588ed128e3e0c4a189372146246a476c4f311da357e94389e091db13bc4768f39159a29c4199811302d6357a79cc64315e204647c087270dca29ec164816b069123b627784f315e62b647c98f391f0205ac47687269f3b0dac1b18ecc9f333f2c0f492009f2749b408a811313fd3e16087843e9bab35dc8fc8dd49b8738246e1815718c93e0e7c1892b066a246a7c1c333065e254a7a9c3a903493b36259863f0c723c04766850b08ea112c2e884ed0b2a17ba790c1df06e93c7e91684d69e1f43ac2854ecf898e42745a84ecd89663c0430a81df11f93af686e8e9b88963c02306c60d1d353ad6083814a9d37184c84147758eea14420c3c10b030d2d66242848116b133860778ce099db1ef467648e987de23a2748c41325110aee06782ba9cdb01ec9304d538c1e354a013c569004d380e21391f499eb182467a4df788c64ab20b7c5e502dd37be07882c296f7148c5bd4ddb8a2a47826e9c0bd2361373e01d9252893b11b424e4dc18a2e37da050c1af014113760ce84dc99ff176c76641dd80ee33fa0c4c1dd0311365628e91649acb3d8c701445785ba40ea14fc29f08ad354e25c9110861f07dc18747d785621f5a3eac01f0fa91e863d091d097130ccc5c4439587160e5426b42a781c20a9a6a8c0531f09022e146808a9a8f0194041820d01fa014c01b828103c23d7c1ab81d1029134d62ea8f5e9a2b3e0c2a4813709ed34467cc8ee099eb18442054cf38246047421f4cf187160efa677c32919d133b60d485e521f9100670683a7080133ae128911499d30b347bf489399ba224a673c111235533962f28dda99c7445c1d2872d0e0e3c3a670c47120c5337e6d7914f187d337684b872c995f153c2d2858a99570eac2528115219d0cc62b690ad16a10cae19889df144a0cac4e04331995629041988a6c99570c8c1938b108e0313543804c3780aa34d260bc0ed04012fc60f58bdb827e122a5dcc05509aa3d8c0974b5185920bb24d8ccaf0d75249671f8dd702ae3222477c16b03d23e346ca91408f8707f434445ff880a17fc2e047bd8bba43f23dcc4b31cf11ed606c860f17c5138e2718b25074e2d423d8c12309aa3f6a3c9c113022e250a303c54f0c4a181a3bec5a31d791dd628581868e27330c2148cc08e0733dc6f7470180aa23e41e046ff9afe0f7a37ec021006204aa357c0550d711aa617e8f5a8d0f16e48b14683924a045408989f88cff117428c842308a9194e1f686528ceb11a48244657838601340e046538d6a40fa2adc2730ab5194608188ee8a73170c81783468a6b03fc0c1452d9cda10ac68a44dd81fe075c0c140a181c20134050448b82260c940b2919f2151117e19d8f86881735fc1f143d58bbe0b0a002c0050d0e0f4c2d885ab17710f4e3438bc10ad21a1c4d843d1806a0a021a8c4ab095e4732182c3ab0ad5093e1da8136849b117422c838d0845090e0198023025108fe11f8115022e24a211fc96d022627f211ec997022628920aac1551aa2379c0b08c5a82ab0554621815b1b3d05560aa81531971084e30c914483a3158c89a41cd8bca126a0d2c119224e131a0b7c519029f18748f4413b8bbe09f42ec40d9882e3d2206bc45308b602be072809e80bf0d9430d8e90802f179478f401181fe0692004c46501a210a4281816f0d2e3e743898675080e0024046400f83be46ea003c0db206d001626e87b50a662d22001c01719ba)) (q (ReplayFast.packedGroup 6 0x3d945944c558bd22c8459f8c37875625a45448b41186e312e59b864d157530de2a784a709e60684595872d0e4e18943ac865522b20b3460ec59f22c629124b4c4a712d230dc324864b15662adc2798c1c986f35843258ab7184729348ac4c1d8b42307432582c9139930762a78f950c9618945574abd8c86192c55e4bfd9636192c5554bc796662ac63258ab0967f2c94593c64b15592c8659e8a6f8c962ad2443c90b0bd2225c1dd80050b7a221a508ca8912d3192c537490b963a190c58d48979666224e3218b34910f220439b8887111b190c5924887875621c2440cefd1dee21ce2818e3290e32cfc3218b3c90d70ee4720485f814e433402684d690b30d94895484b96562cf458d8a45192a427460d48458a32105c06c92470a1d1cde5938737167d20de00a84b9241a00da419c5150c1e1744285482d895a186c2438dc10ba223f430a48198c2a124600a8490902f00545904813802a087c590856317451e6e27d8f010626437213dc0150f3639c413d84b8901f0d1c30185c2901b47040e342038bc2080a405c1d7033a07e2403c35b03091ff600a81211f5d1fe600a847d04fa04ec308896901611fc607e81488fd744e40a447138e26308a3f3c3ed1d1d1f862a988968f8f055c0a88bc68f4b186c294c51d0c810f161f68e6681830ea42a7889280d314a43204065824a496a031c5171d6500a623183ce8037140420d4015878a00a4190801500360cfc032401b80c600a4190801511020f1400d80658c8e2232012c5e324d5006e01483211f4e00541e2806900ca009400d863122c61f1c405886b025e0b1c06081170d961b4c36b872f1f0221cc3d2813f23f621c23d2c62700d2019489d830c80c700a41908015078a018c3d28a1122c60cfc4058fa7058e1f1c4358c9f0c9a21c427988448f4b16e4446469d83821a740de40c38e5a153c84b40c1822e21ea014c3c50c8e00a448540b7824a0da492d86130601019e6a08cb280c7191c1e24029878a00a4890806500ce18cc18f82c500c6192c44340638b3e00543f384f309ea16ec2dc8063065e1ff2031c015065e1fc43fc87eb094a18942a783a91f2900a631985bb0b721e943f0880b1032018c27984f5101e0f3401440639016030c06080b7093e204c88e40299016205c034806500c600a400d83c1101a0ea465f815b1bd91f863d2832907891f1e27a87e68f4b0f143259152878b468c1e2863310bd0f1642c8f51078a1f848ad85bb100e212c1e287e1105a468c061806700ca00a4012801b0ed61f9c27984f5025e20dc1e081172266453468a9202878b3dd417f822f106602dc11382c30f8e212c30e882d22b6468c061806900c600a400d8c37078a2ff41d48837024a1e9404f8c551896056c63f8c79183a0fa4146911b18ee127c45185dd1ebd312e034806500c6312c1f68dcc98ab21640f5884509ea3d425fec06500c621566a08c55103f056463e43c5805208bc7ba8c3710662164416884b0b5e089c3e380c1016e3ea40fc877317fa049422a845d106e100c2ee8855004e207c1e24f75a346030405b9179226607e449683749067212c416915b10b2030c05b806900ca018c014801b1066126c1df83a7090242ec3ef485f90be190c42c481f84e6207a7a9c54f06093d46321885e9e73153c2d0856a9da701548914989895a3c521aec61506ba48e2474c8e9131119863308cd923fa3c1275bd2390bb123a632489968cc319844748cce951f2a3c53f848315112a3e23f8485151d39be09f8239061930ae2f083b30a4630aa33ec033004a19f44964e4f885214fa59dcaa90b5e2a2a59ccb3b177e2ce45e24e398112000a713caf115f614ac5724e139c262aec3218abc9c27191c3258b489a0f01dc03e8d069c1b0c1c47b4dff960a192c5e04d2b9c9e34ac0c78e269a87118421484891f9a023a69fc07b00ee01f46914d298c862c0a61ad0a70eb230d267dcf1309ad33de89a91d699bb12a45664ba38c2a12e625d84b9006d2e6e0f48d4296eb183c7c2470399ee1c0c67d842d1bfd2d8e2dd9162969f2e641e68bc293932724582832f143511f61b1827d08f92c6623a91fe954305fc54dc4bb021d2a4e03c8fee91fb077c1ac88fc94e72c645a783a916c528a67c5862e9413186c82749f59d6e34fc1468ed293930ccc94249c58a2a143a4b2c55d1a9d24e60de9107031124de03d82b11f6524b619c8ff8925712bc2588b20860b0eac622830482db11640b684528bff12a40b585fe8e0b3d9438283fc920b16942a78e0c8a7b0dac4a9864b132d1416254852b1ea106961b581a51c26141429e8e6f034a384c7ce853d0a0a24141b1892b15420cbc0898fdb174524ae32685048a7b14143268f9d034a0dac1b1836709e21414482853d12f22dd454d8b2d065e3d4c1158b9a8a7b13c429e8939152604640fe812d065e07a46b5833d14523dd229ec53d12ca045c19789368a7b05ac089832f1f311416482892d1c2606947ce836b06c6141453a8ae912922bf457b84f1159e129c08c853d15ea16ec476c8ed0c6514f62a78ab30b4a0ea466e84c48a0b3e741b58905125a384c2828af3128e2bb42788acd04562bac558854f023216941d48d288a0b384c282864916211416324850509e22b5a282c90506d60d8c32489510c9204647c087270e623ddc3508a7b02d63e3429e85049243) (q (ReplayFast.packedGroup 6 0x2e48424b298b3a3de4593d28b0dfd0d4630783509643259c2d680c701ca1aaa374c0bd018a077c0ed86e912ce113492f4b1f818a17ba58dc1e917b5005600a8cfa957b00545d144b9802a12e255ac01516e92ace00a8cf6956300546a8492b802a24aa10ec01504392aae00a8cf2950f005467047b1802a1ec2328c0150ca1259e00a8966887f005421f4a85802a36c253fc0151ead29be00a9206816300540584a11802a418a4d2c01520c925a600a8e0091530054454493f802a48ba485c01523c923fe00a8b6a91eb00548b848ed802a3652465c0152351224e00a8f6a9097005462c483f802a3962400c01510011ed600a907e889f0054227468d802a41da2ebc01517d516b600a8dd8818f00540634037802a00da29cc0151e25036659f85d71576225c2eb8abb1c26036429c89cd09e62abc88687310daa0dbc7548a2e8a732ad430b80d906c2358429c893f022a16b41d58aab1e3213cc2ee8aaf157225a47a545ada2aa484c49f453981b20dc455a8d610c2e14842798539155e0eec55583ab18361cb43ac836f1e7216b40a68ab70b7237d22ebc7b50bae384c06c864b0d1920c6886832f23151a364ac81e9022a13cc5958f4b0e621a341b78a4506523dea2ebc5d70f6b192c48545d781b2384c30b852109e6175c29c83bb0c96138c3da89e506de212a3dac4f316560dc41b78a45029a23fa2c9c5e5029d14e667287bd004d128690f88f50a1d10e62a8872f059a18a43bb440f97ee144a1a2c4b31a9a0dd206ccb3f01b2312c06c88968677153c312883e81b3128470983450a3213cc590833b01b22aec595840f12b207a408a8f4b0e5a1cc43b286a1032a05a42878403082e2c545a2440f9c260d142508519157618cc2cf84f30c2e284420789e505920cbc8648fbf168a05a40b7c4170a1d0366709833b0c660d1450884a1164213cc21c88cb01b205bc32589cd221a1c9c37286c520b616e40b48271233a1ed42f740d9802a14646ac864b127e269408a8f4b0e5a1cc43b286a101b20dcc62c91ef03c606540b4850f0806105c58a8ab881b303645178a83157110e61a28a111c261284590833b0c66167c27986170612103c3258539139a153c58f440f802a2d7c6ac851922ee0da421c80151ab20dcc7c382d118b21abc8a391ef0b26103a19dce13068a12842798a11064220c455d8b2b06762564476889286770c8408a91291e962794393833b0dae33bc52248319c2612845088831164114e64d289cd156e0b242f485391571293691e8d54935f0c5c90d48ed802a356428c9177067610e61ba80c503be259c21c850e906313cc41888cb0642192c49f9129022a27347a5833b0e4e28bc36b8ce8906313cc41888cb8c962aba418c61706120c84252864b134a44a44e6833b149a28ba022c0450a1d12867098a111642128459284e31576242c58d84f31656129460d872d0e4e1d6436b8cef148a20c42cf863306420cec449d12913c920c65b0915914fd1ba600a80c5246a259a250cb211c260d1444b84f3164e14543258aab155e0eac2528c1b0e5a1d643b28f39156e17a455c8b61162a167c20186330a1e0cf479040d98a32105c419850f1fae0362207c519094217bc207919d08aa067c02246018c0243ea22fc6d91efd0d1659f8e13068a167c5088d610dd22ccc22f89e48dd33584558859f0c96273422fc11711d90d1670983451422117c3748b3d157627941648117065e0cc4864854f14fd1ba6537864b139a045c19885510a9e2ae42f48ab688bf232c5e384a7164220c455d89af08be29141668a83168a17748bb895902d6450437485e91682153c4494a83859a14e62a882730a71117e253845f23d6256222fd17706d2177422f8969168929fe5a285e9168120c625388310c96225c4d28a4d127e0d260b582cd06921ba439587c0949b0b348bb84f30bba2abc55c86290aa209cc7fd4831802a129c3258897106228bc28f8a4d127e3df40f1854b06e63162526d17706d2177422f8ab912d31cb43ac90a69197185c1b385e51e32232c625490b8c9a2cda465c5e50c2e0d9c78c88978c92293222fd0c108bd130630284c09127189c3ab434597fa2f1c590834517222cfa443c76516290d161a28b450c962ae2438c4051da10d165fe8345155a225c1a2c8710bd22c841d5834516662cc479c875b0e5e306c465434596420eac443834510e217a40b488931682068439687270eb21b948ac91411839224e59083ab10e217a44b448878bd2221c53f48718bd2242c93b800510e2224c1d58b3318462d02526c64b1565224e54383ab1e72293444943458bd22ff459f8e13068a128c59083ab150630dc5988df31e712a0e5908e13186e2cca540c0312325221e54288871501232e59484f30c922cb2443c3ab1506232c54445d78c962cf21a2c887068a185c23a841b0736185416285e917fa175c59f48978c962c922ebcbc7094e2c841d585d71682153c85c81a10c4e1cb45228759120245622ebc3ab12d10d162f48887112e49dc2eb85bd000a0eec2538abd15122d245a08b3d09c6187c2a78e331d560d147ca4a878c862d0a465ca87149a3ce22ebc5d724ee16f400283bb094e2af45a48b41167a138c2a7861f181a3e541628614910f221c4658bfc963f045c19848cb8bd231545978b1f16662cc44658f390eb619243978b2d09e6) (ReplayFast.packedGroup 6 0x1f2a594d2350299260e4a581f113052c363218db095433b7477283e91dd91f563ea831e92eb184c17a89748287089c0a148fb9ea210740628133090d235e78c864490ff184c47e921e878701541e14143845e050a42ec64306691e8e4958b7b0b890d2e425854a82872a84168833904920c7c0f086430c3a08e41a581431c0233841b4854d0c8e2c0c56b8ae512a215b446b90c28287187455082d10672092418f86b3028621fa1a5caa105a20ce4124831f03c2190c3158b4124d2183c3d18e01230e052431f8361005603f4323864511f62c0c5868a7b12a2309c13987530dca0d2c90f816b15e11e8e168833904920c7c934855f0286205c27787a310b90cd619683349543190c11c864716062904586832d18692a6621f8ef6866b0cd45204a6989de191252ac2d10672092418f861d02861acc40b487f8c3a13a484c8817003a02d479f887e9457184c4bacb7b12e926ce3f485c5075a02da4cec4ad1e42487a4cac2d30c3a08b435c497585aa35441278892927704fc6878f7e926733745654915a08247ba407c5ed12cd1ff658185a316111b9e307861103c2043a30fc20904dd16c630f85b08d1f0b84550462d91fa077c09983008b8b08b410f85c48b9b3dac2598b5f1ed117161b487fd11260c022d9c053006d16c6310862314a916ae0448e0a86671454787432b823231b211ccb430b5616cc6ec8b43047208ac2e6430d8bca282211cc2391fd616cc199824b0c56167c2e687cb09de0cac18686470c5a2c345638ae50bda1714117813f083e2bc41a084051bca0dc40a6432b8b3e0ccc2e687cb1fd613bc2aa824b0b6618ac18686470c5a2c345638ae50bda04fc1958af1083e10141178341153a379490e8d9c86571474515430d8c8e290211cc3331fd614742d985b1049607fc2cf8d150f9608bc11c85ed16c908e62cf8333049616c42d98d150f9615547f585fb0c560cac32389df1266186c163868f132a245449d82730bda13bc5948975047204fc18686d90dce1d9c407468f8c36267408985ed09de2ca44d98239027e1a3a4cec99d0c3602240898e7502d2121c2f684ef165208e4347813f153205ac5c64a2b894223f4747499d858e186c85585ed09de1b2c5948b550dae39ba499ca69133a27045158933059209cc08982e90da21b2c3b286e5101d1f2e2aa8ff68d8f1b1c3e58cbf07ea332a446cfe319720fcc77043338666223419985b31035382e08a80029b9b18642f08f1886670ccc1178dcc82ef45cc0bb837496cb16b45c8433386662d0e3158e1286670ccc2d98db0866716cc6e685550b3e191c199839f074a481456345cd8b6216cc68a43458b9a0d124e1c3a516c9169e1d28ac48497373411590492062373411081ff046214e411785a70c3218ac2cf8555049247341258fc31fee44542f68033183218ec00a84fd1e9a090c2d6854b1686382c92f424b8aaa07fc2cf89c30b0a3de41258fc2a0e7005428e84fca0cb145425c8c130a153c3e3078f0ea0c70dac10950598c42187c3238ae0a09f3b1c92f50498c56191c321910f1c2540ee3238a7aa06f0ebc90250318b4e18ac27d4d618c863582817c0a9202717ac20d4fe79be204aa62ec555222a0e2c7bc45a79b9a3f9c62e822f0b4d317662e900f89de3faa7fdd0eb0cd531766e68fe70c3207fc62e9039113e08847e68a7f096a3ea618d84ec98bb3f9c62e8033212531767fd863d1b9a178c2f0863b1fce3ea41728feb06de17bc05d847108ea19ac2a5917316c208c40518c5c9ff73f9c6e681ff0b3e16142ac90931f993f0e1d88fc29fef0ecc9024fe79b9a18642aa8f230b3e09249088fe68b4f3fdc2d390be9fef27942d58a1c9fdf12bc2588fcc86670ccc8ae4fed8972142a7d4c61903fe167c2ab85db19fe3ea411582211f9a29bc53f838f05b23ada7f3c1ff1f9b088411880368207040c8de4fc38aaa0ee472c4fbf96c2152a6f9c01f0772167c4e1861903fe16143078df29f6f0fcc1f78c429f5f1ff44964fa98c32155c7914fa796be3d627cec1e913093e6626586149f173db46f84f85969a3dee7b68f229eeb12ac2764f6b896635327abd233090d3d4625685170a231dd407f85109e27380418f4ef78a721852759c051038d3aae0d4880c9d1f186c25686149cb3186c29c89a49c030b4418b814901fa0c026a8c1271aa1379e6f38157197137ce55884d69bdb11bc37f4dd98c8e2c226e6cd2b0b6203626d8c64713bd365619a833313bd358632389509aa3047c01b4d2b8c8634563238b0299f7092c2ce4a9b82f62a6a67bc5ed018d33ce08e801499d303f418f4ce188ae451a542c4b5150931de25388491f9531661b5809d0a4e070a2c9c51f0b250d3616682730699122e0f4848a8f2335fc3c84c55a45a005261bc1df090d0d3620284a902d60d342834c2785a208b410f8539002a472c92b473b8e76141a60ec5dd1411306e1218c2897fb043c127803697d70ae46954bdb8582031a5d1d2350a952e462a58b75a46a0dd25b5c1d902992d8605d80c503f12d26381871302b62d165a28b490852109c6964b499dae10b469847138e264604213842d184d2d166998ee708563b62406c80d03892d0e6e09172968304944964b3f824a45e259ecc131b812c7e58f837481b3384c06c84f5112f225c6254b338bd20a12598c00f06e92cbe0f084ec965b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c43218a7a8b6316c43218a4115e22c243fe8ae5059a12a42a7917aa1270ce469583210b45211641988448b47190c19685bf1036191c84985a321d9424e8c7878721b603627b4c5e90c0134a628a90f9106d18063238d290c8617ec3fe86009d5f2bc44a38ac1159a3da45764e618bba3c620cac1e9032926a604489a8987348fc6234ba79d5e2c7429a4b8189223a3a472c35f170214d21e2c8e51cc20fdc1e24b1d85062e02389cb47163a101459a470398721c4c0a987029703077c1af43499552265c5368b8b06922eb2552cb81174e2a944c791eb160935566aa9093188d44861b480a300a2203288ec5232031446e8ee8f4ea22b187453f5111a4a23efc1f250f38626121a827c38d1b6a3efc2114f4f9256135a63dcd7f1e9e45f25aecc7b16ba3942784c549209d028e16b880d112643cc05180b90db5162e2a7858b1e1215b2835c61320d5443e30e9018a217171480ec5630dc30f443704b2d8abe167249cd01d028e2cb449c4b698ae62da435d83ab14e52d9e20c839c96a72d4c5b38b80a20f16e43304f4985023d225b3c3a507522d9a5a9c3a707522d4a87dc7ef0eea205a87cc51518594386536813f1731433e867861f8b7a187a80ec1d9203928c61d48a3096bb0fb47294a91952229245ae88ef15913a962f3925891270b4c44983d11d491dd6019851708321dd286acb0309022b12867c0b905852da62b98f9f07562da27bec5e700d12d265a489ba8ba3187425c908f0832174444986149d4b1844370889297832e2c4cb8bad1efa2aa25a4cb6d1716265c5e08cab17312cbe3098b2e8dc310547a4466987562e2a15fcd110fce0cdc36f86dd0dc21c347cd86691fe60a3c7018c991d4a01b415f4869810a01fc5a488689387270c5bf4b4b89c62d2c2428154a19b2ec41d48b7c96970e9c1d48b4aa0ff344440fd07f103d43061cb8d4ea17f00bc1e087f780fe413404280b5017e1fdc22a503787b640dc3dd82d7102d41d61f88de2a03b40748f381469bab13548f64cd58a0633526b7ce7307e239aa6aacdd502ba055c6aa4c5fa0ea317a542cc4d22260fb468180031ade063c6ae48a5914a2a1401b50bba2a2369c1f68daea17311ac2328cca9d830fdc6d2c3f11d8131468a58c42987330e46288da49adf35b41f68d6ea16300cc1e04df59cc6331c0ab8df4a157111c8bb509d8a4a149c1dd5093a3f2317a0b6c0bb02d941d670383f71be940c602b8085071a40c27d6d09319111f7e3ef90751f59207e472881f02b23eb67d68c56a063224c818509b8a46116a7f0c3bb07820e342ee80330ac61764140812b22f1032e9478fe1019634ca84bc4710935424e74083f11d090e8666283a119993ae602a83c099173aec75c83ed19491f9e3f38c8aa10b00cc011812a9e27187446082d315793a4e451884b0bcd3a2e33080d899230b447894c8b99163242646d0d5214d322e64583e919191f9e3f383f707e23a2a3f3c7e71d2532a601e803b00051b1e65383e9195119863638660a0ff056c83a87de903f207c3ef507587ee0fb46fc4f81911a41d2688cd111f0245a465c50798766125a83bc5e1141141d665e8eed07e23b92835c611073940de308855f0ac240c66a88300a01f0e949334401890210027f8c515094131161d48c4521c53f8e22a85e69f172ecc5c983cd166d3e068ab83e919653dae1e6877899c712046714f69822a3d9e2d08f529e1f0cfc3ce48b7916e321a111c7ab0766148c2f091b3176a013c00a8223013e02ec07284231ecd27160be89c49def0dcc28a836f008a11d420e84a10066060275ac7550ece43848988b149d2319ac780841302f600da513cfc9144d39d62aa85b7240939be28c866a926721fc30a48d391a624ca705c3b300c538061d58870993718ac3218a6915c92a760d28640947f3d1c276496983d233f2300cad70c022b1a3c5c14b0d111c6e091811d12d1005e38d88f5002d0cb619686238c8e190c520432d865a23c22adcf8b02550cb6323878b0472188c51f87870e52156c0a1832d0c56190c3228951103617bc3e0847116c247bc57849a7957e1014566455b8c8e156a46fc5ef08e23efa2adc2390c462e2431787870d9a0cb432189df153a42a2196c64711be08bc1964335934e2b4c2ad8a70865b2e2411c8623147e1e1c39486cd065a326c1a283351f02190c08b89de866b0cd44ea4c9b865a3fac277927896ab28843224a3f90ba18ba46fcd2b11be188c42e82390c5e1e1c3aa8c9b01b124ee87c8aea91bf22743c5d00f06591e1647983ed19790cd616388de865b08e45aa85b10c8e0cd451f8b0715c60cb431787850dae1ccc55c83cd12750cd6321833504722d542d8862f0f161d8c32186470c56384c5848ae5079a154c2c540659b62019267ec95103e2261a5c3c1f1128d260e4c181e9170e2bd21cbc477072d133e6ac880e84f733f413d408b8196022a1cdc60f073507ce06d81f28207133c0814dd9864a42aa403c1df100d36c63f4892a9a2b146474845598ab240da683c0791a0d343e1ab860c99d70c6c75a4b7b895e2dea66ec1b309a604b23d8c4cd0f6130d62da8cea8ca700fc3294007839e001a004c1d300110e6e1cd8ff0984f0fec93f4b6581c249920f9c1cf03e51f8631287e096ab191c3218a4102862e2411c864720d618bc3c386cd0c8632c44ef4b438b6e) (ReplayFast.packedGroup 6 0x61e04f8143030e0b5c168814b044e08bc63a800501b216f46bc8d0919f10f0e8208b9082870f0c0a1861d043e08b427b83331ab22af21e1c1430786047c0938758878708bc0a18063095a1dd411683be82870a7c0a181110b5608bc1e188ef0c660dcc3f88255063d100620083a71a8123be113809f11dd0f0e0a185ab210a08bc1e1829f0222027c90e89b70c6635e427b80d92082099483f8aa38a862e4240dcaa3131916ae0a1829f013e187408f8127045e16ac40d9147005a02d405e8c7b03f21fc447b863304b203645bc909720fd16ae0a18127023e187426686151122124211dd0130bb1050e14f82270b7e027c30e82e5043e08bc1168c7504760c0c1408d1b028641c43198d790b3e097c13282550d7203648a38373006616aa4d5c1630d8d16ae27b85ab17462a145c081e313562b945638b0319562b5a5d1c97f12da25848ba898c97032a142a48d111546138c1bc8ca71b4a3b12551caa316fe47ac5d245ab8c9616ac54289431282252c8ba89468b57192c5b0854908361f9c688800b066e1b7c36e870d208e0a3c2fb8e031d31050e11d829f060218fc11781430c6609548a3802b245a3d3a0a1c23b1a3616ac14f8227043e08bc1168c75060218f4322809f06e6050c05a87c50fba243c16181f903fe2fac43141438c3a2a440a145ab845e16f211dc29f044e08ec31980891a36486c44885aa84770a7c1808265047613dc5d185d3a0821a22044cc75013e022211dc29f04ca08bc11d81fd24361a222d5c3010c7a08b410f82270c3a24ac0878142853f089c2d582d31ea60a7c30e84b30c2a0ccc6e3430f861e06a214fc5ab05a60d8419c8f530c3a087c117829f163a3d8486d910b061e060a14fc5ab045a087c169836111823d4c30e81d11152183c2e9829f1701442e58e81a91ec2436c0c14f1f89563c7a86dc4b71ee5103e259837509da077c20745ab867e16ac32246e78dce0dd22d5c3390c3a41041ba80b903be16ac1b490d91441340e681924f000516ae19c8c75013e0cfc7a984ef06ea077c8f982fd011316ac325899701122e2a853cae71e962b627c2d137225d2d2632587fe9523147462a4089822a000c475808915210d364d6895314862b245738a7d15e60d3458748ef969223bc5884f539f0a3d4a838c5ab1693192c4cb81e91691263e4c985a1131d16ae4d68953159216ac56c4f8585fa3e12832cbc516da29b45cc89bb132e2eb41a68aa89f0b3e146e3500f8d1e205a7c2c22f067e00141318f8505a608bc28e82630c3a087c1168f851182005481383be9f0b098419c921b20823552684c64b135a254c5648af314fa05ac0448d089ed3224401b430f8d2a0c3c86f4f67879a403a7a9c33f09f533e65b68bc321c22e644dd899701120f3467c4f49818a0dd25d1c63f029a07645d149b7936e1ffa6e3c33f0c89028e83880a29937148432247ff932e2aa43ff8b10936f192c477cb0516162b247b38ad891d726b44d1899f122e23bc4db47ff94da23bc5d6409f844e027a099c7ff1ad231e40a98dc6813f08bc099404d976a0134057809f08a602ec4754b81872e13b25b3c61d0c7e3e124afc61d1ef6205a455d1471eda3382370c567115512e625c8b668b630e941d4895e873b12443708036860f049c08f881a8287124401b8c7105021762099c13305a216c4183839d0492050c2ae9268873b04cc1b7839c920b24ac00a92571eda4452288c517095a3a3c4828c410a2124163f78e8f00c63db453f48f1a41e241442284fc873b04cc2d88307241e092c168862b0c3a0e7453486430c8e168c64d837315762bc45848951079a06142de840b10bb05ac71b439d845a04cc2d88307241e0e7240dc4910c2a49a412285388eb31fbc5c0430790ba04cc1b78307026616c43ac892d0222092c7a98f490c86191c69588f110362bc469e90a69ea7190c3238d2b10362bc48ba8ac69e930da430e8e6121250c1e09982d10b621d6410f892d0242046c609862b0c8a0c1c8324e91a1223a42694cd5920c9304e28d83690c3a40ec816881290cb105c10f8f490c1e39e23acc75910bb17a40a1475982660dbc099824b10ba190c3238d2b10362bc44a88b090f821cb43ac886522b12176099824b0c56191432186471a56173c422881b12a22c2456381151ea518060578452873b18ac322839d0b9d0cd619a8ad48b9f0dcc28a8c1300890e76168861d1ab220cc10f8abc8267217419681330b620e742f48b3f224e18021cec13306c20b4c2d8821f065a3fac460822d1a5245e4472861d1ed213bc28e811f1aa214e43208a990922173c28e84d522220e727b4c133065a449c2f4885d0c0104ce7f5832d0b62187409983690a423984320903b1ed20da409280650fd20c0491891209ed321747b4503b8a4235645af85c5006a008c41b413390ba0cb42f481328b47190c81d41339fd60cb42d184ef0266211486d45a38b4634aa7b4cf690659424e1b48527205a442a482d2171d9a18b23fec52521ba13f22d8c339065a17a469590930642191c3218ac716121ff48c787870eaa241406c413389de0cb409985b11a5504ce28e84ad0eea14348988133055248d48f751318282018a2d8c32d0bd216c2849c3392126449e196862b0c3a448e1b090f99cc21912849cfeb06720cb42ee9093064213bc8bb88450bd2436e69585b18c8e)) (q (ReplayFast.packedGroup 6 0xa7c0059179023608b410f82d31182171430e837106de051c05b865115f102de044800b053e2cfc27d400b844e002c0448369053e187405b822f0c66167c2f380d9144244ac32084970a4a42740bf82d1125a13dc08881bb0366095412f826501e60c7c2758d11078a0afc161887d188a269c64642c395ea2b44562893b16010afe1bb89ab058505fe05b822f01120da430e800b0bce190484e829f0c66288424b80d902fe099415f82f7036640f4860907e857f08bc04483690c3a002c2f38641213a44ac6dd8a21053e0c0416b9173057e2e3c2e242bfa0d60f5c2f7417f845e02241b4861d0016179c3208525144213da05bc6450c3a02241b48a210016028e11785e68017089c0bf837b0b7e022414f809f0c3a0b9405b822f0146048408d84db0c66125c1dd80d90bd60b5418182d103a2304c45f821f04aa09947d791b9220a106c005881d057d0b5614f8089045e136c06c80b707760dec31984970146046c090817f0c3a40f410f82f704ca07442e29105016a02f46888201103d028e14f808902fe0da430e8ff90602184c30882d505ae08b421980a30c763adc2f5841b07262cbc1ba44db86f61912219c51b0fca20da05bc37b02fe02241b4829f241e049405b822f0a4a3c7c27880a312721ff21bdc0890a420da430e829f02fe13cc04f903b144217ac2ef85c911ee028c4b38df1024245cc784417f86f605fc27b440f8c66100612a914686f7022429083690c3a05fc14f903b1442177c051811b06f60b448a382550c6613ea1bdc089053e148481d861d06d228842ef80a3023604842ed817f243a0a7c044861d06d228841dd80d909f618cc6bc826522e64104784907e81470da4180822d014505fe0448369053e049405b87e9045e149410f8227060240c49168dc12241022614f8089045a100411791790c3a0dec207855b045a087c16988c10c3a204c0bf85d0881f0dec2008089045a087c789833309ed0dee200829f011208b4117821f044e45e41b0837b1d491006044829f22f2087c11682d3044e0d845d3837b11ca18742198fe686f70b4c460861d023e14e440c431d879a162a129cb530e6d02261138089053e18741bd8401045e13c42078f7b169a0bfc200837b01120a7c11784f1081e2d9c75e8dbb0c3a3dec168917311f607f431984970b3e0eec06c8c7504aa099418e831f09d6094c5428942881f100404484f1045e0dec47d861d081e3df417f895c881f3cc4207431d83fa27c44c1831d103612042968e5e84a70eec2d5864b0c9a138c129440191f619121bdc62d0112187416881d111f60a7c32284f10bd60f841bd8ecd113e2d321bdc29f0c5a0b4404488fb045e191427881fd0c6617ac30e81d107c21ea437e82810776036424b83030b7e027c1728d1b0802106c26d837b0b2e0afc00547a98776167c06c849705a23e1c63a825504be09947668d1b063e03cc54288ef0f523ef2316c29f0112241447d86450c6617ac316908507c240f48fd8401a10a0f842cf88fb03fa0a7c11783bb01b2125c30e89b7063a3abc83f80471fce15342008a7b15ae248457d44018c92100456149b78222167c14f822f0776036447d84970c3a0dec0238fe70a9a16ac32584e30ad61d6c39784c70c9a2df21bdc1fd06f60f12316c089053e257476683750c5a0c045978ee9211d257647d829f0c8a18cc132895c924324844a8495d811223ec482829f045e191468d86330b3e07f41dd80d9092e257418e8c751286340c54284eb1695250e4a3894322ea25024aec08911f6241414f822f0c8a346c319859f03fa0eec06c849718ea097c07988ef09d61a22477cd11078a2a14477490591f6381404448fb81120a7c27788fb163e17bc34a8477113e2d849058b4c91f7027c04484f311f6187416881d10bd60f8444f88f7102d23ee044837501720a7c2798fa1045e433a1bdc37b1a2119a63348b6c91df2e8c1a682c291570c742d5c64b0c9a2ec225cc4b9006d0d36242848112b90c7657a86491605094e6818986848b183c2b183bf09ad061e45f85d88113061c04482451dee0b4414f861d043e08bc28888ab04aa18cc27c4245830e022430e8253048a13dc47d8f5105ee31c2129c187045e091427b8063186e3d5a122c5150785061e044829f0c3a061c0fe834d05a2094c18e822f0c6635e4455849704b2036427b84d5048a165c83f431d830e1912129c29f069a0b440c381fd0112187411788ab04a60c74344434d830e13dc1a6921d030e07f414f8127045e35e424b80d909aa1d6479f907e85870ddc1618cac869b0a7c0c381fd0b5613f20c3c089053e187411781870c660d34168877584aa22aa1a6c29f045e03641a683bb011235e430e921b20822a8c3ba855b008e41fa3bac187053e1b8682085aba43616ac3194187869a08bc044829f0c3a061c16888ab048a1dd484286e08eeb08bc113834d013e31d48384187813e0d340448227030e0d221a6c227011208bc27a861d0bce0d3417f8528869b14741178089069a0b4410f822d18c624121a6c09f0112050a0c3c64b0699050e1a6864b20c902260a182f7030e050c044887f09ed174e817838d015102260a1829f044e061c16b82d10296022431982650ba5061e0a182d70c2643ec0a182f7030d1d6605c8374830f0a7c0c384f503fa050c168863305ae052c2d5c2650d11) (ReplayFast.packedGroup 6 0x2c30e85e9002202dc1b480a3144100462f68010816f027c00585e902850196032864481133a5c677406581120ce405b84fb06d21874510812500ca114482081ca816f02dc32240898c8a022417882c50672027c30e887f016e08bc730812111760d245528dc50c96254c5218ae7161e18a408d90c282430ce42c9861d05e2398417a809f12ea1f143ee882b1212410468540b789f60ce428e83c28113191419c8121013e0ce400585e9045e089c0448d1b016e0ce417e825104c60984005822d24362dec8208f791aaa07fc55a4121933a13ea05bc8bb06922a946e2864b14862b9c53e80b7161e10e4853411b8aa242d206bc9ad160a290c53e8a83161d02262f685e90286004628a8f210941002e30e800b02420cfc00884f301ae0da4293902d0b8a046c1699135044e022208dc121067e035c0058527002213cc1b4902d0b8a06cc11383d121260b441818381004600cc01a822f084a027c30e82e50c660364748902721ea35fc12a825f04ca45cc2f7910308e20f1468887e702360cdc36f86dd0e1a3e6c0b18ff30742319433a8c9c8367035c0dd800a81af035c1b7861d01ae048400882d311820cfc10f9179045a194430a854d0366044411384f3045e002c31980d90b3e26540e887b9059a0be445586490ada2b5c69e8af085f32ba44a48acf15ea32843e042cd8c9a192c0fe8a6312d243341948e5083670484278801081af0484008833f045e18cc27880d70366089c168822d05fe09543ea812a8367048400884f101ae421481e822d0256412c25b84ec82370c041e283771a21035e090833f002213cc117800b0c3a089c08d82d11f0e18f431f8ecd1a36087c116904d059a035a08dcb1f045a087c090833f044e004427884f3045e002c30e85dd203a1ee47f08d1b0fee205c44984b70dce1852008c121067e046c8bc822d043e0b4c11383611182002c30e837103663d847af80ff102e29fc638801119da239428c92888023212c694801108a906ce08d83610016187417c411b82420cfc0d9830705a224b408d840e860f002c0d981bb8a4e0da430e9019163d06ce090833f045e06ec31982d1036618743ba41bb963e06ce18784f7061e048419f81b305a2002c2ee861d0a46413418381210366002c2ee830f0a46413419f822f01b218cc2cf8d7905a218741eb892b04be0954132839f0c2a0c7c2a6844b17c622ac2b787531eee06ec18e864914f62b944a88fd115e10c7656e8af70c4a0c720ddc8ab03fa06ec1b3864b12d106ee2b7875b0e12192c1bc847903760ff21bcc37906fa3f7a1b3cc791ad20584724430f8016048419f81b309ea1bac1b9884b0a3e14dc11780d90c6635e411383030bba16fc04f82e5043e08b412f825504ca22fc7f0830108ba1f9c6888d39078a0ddc19b86dd0dc6411c32785f7051d0c066568ec10d8d06ce005861d03660be6730911d09ed06ee3268f8a83670bfc090833f0dc105fe4258f42824305fc1b7822700160be429381bb036605fc16983610c3a0dec18781a906022cfc090836686f718743de42f9844e06cc0dd817f06c2002c30e90f903a30b4c1b088c10016187486d81d1043e205c88590f51cdd074628f88de8377002c30e81d1061205fc0e881b3013e06ec0138dfe83a305fc17c861d06c2074400542f989f606ec0bf82d306c22304005821f05f235445d384131b810be60d981bb045a05fc460821f05a614e430e800b16f6159c30a41bb8c3a002c891817e836705fc1b0800b1b9a19120bfc1b3001606ec0bf85270c3a0be4168892d045e048432283678d2a17bc2a580d90b7a1ae423b8fbb0cc10be658f81b3801606ec2938369221d05fe00581bb0a4e0da430e81250fd208bc5bd8a2b102e05fc80c90da82ff027c00581bb168208bc3f481251b620da45bd85271456205c85087a30b7a03641e983e3029a06cc54d817e858704fc1e68de28377002c30e81bb06ce074206bc63f0c7a2acc01b839d18820e4406b4287939629f20ddc00b050e06ec11782c30f72146468a908712bd0b0e16181bb050e0b44005861d043e08b4322851f11be346c73086eb073a0bfc166c98115650b0e53481bb850e002c04f822f03760b0c43285cf09f10b0e55282d5059a0afc7cf8aa716160b0c4c941bb845e087c14382d10376002c30e82f911e2144217cc09f045e0a1c168861d1a36036400285bd08160be4325837a87af148c7c3863d22350dee4cb8aa9175a2d3c42e42f992a62c2c5738a7d15e605ac1e68e3685ab2c444cb81e917810afe3ad872f0c960afa166caa5131e16845538b0b05872e148f58ba8857f02dc853417f8c9605fa143c22f03760a1c1ba429f9dca3b743c28aa0850f02e47d090ce83a3179446b41bb8672002c30e82f90c8a398458f41b3935e43845e18b99079a37f20bfcb0514862c2c5738a7d15e6189c2a7813f079a0b343a540b792a6045456c40898ac606a2005c0b701120a7c00591790236044411782d3044e23042e28b3f06d218741b8836f028e05fc27981d1035105fe6388d7f09ee28844e285e70ac6185425183bb01b218cc2cf81b30c9606ec27185730ea61d6c399872f09862dc40bf8a4e837729945ca89c3065204fc14341b3877606cc0dd865f16d106ee5658a3315a63cec55f41b395a22bac56f8aff158a43547b3417f9706189448140b78112))) (q (q (ReplayFast.packedGroup 6 0x57c190863301b216e400586210cf61acc27a855b0ca11ace005815f0cf60c8431985b90c4235e416d856901b2167c27b862d0c9a19f41cf84911c4e2bc42548f890e6a1d548bf4491892220b233ec3cd0c4a45643a986f1195d141628282c914f519ee502832f15c9197e563832f13dd12460318123023a124425c465195ae0cbc4fe464f894a18be46d8f388c5b284c1978afa8c432c241978a1c8c03470c56744db95a60cbc4fc433b93c60cbc55b433195ee0cbc507415f845e002c2b1815f0ace191419884db0ada18042c584a706751806005822f057a100c2a083a91da216bc2b144db8ace17a42cb85630a820ea479c864b0eb6450c4f0433ba38e1502198c4fb02bf1914277836f045e002c2d5864502be0cc42c584a90ac6192c19d89e0866308bc00585630b2e12b43008e791b8215044e7840309021f3a0afc22f001617342d586450642092416d85e9051215b42a886210ac608bc005856d0aa219142f683730b9a1474190815f0a8216bc26d8f830c962784089833089b70dcc42585ed018e16b426d415f8016162c2b685510b9a273c20f815f0bfe3e0a0afc58b080a17342d688010ba209cc8528e470ed2192c36789e102be2d42310c4ad243e37040b4918708060c7c2e082c521161dba300c2d10b9d136e04a824d038e070c26d91728ab70ea42ad45d1935a0cbc4cd45cd92de29f22e2c1b9002916ae503832f15cd165e585832f143d162e506832f15e515b6433832f161d159e56c832f13fd136e16e80fd09b5158e5b98a248abf192c5e1433b850e192c1648b0b06762b9a2adc3cd0c4a3d943968763195d14b632483a9159d14a602780ae867f15a453983ab067d14462918601213513e68c38be289b7092418f44c580a608da250c31f01fa451a24cc373109511561d483a7157d10e600e802f07824772219c01d217d105629c861b006e20641d684151af241aa208c51f23b6376c063440f8bae3d0a16dc03105b6457a1fec04b07810f5e11b820d0cf50f4e0bc835e87a33f4c6e743c38bba10442388d4487373f2c67386c486ff23fc1af437b80162e240058623161a0b1c19685bf0c86191c3be90ec86f312a43bc4369834a0db21b3c37301ad0d861d584c486ab044c310878c8693186c256833312650cfe1d38b2284eb081c13a433981d6126a19bc11710610bd62b482f4863b11d41cd430f96f62ff2183c11d0f610bfe005905081b7036c79a40c18b5e030217cd0ad0ae50bd61d380d885e74a2c63842f18c8608fa16bd1a509663ea216ac8f51fd90b4e34a90de85a314843f784ad057e142c166c4750b590afe34a91ee85274164317427f81a2350a11cc3b9076220fc7cc422f8016089a116c5151d36072a113c6431b29058e3218d610c8e2b5c0b189de8447183c38d925a843f37c438841d1914a00dc30983db09d9072e28a90dc837748d40c041b382f244920b1c1190bfa233431741458232212490c414397062dc41e68b24824f09fc1aa810f006d049604988e6824342647a38e8a823f025c06b411b95922c3c2028af281af17ac06340b7880602a2051c6111569027e7058222810f14748d940658aa617fa008c59f19fe08e2005c00b002223041b082d300ca0ce4124831f1f0e03f452a914680cb002c787861d0016004416980650d660d844608227102e17a47b084b7062628fa032c4fb0c3a002c00888c105a60194093811f153213347584065801600441698361118218748bc89af044e17a413182511ec2021c0328179102e35fc5964087802208b410f88c100163c4c2af900e80cb13ec27e861d0022002c1698361044e45e42f48f61043e2c7478a86150a9a060c04f8169045e096c1318261045a26bc19088c10bda14a454886ff01b241cc74984511ebe031c1cf80f303c637fc2b887530eb61d743af869f0de60194588899713762f141bf911f032d019632585af135a2b9c78389f50bee377a008c00b1e1e004403280a32122021a051c00b00ca0b4430e801106721acc04f80a311ee1712051c06506720b440058249063e06240088145044e027c0438083016a1f143ee882b10c623642f481f903d205ac84a8908810f295400540658022021c03280b701463b3427f9091001640dc8798f748147424400585c507b61732032c2270c8a0194088800b013e18742f48375045e035c1b480a281af2d2406b40658022002c1ba889103c2077c03282d7165e0f6c40b40658016187410f822d00c902de79091f2810f0bf404340a38dd22882043c01106ea078405e81df0016187410f822d05e6019655a88a48023002c7878645010e002c00882d100ca092418f861d19c2461c307921e810f021c005801105a20194124822f013e18746709147005619f4552854d05aa0afc2b685af01b1021e032801105a2002c124831f1682112c24c809f0a3a00445a0800b05a20194124831f03c208bc113861d19c2451c64887f10c1e15342b0855d0056007c31e84d715220e7c8278249063e07840bf8087050e37fc2b8875d0d86028c4d68ec9161d028e32580a31d9226ea051cbbf13722f1415c82928023019400880a3136613ea051c4fb001600442c985e9133a346c142921b001617a404f828711ee02dc08887ff11d6192c4a98a4301462b9a05bc00b0c3a2dec4958a2b1d622ff2051caf3161e05ac8624011844e) (ReplayFast.packedGroup 6 0xfa46cd406980761ab2032c00b00ca01a45b187a080d30194034884f065e002c3fd406580160192176c61908a9046e08d8f0285a325541a6898682370e841f883f71de10196032822b023618842798069139108e630c85750471089e30b830882370194115811a82b736542b1411b8c4201a419085050a5a272427a86330d0e19ac2cf811b02b6136c67180d882b701a44e4861700ca0c240348621139214b419084f50d0e18cc282812d124603646bc84990bed046e57f832f142d019611380650c42056c5b1837309de0dbc2e685630ace046c4e78541074a192c4f081171d9d046e30c851f0bc2373442583690a96259c04dcfe908ea42ca032c15b16c613ec31084f50dee0c8431084f502b6186403282490b6e155462e83511ef208c48448cff11da306416281110b9a0bb42e8856d0d9609cc372834680cb188427a85630c960c8431084f50ac6056c2a085970b5216ac31283cd05b61744032836f0b9a0b2404d89cf0902046c2ab85db09720a041ff85d30b09046e27a85970c4a0b44587811b0b16154c13984a911290ffe310815b064213d42a085ab097208c42c088ed0b1604442548b510da21b2c38387330d8e0ffa04dc51d0bc20ecc6e6849908ba026c2e240658c42056c27a85970b563e0c32789cf0692162c2d3836f161e01942e645a78a3a18642ed85a70c81193e6e685a786de0db20adc62100d2056c2798a1b09e601a4327415b8b4e197c0ad80691bfd195624c91ee82b701a434385050a5a19ac06c836f0c4201a40ad864b13b1056e32584a5064218cc2cf806915fe29dc08b8f4b0c4a0f34164872d0e4e195438387330aa61394580815b06ce0ffc05d847912cd169e034865f1bfe01a431083210c661a1c282852d124604b42cf80d91af219ac32585f715fe11e424c83cd0b4e1c122fbc64b13b22b4457f910d094a18941e687271b5e1ccc2fb84e51b26056c1358c3e8cd72b4419789f68cbf01a431084f51bfd013e0278d388973145c25686190bb6155c2f482111d1e21ac6bc82dd05b220fc25c838d1d6d19462db91d28c9f0cbc58246218c421912316ccf514d61612310cb6300d222aa300c575044514b6501832f15bd141650c832f1605136e4f6832f158912460f4897288b313c416d8259046e485472044558a4e3fd2219c8f508b1066e7b7819a8677192411f4335864221520bdc4e908f5030e121839480d3002c06187a1018602fc017802b003a00b400580690d0e441427a85ef0ad2007401783c1005604bc05a80bd017e0c8427990e9005a0cd43d79223046d01a6190879d018602fc2f780c3017a02d410080850c2e00ac041800b0ad20c8419d8c930bbe34142ec86110c6609548a384f102f60da421980688677030c00e802d001615a411b4335816a007479f86eb212e0b5c43443318226245a182c2dd23b10b5e85d8c5082bf090c5bd40c3801615a4190815f01860b5c27986870c6613c406c859f060a0cc4324864b10fa0cd44eb43318c921802182c62d0ca218841d491590eb61cbc89f884c85af030c0af800b0ad20c84319859f0b72036419884f509220c1432582d71596274c19ac11718890c1600580c302be0c84319859f0b7215a406c833109ea0dbc24883050cfa192c16b84550fc2147c24c87611d6a179419a43058676192c18244918cf619442ad8620866b1d543b390e306690cc60af83210c6616e42b480d90b3e030c1b7800b09b61924198854f0922192c5748a7515ba275c25482c90c4a3daa26dc00b02be0c841b786330b7215a406c867b0c5a18842a784db0c9a2bc428289de89b7057c0618491864218cc2dc8b3d09ed0cee433832f160d0c1626d833b15c2276c1d4811721c6129446d42d795aa2c1c5718ab910ce0ea408b864e84b3185c0acc60f0c263382061c15f001615a419086330b3e16e406c815909e613c40bd82590186192c2968f390eb61cbc3249066818718b432883a90c9a2bc44ef80c3221105ee00583210c6616e427884f30ad203642cf87b902f6146c12c854f05ae11541828f390eb61cbc3248acf227e275a182c651047e0c1432f42d78c961934316425984b218820bdc6170f7219ac7fd8ee905ad05662b4815f01b2002c359815909ea05ec36185690016057c190863302b205ec1b384f50b7235e406c859f065e12441cf83a908aa2b2c28f85dd09320f3422e8d4b01be04b43c98cde8d87192c4e880c113a51aee2ee8845012a105c0bf4491865e456433e875b22862b2a20ac3a913d105ee2b4815f064218cc06c800b0b72056427a84db0d660dbc0bd864b13b505ee1d4832f022e3b3c53c41598d66057c19086330ad203642cf800b082a05ec361839f074e192424881590787192c4eb41598a9e0cbc56e8ae909520f0c4a4811302b21d6c35d415989520f34312869f0e7213940ac8f8d06de29d21e1c32f15ba18942ee836f14ea0f0c16486dd0eed1b0e324867d0d851b761e68625064218cc2cf87090e7213940ad83ff08f20dcc6a580c68d8f056c272417b882a057c19086330d6615a406c859f001605ec36383a70c921242363d1590eb61c2432484911e2e1b0e500832f15b91246561832f13d51056359815f064218cc2dc800b04b31924198417b8c6613dc25685b91af20b6c005849117c61c041da83ad230e105441f831f02f609643e146b38ad2)) (q (ReplayFast.packedGroup 6 0x351a1f3c26d1cfd0ad624680551d0a03242448429084e346473f80e30c1a39ea038c0551d0a3a1c232848d001a346406f80e301c2322473d807101ba01747448e83056a118473f40719912016c02a8e8508ca032438e8a93124a1af470a405d891a015474280c909121094799848d00aa3a145fa80dd1d12164487591a507cd003602a8e851d0e119424680c9017601dc0068dd700ba075438586850e3a1d342448425085a10a473f8e831e66140429784d917a5003602a8e851d0e119424680c9017602d40068e3f01ce49146448e7b007601c4413866d085a1c9473f860d81ba0ad4744427f991200ec02a8e8508ca1234939400d80ee01547428e8708ca123430684d90e0e1bd4003805b0002003464480e91cf63d34741842904fe1024145828d0b7e3d7c73b4707891a015474280c901761c74244842d17a639fa306ce87039e01dc02a8e8508ca1234064860d0e16468438e85010912109421487368c1b1234275886e891b015474280bb17ea1ccc3838e8907f60fd46448e7f01d2037c073838b17a639ec68c8e3f07c2136427584e71d0e17d429d81cf1bae017424682b11cee3d1c1ab860c891b0154742846500ee032424691a1084a10a428087379e663a0a306c2b11cee17a430647078e66015405d859104ca1c1a399c0551d0a3eb474083ef0e3709947444599871a4012095c0eb04dd01560758c8900b6039468c803b01de38fc0788e7b017202d45fa892502ba1c146bd87f101fa13642758e81069a3a1c0e7812b0b32198c33386f9019e349c1e78e771cfe0e040bd821b00aa00da095c0eb191203bc71f8925017205746bd87f109d603f43828bf52196015426a8d65025642ac8de47098cb235ea383cc891d0a3eb41fb8f2d1cfd1c1671f8c89124a05747cb8d7a8dfb2f9c32046f78c2e33b2379cf9f215a3f22378cd1f06d11bae2ac8fcc8dd318fc7df824c8dcf192c5cc46e390f22892176c36b05d9157e2af8b0a8337044c6ec81eb033502de13880b70a0d1b8621a849709ea0eea36fc5810775182e49a811914a110ae01d8041188d104642285e50a3e182c31c850d03be10444258097106a47bc07682ae870b0e1421586751172023236ec4d523791b1e181813f0c620a66363829914d60f8c92880330296317a363c6c716d648742398e6b1b66057466746c78c6237f2361c1db03fa06a41ba46b38b5e169450e467d9a9e102a33dc4cb0781174e2e9867b07e60fbc641467b9cce0fec63f466b864218ca32fc0250016197c032864b064a28ba32fc64b139900960128e12895723747e5445f8aaa16d41288f78804b197c55d8025164a19ac5228323058e19348d78b370d9613cc36b8f7f038900963358a4508be2a2406c84f509e22cdc0e28bf112b2017c01285db0351117e6258abb0956291400589e506460b2427984f5038a117c592466b96c60362255c4ab09ea2c92255c4ab0cbf002c4f244ab80ca0b242798c9f038b0714557441b82263f720e2c64b165502f62dc84f503fa1494881865f017a12bc25584ad0c26183c30d84cb0dfe071420d8bb51f4a076c335441ba2063de40fe8fcf08ba106c2ec864106d60d9478d41c589ea440c25586130c361bfc0fe85250c7a07140eb890b0cd71ac4745465f896212b42da84f5099613240fe88bd19fe18f42f18eaa817b13d405e80b50401193e2f68373018d188618883408bef307c69083f11a49174e6b78c868ba30524465814684231854108810b14dd117e89e845e8b9b071c0e180ff244117164c28f9d03d62bda2d5ccfd03d625a457d45a79556496a2cbccb71976140c633442180ca108227cc4f907d60fe463f458b841a002c11b413b9cfa184409d44539e9a494453584528adb2c9c1ef45678b2235e2067c0cf126d118623084270f11158e1ac901a8a832a041084437886e200a296d119243d14166f6854a89f3396c1f98c7c89b731c461444b9a2063e9222cc01f21611156638841a87cb4a7c1ba42d5a2063f3a14ecd731906054c6e8429987ca0f8c05d92a884bf34bc61083ed1a59096606183e2849f319c71783f11c5507be6978c2107e234ca08fcd9b18760fb46cc406980d21a1c322406988aa01a408f84fd05b601946bc86330e02099406c8d11092e089c262411f80a612e2034c4fd0c66099422a84fd04b213dc034925b0a4a0dcc3198d7905b603641b7811f245a05240f79173049e014416a424f80ca125c8c68fad0a4a062c181845904be49ac14e824f184232948e48c96849f125c8c6815320ea05520f7c52520560dac22c411f8a4a089c22c406989fa18cc132845503fa13f46bc82590c2e13dc16d80d900ca047c26b8069186e07bc91681490d1107be0af824f006e20fc1ff84f9063d047e29184d1092e3442034c4fd08aa096430b84f705b60dbc26b8069023e405c42f411f80a2057c228803714120dcc1ff811f06d901a627b845509fa096426b81fd00d248b48a3831b0d1101a61b78d1b00ca340412c861705b6057c127803706e60ffc2df8c1d06da0a2c26d829901ae032403485050a5a308464b804103dd14b6296815d1a1914b601e81ef02ba3912282cc8902ba38fa034c065060635ec6c18d8f000601a461d44db8582035a25cc243025220fc674445589fa095431943ff85ba3dca1d0c031003e08da1a6ce8108d63a1a1a3cd9f1b32) (q (ReplayFast.packedGroup 6 0x242030c08f1af6004c71f80ad0172062c0c7806080530154742842d005239fa047c0551d0a3a1c0098e3f0a76119424680c90082064c1028e7f0052288c0464029815a015474280bb084a10a48808e8280273a1c00980bb0172175c0768d191cf6032c6bd80290d26023c145828d01c639dc70a81d304320a040c880f920a9023e0148673017202ec2eb8d1901ce322401d80ad00aa3a1406481c91c9e023c73f8e83084a4402014c0cb1af602e405d85d71a32039c6448e87002612347d881531bae041c360813109b23a04014903f019d032e0568e8709ba38540e98013041e02e405d85d71a3201dc0738c89007603b473d80551d0a3a1c232848d1b9e032c33282b10ce239dc6878357050217541458e4f1d0502b6280800d015a385406d8d19032235ec02980130a0200340568e1501b634640c88d7b0202121c06e40db8026140405684871c2a00340c580e11c7e06346bd810105ee30c2056c013001a062c47e400d802612340828d1901b638fc0738c89001a00a474080ad0262375c15a80fb04fe385215ac60d0d2509fe0738c89002623f40ce827782a635ea098c10709d61b02056c0291d023a1c00981d303aa38546eb831b200d003606d8e3f01ce041468c8e87026202b4006827f1d02033e0678e828263032402a8e85091a3a1c23281051a32036c71f80e7191204c41028e7f002614bc26c827719d6375a098c60d0e8d036e0828d1900aa3a1474384650026123406480b90a7604c46eb82051cfe054406d42779d0e02ec26c84df17a63a02102c42d14461e0a082c01301720414098c1070636051a082c0e101be2492074c38d1d05038e00986110c262fd4145828d06ba39da06ec18b001604c206dcd7b0016040436e40618a6a385202ec4830049004e02a8e85017602e45fa8e8708ca004c29d8e3f01ce175c0768c891a3239ec0148e8100ba01842b384e70f21018624680551d0a03247448dcf0bea3e4202ec01300523a0405c80bb00aa3a14743853b1c7e175c68c8bf5084a10a42168e831cfe2fdc5e989651dd100a605c80bb00aa3a14743853b1c7e175c68c80291d0601840148e83017202ec02a8e850a7638fc2eb8d1901da39ec02e828b051a34d473b405d817202ec02a8e850a7638fc2eb8d1901ce322424683d10a7d00a602a8e850a7638fc0768e7b017202ec2eb8d1901ce3224232848d070e10a40148e4f0ce619bc7d886f5207e14ac203402980aa3a14214848d05160a3473b8f5f0b7e1024306870e80273a1c02e8e81002634640148e3f01ce033c13f8e82819f039c644803b00aa3a14232848d104e01860768e7b01ce322403b806100aa3a14232848d019202ec05c80b517ea109421682b521d639fc73b838d22020ac420e85bf019e3ee47ec8fd521ee074c6eb80571c2a04142e840cf851a0ac40308277040a29bc30680cf03a6075470a81051bad00a603b806100aa3a14232848d0192073c06e80db000e3ecc38e8029091232242128429085a03a47418e7f1cf6012c2fa85991d11037602a8e8508ca123406e8c8901d239ec1588e7701c61c8438f8fb10e1a19c41678e83070e10a481f8675080e137c70a85011bae0d6c0c442cf80aa3a1406485d5056a08347af86b705160d6c2308090856b10942168b19071a39fa071c48d00aa3a140648bf50912109421482cf1d0503760e780551d0a119424680c9017600a4390874709121094214842d1d0639fc9209100805301ac0f1848d00aa3a1405c80b517ea3ec4492815d1af603f43f884d909d200a41c08ab080e31404880401380ba3a0474380131d06037c64480551d0a3a1c24680dd00e239fa06ec465007e2c5a038ce8301c238fc0e780e31cf6037c64480551d0a123405d80711cee0ac432d85870bde02a406c407180a2038c06f829b2066162a009c0e11c7e073c0718e7b00c201547428465091a032400986630cda199c37c8725126e01c42448e770702109458c401381c238fc0e780e31cf6018402a8e8508ca12340648bf50026122406e84251d120b3c73b8937056a3ec403842cf98e22c6215ac3831cfe01442cc4071891a015474280e31cf611940648489084a43ac0708e3f039e037c64480bb17ea1dec2c3874f1cee39b43a485310a020e6430a401381c238fc06f806100aa3a14232848d01921c8438e8fb100e2001c5498013124a38541e784d9230d01c60718e7b01762fd41588e770baa01c4638841c80e3037c644805507ce3a1202ec0551d0a3a1c2328071056a3a0c1c982cf1a32037c0718c891cf60ac402e8e770e422c6433383e788820f9a167ce8700e20ad474180551d0a11942d986790e4a017473d80ed01d238fc1678c888b673a1c03882b51d060e4c05a8685191203a40738e7b1c7e0ac473b8b190baa10947ac86590a3235ec92e820d0b651a1615a8e8300aa3a1423286851cf603b471f82cf859e05746bd4685891a0174390860d8cce373a230c18f1c290b3e03580b908c10ad602a8e8508ca02e415a87210e3e199c3868671059e39ec07180ed01d2346471f84290cb235ec230c92509d61fc2167c48d00aa3a145fa82b11cee118468c8429041a0b3c73f80571b9e3224073860d0e1238fa167c2cf0f061404281818b100e3852306c0bb016a0e2c01b83e10b2a37c2230ce7717ea037c0708c891c7e05744928d7b0536) (ReplayFast.packedGroup 6 0x13ec30d84ad090e3704108806281f3027c8f783731ab21954199836f08e200a428a8ebd03962c8431c817a81c30824014809f23de145407085bd0f36021c6e08063086a1f6a070c09f23de00a428a80e101721e6c6e0840d00c503860058341013e47bc2388d59016204ac0634029813e47bc28a925d01c2069c42280f9005206ec24340f981c203e4256802881f3069c41980e110fe03e430b861481f314540d3850b0b9603e4070809f108a0dbc92e86dd036e07ba0e4c4930bdd069e04f82be81c3027c8f788f30a2a3564070850b243e35340d3884b05a63ba420c85cb1442414c3d28619000a16f41de80d902372f6460883ed1819038628a925d095a002c7ad409f9ab2145404f80e1033a0b3428740e18a2a027c005925d025a1b740db409f9ab203841b7811b039216b443f822d09f612b41a48e8f0a5a211404f8f6c8393046c23a81c903ab0af427d411b81c215241b783731ab2145430b84f509e635e40ea88330bd6035c35d85ad01ce21fc02286150b9612ec08d88e31d863a2a0eac0e122c614542f784750a16184c279836f0b9e2d7c08dc631080103be06c85bd1f0103860f9820f0a2a14dc0ed8205017603240fb80ef01ce03843ac887f185a051c119861709ea13cc6bc85ef01b2498c422883308fa0eec30a866106021f7c08d863122f207541ad85d50a1d07560ea8501049e14240ee825d04da42e423290bb1a6e0a3c146891084db077429887450e921a4434082b11c3a17dc87f8d8684bb075423584df0a6246843a382b11f620a3c6fb83f11931093e69f8eff0a621d2434082b304121f9a119c00b0682187a102c1db1ab2284423a820506e9083e6ac80ed20821a340ed8475040b1cfc0fc41f38a2a07cc28781d706ea3f5c0be80a916c217ba100cfc100c507ce6ac84750b5a17bc20c85cb03e507ee3c9891a83e7002c28a86190c8208ac1b68c2d1ab23f320f7d1ef0a2a23e43cd85e91851074e7358e6307da321a0e6c2ef16a2019451641c988ea37020dbc4ad0a1a018c7258a14836b147c67241af895a3a9a0c9cc7f0323054462b418d879a1b1a098c3f31b450416675861481f707bc1278191231903e630e912c81eb002c4e040e99fee0ecc3d5822281c70fd461e40dd822a044c4df40db80e61e3c0de40558386195c072805481a719ac068c00b0841033e03985cc819716942d78a66815b12546a540a18c9a45aa016c02d0106007404282370bbe1762048c035004608da047c8bd1f1e30d402b906080c333bc8468f1080bb13ac7b84055889a073476340418a02108a01fc36b1bc100f623f805c802714047934009801604a2003c18f070900060008e85000e0a5471f4001807a001c71f8001007e07e4004807300263a040038e3f03b2375c74384df007a002423c8c891f5a054c6bd80a10ee6164c09684ef038900fe01e800703fa38fa01ec009000e38fc00081af1af600fc64481531bae07641008009000e38fc0da81b700022fd4320803d203e39fa01ec009000e38fc0d78d7b007e322429b81531bae076401e801308f23eb47408463104e109c06585d6807f01cc0044013801201cc0048479000e38fc5fa8c89002600fc6bd80a10ee617940208f4d08862a72020c77301421dfc804403f9912004c73f80071c7e054c6eb81d909d604c4360803317ea05340ac83f707c6422406c40138012001c71f8bf5002635ec0a98dd703b213ac098814d230e05647a68a6b1d0e38542898e830b1e140c744824b07f618cc59a4013871606bc3b984d51d7208cc0964009800e38fc0ed80131cfe00fc00480551bae001c71f800117ea03dc64481531af6410400581f9182e202c1b286dd144200c408083d500820d7a02acdd700022fd48fb800b08ae03dc36e82771911010614b8282801334640038e3f000207640208fb50292461c6bd802b01ea38540c88e8700120242020c4eb1a32001c71f81d900aa3e5c6bd8041062638540c8803f028e007c26c847900023a040308e830df63cfc7d64061800e38fc0ec8147005611d4346405589b234640038e3f00c235ec020808f0316015427580ac819711d474140ad9d1207fc0008e8107de1bec048ce8308ea393202acd19002639fc01f8479000e38fc0008bf501ee322427584e91f5a0d340ec87cd08f613bc2ba8055084a0eea047c0071c7e076400081f880c3004c73f800b008703f436e403f802639fc0038e3f204a004c73f826f0b02015c644803f001634640038e3f00022fd43808d7b02a6375c0ec80431d02118c02a8425085203a41df40558076123c332867101a20234413818b0a6e07ea021c38b026213ac33d8054807f11e40038e3f00022fd457780f719123eb41c5893d099613546bd81531bae04c427580548027004c1fb83f50e363222009cd1900263224216804301a200fc13688270cda1c948a440558b1e0f8a01fc4651d0d001e0038c89002700047d0400783c601ac0ae89251af603f4003801309d6128482b401380d6078c49281e1002500a6005812c802701ac0f1834d1d0205746bd892501fa034c0a484d900161b7473f90cb007e1ad4693400780d6078c49281e1000e2492000c001020a3462003c31b0e09000674380131c7e0154742853b08ca123406480770052122438f871d0e4619c4351806103e60234000803b000e322412e8e7b056e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2166cfbb1e7e037c0e1429d9f0a0a7215fcefd1e1a0fdc66d42bd968a229c32188ac856f00dc85b8128856b13c45344181a2e62eac0c042b197be1902157c33113350aa617c8cb081bb0374497811712310a5e2598f14829f19245d74121888e125a061c0c307bd03ee31e926b03fa13d4068900b0a9240d45b083630c7e053c30d81db03f20dd40068d1b016a1ba44fd8121043a090c2578087072a4a6c06c839f204e0c4414b888d01f6191c4a58941129e21c44a341218c3612c416e90e505ba48b409083fe853316842d28024852f18f493586e906c613d4068853d052e13d426a80fb0a790a5e3898a8b166a05ac716428f8f0e1b341778643039d0a1e1318cfe8507076c2a5427f8c9a2e4a13bc649148109b607f819d151909763258bb282a7372c63e81531ad9093e02b82fe80cf0cd4033420f8c9205ea0cfc20f033e2d82122c00b0681090619e800b09e201a211bc64922d508ce49183a70752256c08989e8845b148483142118aae3fda0e9c4f903a5083e0eb85d684130e3c33d412586d60492102c5a3050d0806006917283e7019481141d58ac233ea0e7cb0d144907360ef8562824f1ed409341cb8aae09120d7c1131e7905ee1e18a1282ef16a41e68298820b15441398fc90da21d942e140f998be054c065cdbd07ee36aa04fcbd31f01022e3188d9e808b2a7c53a402988be3e3a006cd59005217b42f4809f00160034045887f0196011430d84ad09de121c6e080631d1e080484c8f4701b2077c201839f086a410c2a680c723de0d4c0738375060603e461c824b167217043b486cf0ea207342b88a1a81f3002c1b680f9049614f411e81130b5e286a07cc00b06da034407c853d0226219c7688a1a81f3463c32387870eaa15ac53b89d912960d5456f40458116002c08282f1013e14540228f0109f5011608280290bd20cb41258065231e1e1c36687550016022c6ac80cb0caa0dcc2f685d70c9e03e41b78d150a2a011424c887f001a14240c0844b106a4224018801f046e179420882af0cfe185484c8f470de20e7c2a68a4d05de15bc50141058196022c04f800b1ab2041490f81df109647bc7c9817702f614b41b68031003e373411b417b813e356401485ed0196487c0ef884b23de034406380e70a2a142c045887f001a002c1b78353068237345ef9043024105de045809f0016032c7c980d1001a14540bb836f19ca0d045ef417781961454082850b082600a42f48d59243e077c42585ed23de175c2f2867f011621fc2968411003e422435c4105813e12cc27d40cb81960af40458349013e13ea065c0290bda17a47f8808b1dee077c1ba8353065a3f5c1a4833310fe003404f800b194603447c9901117bd022e006809f005217a42f68d590a2a2d7c26785ad10a2022c309850b243e35346da81771096018c18d8bf7231213ea045c00d005235642f685ad10a2133c04580cb093210ec59840cb811600a4267800d0bd217b46ac8ff109b6077c31c8b208117027c6e081d4808f28a42d1400d801600a46ac851524ba00346e0850f03be1c44267884b01150036014800d0c3217a46ac8047099e032c24c84db17ee0c642db8794819700a402384cf013e0d140bd4047805200342aa800b10fe3a3c096400d8a2a49740058029001a1b7408281af10fe04a409680470c3612b40658120835f0414006809f00520d14267817b819612b427d4105801a145492e800b1b82143c096817d02ed032e00580290bd2356490f81df06ea212c7388c1a801b35641b9836f0196212c006808b813e002c01485e911f213ec61482bc801b00a42f483731ab20dbc065884b1dee062c06c83330c9e0394075854901f203240328303013e002c2c385010c3612b42778dc109aa3a3c08290831e9a188418c8b5d001a322c12f8de9056601dc0e782410f2e1a9c2358671196a022c74f40cb801600a48f784cf0552121c096409f813e1a1c014409f805217b46ac84f30c2e027c2d6887f0dfe1e7431880cb066609442ce40cb8052145427a8d590bda032c063809f0b5a2a1c073887f09e6185c37f89150f3a18c461686eb01b2226c330416f8b5e08fa04fc0290b7200a42f685e9019635648f7884b1fe20ccc28a84f30c2e18cc04f8b5f02fa05dc18883150a0a167204fc0290c66032c30b8d5923de212c199887f013e1852095c64b0f2503e607680f123dd032e01481df243e16e406540e198d20fac63540cb8c66027e1288d528053038404f851523de11c42f7816f035e07cc0148353067a0dd2014c0e1013e07cc31883210a2a47bc01484f51ab213cc23885ef01f205bc42580c701d606bc0e580d901ca032430b87eb1af2414c5908de10b96142c02284a306de002c095892301963552095c3bb000604ac27c80cb02f607a44d48ac482f705ec4c540cb8b5e1694359833f01962e0c0a2899083e7038404f91ef1ab2145423885ef02de00a427980f9018e03ac30b87eb0d1107be325823e8397176c829835316c60dd20d7c0e1013e47bc23885ef0a2a143c2e580291ab205bc06380e5243e03ac42580f90c2e13cc3f58d7909ea06bc0ddc6310d1106be0de81af11c603645428d55034f05ec4ab898a82f716942d4898c82df077c0b792348257311c6d58a4d1b66194c6dc40f9813e47bc23888330bdd038604f80291ab2038432a833301f2) (ReplayFast.packedGroup 6 0xb0c57641ed8c9607720f5c569001601a20d6c00b01ea2f1c05a80bf10862344152849f03e22eea0bbc4f103ba06b45e384f5067a07742d781770c6207ac09f864b146d07ae5e384852436002c07a8e0703da0b541f28dc90dee07ac5c34177978e13d419e921b03ba16bc5748a59027e122c318897902ee07b437b82270bd201144da8061173d07b65ac84971c0d05de52c813f02ee2e720d6c4f10359077627a81c995e219345d041b78c8e2bc20d7ccb1144d06b63258ada83571924574419b86ca37ea0ccc11711910176275805d00664a0c13c41978b2216f206fc6a905fa3eaa052c31724363f1480882f080f7002c25f86451c1a20ec0d0872d0e621c5c3b286d5085e11e403d8bc502b6170400581cf0c06154c174855f101e1b8a03dc83b03421cb438b842f08f21d9470686450016192c4f08b0f0b82222c301855f101e254c068832a809b013417e80530aaa04b4094861b1be10136088832105fa0134801812d09de098c67f8053025203fc243822b0a3a0964130807b0cc2186c03e836d114615ec6f8407d86de091203dc0250c86157c5a3871313ce154c45a85c0809b0bf4096851d0456090c13185e107663fdc67f800d009901e6186812d013a46fa03bc51f001608ac5a185e10442014c3d5807700be04741ce81c880ef08ac03b857700a618649244077876617849028cff01d215640db804c80eb01d432380750c86216a03ac079001603d403a87c90fc601ec03b807d033501e603c80750c961f6203cc64b00f21934470407980f2002c0cd807700f603d403ec113202901e6005819b014a13cc19a84f50fd901d603a81970332065c06f81ad032e02940d584f100f201dc03e8847107a14ac25481eb21cd01f60cb80a5035613c403c807d00ee193446284a903d21cea0d5c1970016037c03a807900fa01dc0d787f50fc61e7c0bd81ab094e07b439d41af832e029400580df0c2e01d403c807d00f6066c0fe812d035e22c48b5883903da03d4089841b1aae359c6b8882306b209f48cc41af97ae06b61a688ce8337065c03a81ac833307743d34197814a13d4052807900fa065c34d86990d9e3ddc372819917f2141c25484f3115d066600580df00ea1ecc42087f511621c5408c882510f60dbc40841978016037c03a807900ee06640cb87b30fea36dc458419980ea01e403b87a70fc636dc41c419780ea01e403b819903d2065a0ccc00b0f3e0cc43d640df81be002c006888f0fc5037e03b821701be066c06f82170a0201e403b82f904321b4c34f81af033108660d7887a81bf037c0068219008a0dbc40a421981be0a6c1b7864d1011085e03a800d035b1edc03a864d0f4d037e03a80df035a00340eec64d0f6d06b606f81ad00f2002c006817b035e0ccc10b8065102906be006800b022605ea0d6c64d01bd06ae00587ec81bf140403a807905f21e9c00587e30e2a1bb434f81ae80eb01d4052c8610c96243203ac32f001601d41b28617014a14941a240a58016029406f864d02f6233c198916a814b002c03a86170149037e03a861701be210400580a5814a216206fc07500161f8c052805f066220e203ac27b00ea01e403d81ab08ea06b410c8e2301be1d645088e0903ba01e403d849d1ffe388470c853b108e1f4c15c88e081bf0dcc03a80c700ca01e403d81dd1c36175c06f83171b8506b60d5827b035a08662ea8284835b06b403b807b03be0dd4032833d1a3906ae0058617051206ac03e807900f6387c13d82810436086478d8e170512185c78e8b331fd23ffc7088e25062a0ddc71688530c2e01e403e867d0c6238d42c48e3a862b216c3248846835b002c30b81ab835606b41a2428980ee01f403d8d231a0e0c547eb427b8c2e01f403b807b04f60c9419483491a46341c8b981cd00620434957828886ab178c45e434988ea0c9413d86170692077411381cd08a90d26194832511a90ca637b827b00fa01dc03d83291a460d6c6834345814a190218ac33d06290ca6192827b08ea01d420f847d04fa07740ba8bda864b0dac194431580ca34c213dc36b0c2e002c18a827b00160c9404e836b0c2e01e403e807b068a14949358de1054236ec70f434580f201f41a288cf008a45ac0bd8bf90e821c521a2c349068a0d363268840868b01e403e834517f10d263268838868b0d1432687e2868b1d0c377871505371934410427b864a024c04e807500f201f403d834104f636ec14d8e1e84f7026413d434186e2035a192c1ad06d6185c1928640867f00346dd432f801613d419f836506820cbc3f643418f3203d408b8e5506660034412432f80f201ec41c8823065e171a19fc0a51bf50cd619a869b0d9e1cac19f81190986181407a82e8867f430c3f9433580f201dc08a819886673a5438a4331822e3952194c61722560c9600580a4862b029489542f99082003442342f7801627e2178c1071d950b4e30d84fe859f007454b41f39d760a3469740f583e603d41928329110907ce06980f5064a03440bd84f3065216ec32f81f313be27644e984f5018227420f9c0d301ea0c9406885b90652276a07ac1f301a203d419780d300ca16e451e41f381a203d40f9832f01a601942dd8a3b01a60cbc2dd865f059e13cc0328a3509ea030451942cf89e601945328a5709ea156c52741f381ea0cbc032827703e503d603289bd0c96)) (q (ReplayFast.packedGroup 6 0x18c40b3868b22c6049603c800b01ea1b348548729221a292a02ccd6b16c240040928c3b204a3d0402c8346824b01ac6c68bd32319046e005889881db3fac07681ad175903b632581aa81bf005c0da40798226045c4b1401780f2098400b40d9a2d6045c0bd407982a6005c30c861b00f2301401280d907ea0fbc5ff92711801036600b8265180d01e600b8265002e01e47fe8bfe80f3185c30c8c07000a005c075802501da0fac600859b15dd005e00b8024805b136427d40178c32186c00b80d9179e00b45ea8d4907162f441f7807881b300b400b8bd507ea01e65ec82630389005e0168079002e302c1248c1504c609a200bc02d00f2186430d861d0776116493e8c0f07e630541318d4900ae301401a8091002e30bc0b08be480f30fc41fb8c2704c607e430d861d127a03d4600405d87e2009201dc057162500b601d805d04c60944304805724de167430e861900f200b406c8a8702c5036630b8619000901e601d805d04a2098c304805724de167434a405d80760094131811b0076098c03c8bd904c6185c30d805d17da13fc2a4815717e501e6237803b00ba009401d86370c3218e430b861b0c3a13fc2a480d90d52037c096807901fe049424d403b82a6065c5e68bff00ae00ec12a8c0724de300406ac3f3004900ee0cb8bff179a016c0768bfb01aa186430d861d00020acc137893d0dbe35246008425086a099c0488c0300760a2c233829512d62fbc0f281e70fa10ac61fc8024832f054c0cb8bcd180209ae1f6802484170ea4012419781da186430b819704de166c105904500ca001460341978c32185c0cb426982a63012133cbff08922f7208dc11b04ce22cc5e8426787d60fcc5e7424987f20fd45ea41f982a62ffa0e2c153179903b6076928282c718dc31c86350c3a2f645f9815d02ae1bf40218bec82a7187407a40d982a60fe406c415382a62f3c0ae8be081db03b479b8def05820bea076c0ed02c618dc31c86170c3618d430e8dd3038a076c0ef81e103f2034c12282d317de2fa42a5923502a2316413341f982c603b46e981c503c2076c134826b0c2e03445f48bcd02ae2fba0e2c5ed17b503b61b9806502c618dc30486390c36187417580ed0492009415881f91142031c1ee859d04d209ac0e242eb8c2e0ac416982c18c6e152a158c6370c32186c31a80f1016202fc21c849a82c7058c30b86190b79099e09682b082c7034c17586190c2e0014603816304ce0dcc05882c085d7182431a8083010a02fc2ec85ee858330545ec8025234e40e41fb8c0c838b2f3460283f1180103665e487c7179500960058e1301b20094325865f112e27345b18a2f09e613d416381c5193e08da125c19b0351083e039878f0d5505ae29383b3046208846798fcc828730e47db82ea813b18cc00580f501b213cc09d800d02ee185c125814313e616e46bc82f7079a0bf44df836f02d614841849223013a0cfc107416b8016271c006891f1a3605ac71541438c6616e409d800d02ee18cc00580f50b3e13cc6bc864b02862dc45c184a90c4a0bf42a78a4f06de2a541648778849718cc27985b904960b0217ec303027e486c6f142c189e618cc2dc8d7901b2002c1328091074235247ad811f196a344414a815d16b9092e3258142841f219c4f4820f218d04ee17e8b7e8127024c23e82c1049604ec04283408497024c23e82c10102092a049c07f01260d02125c17501ad011e31580470c89058e0688245180d02761b58459077646f404e880c82331484450404782c60cb400581190bf62c342f48046844f0dec695421f82c60cb42f4800b161a17ec023411982c60dec08c8163065a34ac30c85db236d058e1b78162836f190c0db416380162c3410f87870d9a0194113409b9096259c04d90de82330464125822f02c50466117800b001a190c3238b0d0c46358444e811915e10c5628f8438812f17b42f28373001a193c425809713f605fa0b1c00b02c5011e8248623064e011a17ec64b046d07b60f6866085f3099467f41c3838643bc0e342f380160bcc2114115923a04544f442f1a39e45aa175cdaf187e0fec6d942e98dba1e2a161cc351f1d0ae619e84f500d10a6e570864b172d046608c9160846f0a6c56982370d0e49ea14dc29b15a208dc56b864316c62b6214dd27b0016274456b85a10a9e08dc324916b001a2ab42798acb11a60f34312877905920dbc5384237a4f62b5c14d84f3046d0a6e5198acb00162744163829b0d963aa214dc00b01ea09f2144d0a90d9609f636b8f7e831b13640c64191853a35542e983fb07de064461f427b87e60fac662427991463442113cfc90b45087e1258065231d086e4d18643134108662f091b480eb186410f401980ea0062022ca8f0089085e7158e2907da319a05bc6e51eee05ac05b8d88841f0e9c20a41ed8c6234420f5c17715d5077632581ac839307a44b841ad835a072452d800b141613cc27a8b8d044a2dda0d6c17716c62e920bbc1ad03ba002c50581eb178e05dc1758b7683d701941918a5a83bb192c0d6c17715e22f1c2d7800b159a27541d485730eb61d7439786d503ba28dc65883210359077600589d5159a019426082e6835b2f1c56683a90c6616e45768f3922861d6a0bbc1dd02ee13d4005820e82ef002c07a8bc703ba05dc31984f509e206b40f5921b0b7235e40f68adb146e) (q (ReplayFast.packedGroup 6 0x179418a849905c503361b591be8163031c27a8025001602c4491816f001613d409684f30c6626bc2a48d54816313d4005812d001a13cc06385490a86001c01280b1188e36ac1f68db2816307fc27980c70c6626bc069800d09ea15242a1800708e202b405881b30193126468d81a6816302b43198251001604b406481ff004a074c2389235016209a4079859d03fe002c09680ad00060334012828b04521a1c051818306ea491c1a181bb027628644e188568377138c6c28d911afa0df413a40f383fe11c42f787f90ee1032601281cd0f2a2a14071400788e202b40128019001635e421e8f4d1e4a099c2b3859504f217a41e588f9058a33ac0e680d3244a46fc3c0849b019203cc0018007030606ec2718f2b1aba140c6d441bb801604ec5ca8c9f1431060e2f98132800f36fc6bb8db91ac636ac215800681e7248c119823f124e16bc76888731df9031e27981e51af217b45e9835509e607946bc85ed04f206bc30881bb09ea002c1ef88f9006600bc5e98025001a006416585b901be17a431980cb04b60b0431d82ad0506031c07981f7124608cc11f8927030616bc7688e330a060afa160c02509ea002c6fd8079124608cc11f85450b5e37d213cc3630595079600684f309ea090c01282790a8a02b40f283632082019416081ec83cb09e42a280ad001a13cc27a8243004a002c10981e5054703d40f6427989ea002c13c852106d602b48df427989e613d4012800b025a09e405682a30a3e08ac1dd866103da0b5c1e29107060218c4341892306ee02742ad829a858308ac0f24279801a13cc27a8243004a08ac0f2866103da18c4032921b20fd07961dd805708b2147c2f28432837713cc90d837303c9069e00584f5025a13cc90d8025001a0f2c54282790bd2038c0dd82c081c7069c012409d89ea027411b40cb819621d40718c428197032c62342cb801635e4343823a8583002c27a812d1aa90ace072909685370124149c00b13a62b9414d8237022e0a4c159429b85362b9427a82b38c922b7214dcae50c862b9a149c4bf001a234c00c804715ce00948b08a350d0e2d8c14d8adf15ca0ea4317428f801a006200bc01716a909e600b82f28137005c04d426f802e2972127c017049d09a600b845484cf005c6f64249802e10da121c0170a8108ee00b856c82b3005c0ac422f802e226a113c0171bc1074600b81d08433005c7304217802e102a10ac0172031083600b8eca83f3005c51041eb802e40820f3c01705fd079600b87ea83bb005c78c41c9802e0d720e2c01708f506de00b89a4836b005c3de41b3802e33920d7c0170dfd06b600b86ae8357005c53f4199802e353a0cbc017255d065600b8c08831f005c454418d802e48aa0bbc017247105c600b8fe882cf005c35c4165802e46da0b1c0171e45058600b906c82af005c6f84153802e420209ec01721f904e600b88a2826b005c2274129802e0852060c0171afd02b600b9016813f005c30a4079802e1902031c01719d9012600580f4807f07640de40119fd6147401f80490022002c113888300e63e84031822b044203ac29c8219065a155c2ed82f9001a13bc3d2823b00f211cc6ea812680f3176c2ab8078807f089c00580111fd6018c118803e80c7090c043403f802e03047f5851d044e0cb42ed80110016244c11380ad065a4a042ab85db1fd600fc3158245045e018c11d90f30d1e3f32031d2810aae176c28e80630b0213bc1068539013e053409387a4813f00940629235013d018e00a8063041a08ea01fc011015a030463a862b048a089c005832d1fd608bc012812901fe13bc26a8cff007e159c2a4821704be2d740c78d60818308ac11340ad8022002c113832d002e057c29183b30f56155c11882211f9a37c400a403f844e0cb467f822f004a159c1318d10802318ac322803f044e0cb494080ad001600441d883b9026a24fc08e80c10bb6155c140800d047504d611082268023089c19692811fde089c277832d19fe0044315822f0016496c08885b7051e0a4a01fc017065a149401f40ad845e089c315832d0c8a005c3d583b301d20bb42f0802509de02b41438fa10ace09e41b28125a03a05aa076c5190031016e00b8e4305fd016600b8308803303b409a802501da0164092813915da016c51b8627003213cc27a8adb046e234c09f83cd09ca1cd43668729222e2b046ba8bbd13aa03d40d7413980b203b4092805b146e16d400580d309ea13cc4ea823711a62772092c0ed024a2baa02dc05901da016a09acfa315d104960bb8058823716a401240f99af216a41e6818d05f903b60ee805881830d9411085250a7246cc00a8ead03663f3203cc8bf047501ae240802480332f1c00c8059836e20ea00cc0ed09e6006402c84f500d607a44b1811b044a24c45b1868712fe25ec060897c80d703b4279801900b213d408d8237044a28dc02dcb6303d501660e48ada8033046c07684f500f2002c09684f301ea0164318801916de0664345816502ce04d4035833d14a60b1c636839f07f235dc80080f88033002c07a80ed09e613d4096811b00f2016429b815300b601b419e81250d161cd40b2813f027204f451b8a4b126244a48868c9f0bfa129439387310c060b2c350819502e21a4c34b80190e9a0f241d1838909c211a42984153801603d407684f309ea04b408d807900b2) (ReplayFast.packedGroup 6 0x1bc012406d80da009216bc3fb00490b4e1fa802485830fac01242bf890a0092159c3cd00490abe2d78024855b140420f41858a020612152c5010db5006628680188547143c00c429f8a260062145c41700310a0e209801882fb05f400c427b8a36006213cc517003109d628a801884d312cc00c418183be060202ac63d00a9099e00082a4844b000437b41d186ca0892093c43f03a1020e041812680ab18ec02a4263839e08c63258d5e808f1c5c0548403086100561d985e1044200943d5823104c608ac023801484bf012401283b31856013414f41d38c62394a0cdc1d3004903e6005906f002203e441481050335094e91681aa849b1e3c26b84f68497002c0c683c084870b2416380e6811318a4044407781ae01dc8069228801b00943228a690466003410f906f1462006211ecc49238a15c4398860318a508ce32280250ad229a400685e9043e00640f280050752308a03dc02514d2087c1d48645001a0064837840500f507762f281dc845f19140068019094e002c0e7815b03da04bc63b8145040a0dbc06e42298262192c099422585c20f4a008c0111bfd087e00888ba84330044474407b802201ea101c011055d080600886e683f3004430541ed80221b8a0f2c0110abd07360088878838f004433441c38022094a0ddc011167506e6008853c835b004411e41a7802226620cdc0111009065e00887c4832b004448741918022218a0c4c0111731060e0088a7c82ff004457e416f80222c420a1c011149104ee0088b5682670044564413180222db2097c011132d04ae0088916823f00445214115802226ea07fc011135903e600887dc81e700445db40f180222aa2073c01114590386008899e81bb004453640d78022254a053c011133501de0088976804f00440138bbd1bfd011e03b80a68023087c1b78011008d0336256801881970b6404f40c98f720062060c5a7013d02c62858018815f121c00c40918bda0dcc00685210c9e16b44258090814f11743528d10813b0e94012409585ca1082048c095049a070a047c03118a9013e2f381f8805341ec00c4021808e2e2a007c12100f1001e76d8ed70a0638a2000c00109ea001c0108029001e147c3df85e10406152c141809b009d003e01085bb005233fc06984f3001e486c000802509ea001c005833f011e07b47b88477005e008c47c89670196029c11f812b0e060452047c0210b7602c2014c0210b7618cc279800f2436000401284f5001600a431d851f0a8a023c5dc8d7904c20642014c0210b76034c279800f000213d42a59041204a00a402b81610b060d3c03c4029804a002c5de85e1075e04b4014862d028608fc06e86830c9603e414d4021800e008401cc0570412079a010c00b09e6001c01080911ee10086010863300020984745402189e6000401284f50016159c010854b0a3e0eec13282a28043003427a800f09e6159c0008025000e002c8208021054601cc0738d3b1106076c50880d708ea3f8c125402184864852007c4f3000e002c007833d16c60b6c90a400f867a0194000802509e6003c04e81ec801f159c7b8863306220302000c02509e613d4003800d001637bc00788f3025a23e40c58f251e8a02bc0bb8021060601940648157013e46f48b3812f06220c6401c825f19163a743568000819302bc0108687001e13d400588f908e200342798f450192001c2f785650989032630890890aae17ba057c00d001e13cc27a800b11f23d1409684710a861524003837106ca066c83480551096073404f85c90bde15542f34021801a003c27984f5001623e47a28f2508e2001c0bb80210c2202bc0d68f27058602a42f740af801604b423885430a9202bc07f831d019218f402a40c98a8604e40dc875908b6126a057c00b025a08048b3925f063a116c5ba402182ae027c097802105c5003e05784710a9200942798007001a006400580c9092a003c03f8e8d00e648dc226849910963f940cd81df04761a243188d5503a603341fc815d0261031e06381c6819b0334078850301c103c613d8ccc819b33041f58cc8801f06f400780811095032623880af0a86152400682b30672071c0de836503122cc4344826322c5031e1b28b30815f001c6f7854909e613d4006800b015e034c31989af018e355409980c9019a458c2f980f101e62dc45278b1b12d903ce00c9161066e295a078cae51482089456b40cda2c617cc4e089df140a24a409f8b9a819317cc11f40c7815e02c61308632815f11c4003800b0b7217bc05788830672212c0638218815f002c00385bb1bde024400580f508e2002c00384f50c6213cc2b380b10b7217bc2dd8025001a322c08f8911015e007c25e852904be0a3474e88bf06ae065a057c0af04be0a342c58e9c816313d4003800d1e4e02c40068f27000e3a3423884f5001616ec2dc83bb078217bc223801d043205fc063c37106d902c62388035005e00cc011838f072216ec2dc83bb0bde111c0ca839c815b31a42818cc0800f001c130809d84ca18ca003c22b09ea002c06385490a8602b4066812d001a13cc00384710486009407980b10c62032491a849b01e2027409d847d0b7217ba09dcd1b150a0dd403285b116ba047c0ae8cb28193031c00584f50a92150c05680cd001a13cc12180f3000e11c40d985e5062a0322079c54300160eec22c822f0366)))) (q (q (ReplayFast.packedGroup 6 0xdbc1b1906f00f2050c03a876d080a2c54115801080eb002c131805506de0d8c03c80750286087c397814a80eb002c0f6807503f1050e0988075028508f600585df040a098c1b1823d02fe01e211ec5df06c61e943224233809e01540d4422f899a067400d8138841f01746128d9a83ab07540b942018036165c02e81f59dc638ac2818ede83d707ac06a82db197107ae1798cbc83ab0754659805d1da9075601282d9196903c60788d9883a311dc3ca41a78232069c1b781cd81ba071e325811e834f0ad40d3804f0352034410f8117038d069e1b781a702320ad40e680dd0c8a0b940ad82b50042071e8b0828e834f0dbc08c82e5056a192c322821f034e047c14780d122c101d628f80748387041483741b79c7a3c342818f0a80a7310c6de80d51b5d00260298008832733442818cd682e73b6465c826b1dc10516312890682770a3c2f490a520dd013e02785db002d01d6005826304ea002c1638173002204ec0a2906f026608dc20284a702ca01d40f241658aa621b486940759936069c09980d70aaa08ac63a807502c905ce1148275043e129c0058c9b0756192c0b981a720de0abc8c241458c96002c64d8131025e00840ad81cf03da191413a8fdb094e08141b780dd013a05120bfc1730276004464d864b0042071c1174173801604ec0088c9b026605cc0bf851d04ea069c11b83ab047905ce324816e8277191428e813b0016155c64d807501ae069c099822b18ea059671c80fe827708ac08c800b0aae326c28e807518ea192c098812f039a38e408a41198016098a027c04f0c89020e08b808281df09ec17540cf817207d40ba90d8809f002c0b2807f002201541b2828f009e0dbc06780dd039e056c65882c70daa08cc0c484a90c0e17a40f240cf819e08c40b2807f06de004404a82290c96047c11b83ab055e0aa2067c0d109de0dbc118864b0526047c314813f19620b1c36586d706150266100829a80ff01542ee802680cf192c07f401786ca005a02ac36f00b2015415a800b04c6064c322809506e200441b28245029a0264067807f0a92019a03fc07f101d033e00880050b7a37ac76e82f5028604fc09d407f80fe021415e4067848a019c075820e80cf1a24033811105ea05cc0a14099848a002c04c8ffd245a152417440998a42152c8128b79101e40e407740558016098c0c98645012a05941478371002206dc2df83650232065c122805503ee16b42a48cf708ee0794114888b0ed21d443958099073e3ce40d0802081330d945a28099054e0a841bf4055848a1914290800b06ca05940c9854b08e2070c1dd80cf00aa0c4c03341cb851e19120dbc09320dd065e23a82ac8037006c773419386ca178c00b41859b7236fc2818d6282e704ec0a7c2c70511052e04e84c6825315542db8584824303d4040807f032e0b3c68040f1987609ac6cd40b184d202c2051ccdb19aa31ca047c08f1cce39cc06a8c82811f023c02e82db190d023e63f82d71cd500fe16b82db032500c63ac80f680373bac2818e2e802700c427a90790062006c343803f08e2004a01fc1210061004e018801301e2132c292801b09ea07fc09486110ac210fc55584f1011e112401f814d1f9e0c3c43b80a302f20a02051c1d106e900fe21f8173007e028a094c031002603c4265859f003613d40ff859d0252053c0a5809e829f0eb424b414b8a4a00dc0858157052a023c22481bc802700c4009812189e210f2009c03109ea07f4009803109ea04f2009c1211ffa02bc00981b70296035473285031c1d052e63085031901048601884f5092e048494f814b029e06120dbcc8501aa39a20a7c3531411052e01884f5253e26243708138827b260c15785aa81e300c427a83b5092d034e88980d5189900c602b80d3003615541d881ff0b3e00c441f8351013d034e069838d086a0efa069c011055e006c0ff80f1245a33c421f859f0036313c018c64501a6091401840d38b3e034a078c00b039e0044322801b03fe167c1cf83ad088e03c4069814f029615748378a611cba0b240d6813d0375052e72c80dd058e052a0a7c59f01a6125400881ff0ac2091c0a781bb0f6a37bc3dd8aef239a09120a7c00b00220b2453083d720dd03c6322859f01a6002c008801b01be073c1cf80f10592052e2f48a6120dd04e613c80b0803704e400d9079000904e609c8303003641e424b8523253e00e40d98374827304e400d890120f2299414c813914ce006c0ff84970766090209cc01b02360abc24b83b3029d020e17790ad1bb9006e27a851d1e5e07fc2cf81e5000a046c1dc83b1076604c40698ffd09de132c26a85490062062412282b30296088409c8037051e006c0db906f039602a40f580831eb906de2028cc91cca05746d6414b8af206da018c4f505ee0794018802303a900c62cf84f503fe13bc2a484d51ffa1a2417b81e5087a00c417c8011055e14747fe8689230e052c047924285f30ecc7e18b2885ef13bc2a484d51ffa13d43449187087a147408d829900220ee41d9818900161a7415981ad1b350756277854909aa3ff42cf84f50d12461c21e84cb0062075400f90ae83ab15240ff8037020e027c2aa8011077e0abc0a5c4491a0206f40974031806207540a542f380ba3bb200dc46d00350bb628f834a85d709a400c402587d2009216dc3ef00490b661fb802480df) (ReplayFast.packedGroup 6 0x9e16c805d1de500460088006804307ac77282d71dc1005e00581fd0b5604b46b54015833a07f2008c59704d607d2006c5b9000b0014115800b000a003415a801103220a6c6af8021026605bc0168015002e060c164804120de2d0c0f2816b0c4a0acc2a98379004d01060088191000a00340108133002a005c09240158022008409980410c8a034400a4041801a0ad4008829b039612a4010813302de00b40028d5f20de41dc1b6805503ca189415985530ef20b1c1b7811e804310940104027800a00343d583b30446033475685e104f20ad401a82831686114c18340118c8a00441474015800a003415a82110ace148c00a40118042004400b8005001a0ecc2f08523056a192c0138189025e01840f28453008e0acc2cf8df30422156461584fd0a22010402681e916c2394a030c00d16860012023c0110c96003415a8017004e00142f0852308a6011c326801501e500b600680050b3e046c3e581e48023001400680210f5617842918119040a0ad432580270312191403c836d1f921b2c36b8cef01ba0dcc04d400580c2081408c802d000a0794005801100ce056c3794067823200b40f2801105920344417402d80ce00b403a8059004101d6322801100c200842f4906f0aa20464016828f012a12a407c8091048601d408281bb219101d607f821b01120382016c00b00c203442f4802d04c601d43228021051e07740dc81131fb6053c414809701cd01d6005802104c606443228075012e0912016c0d100160db432280770232002c1b680d1051e01ec00680210a4600b4102407b81a2029c10d812b04063f6a03bc00d0042148c0058d5f01fe00b40c140758bd20344005800d00420ad4322828f03ba06e407d811300ea048404b80e71fb6047a030c0610bd2002c0108017001a148c15a81e50b7a001412c809901a20acc03e8ee480cf003415a809880c3003415a8099001a0ad41b7801120de15440058021002e191414784a904c601dc0898075038e050a02ac37100fa008400b863d00160084006815f056a13f414785ed00820154800840e80ab0084005812105d9013e0668138808f003415a80e904be13f2006c00b001a098a016c02100f208542f08046802f01fc00b40278016056a006c4ff005a008400680df034e0262006c00b004e13fc016802101320da40068dcd0021009e01084ff00b2009c1478049040a428c10f404783860042013c1b5004d00860e6804f0016011c09881cf01e60a3c02a82b50042056c08b809c80ab0154023818900ce0454079828f0016073c098804f00f604440b7815b00c241bc04380dd016f33bc36c86cd1929021e027804701e6002c0e7819506ce02ec0fb80870d961b943628169037a03944b34087808e002c0ad81cf1f92013a030c117004205bc088818909520b242028273020a01840a2801101ba0794043865080f7011c0c48067022a013c00581cf0592056c7e586cb0dca01ec8cb906e80f701ec02381890bd235e40f2800b008e073c027815b1f961b2c36b816f056602dc67780dc813b027463b40b7808e03cc0ca836703ee013c1a18067019e002c0e7815b0a4204541648c9f0042152c11c8def01ca12ac14381f280f7011c0c48067022a03cc14784a9009e002c0e782c90262004404a82ef0da21b543b2860702760792033c04701e60a3c027800b039e04c40ad805504de08b48378011080a019c7e588870da1019e02380f300aa09bc837822d0022154464d816f051e12a4027800b039e0b2409881950222019c04480dd0c9e0794002862502990156023800b02b605bc079828f009e073c09781ad1fb5011e02a80470c8a08ac00882290c9602dc03d829a816f013c837822b0022002c114864b1abe0b240c8828f080a154425485c10ed21dbc36787570dde18940f280b70bfe035a05bc04f06d6326c04a839b150e203a033c1f716b50156023864500ce013c02a906f04e6034405b821f022e12aa05bd06f009e01541a1828f04521014068827305920ad404c84a9028a07942f68285020a0ab40088ea10b6e09141a88311211101560058230808f002c21086450bd2002c13181e5008e0a3c02782c900aa052c0dc80b7002214cc325854f051e04cc14d86250952053617a8f94816f192c14d84a9016e1b2c0898fca8297177c11387a502fd015615a81a502fe089a023c00b04621914027834300aa033c2cf8046819f176c2ab828f19fe061c2f58070808f013c7e486cb0dca1b4432e864b01fe0154114806b0bf2011c146905a80ab013c16480110bd220bc0f2404f8396081403e8165040a052c097804f00aa0dbc06e81ed045241bc2028017019e069c04c800b02b6053409f81971bc90596102814b03da046402a81a70c96035c099829b002e013c25480cf20de101403e836f023e0b1c0b281e50bda0ab4068814d046907b61198218808f1afc02382710521052e102836f0295073629b86448297002c13181cd00aa08140d38075858e01246ec86cb04fa026202ac23d040a41bc03a805506de0ad4005826306c619141148099051e1e9425485e3002215440a1864b235a047a0a1c0dd02de18a46694055801601540a1864b0359050e005826300aa044c06b40758396191402a906f00ea178c0088229080a154400585c1043e1da43b684a70756380439587191a260d842f881ec80eb)) (q (ReplayFast.packedGroup 6 0x149c13d854703460ab4023401585aa002c00e85e9002a4754011803503ae01340d4817904390136003805306e900d6881907d0099008e0038053006a00cc01181bf024d01360588047a01600b200ac2b52206005447c907d009e02c200ed10309ee149402684b9003a011c02a80151f76009a02ac06f09ad013e00a8fbb00590076003804d09ee17a40128b7920be1354292805303b60dd4361801d06b2094a026c00700c6014c8204047833e01cc013c08300210096003822b00a600042f486c2803b0dac81540198566171200bc053000d0046003802b004a009a003c05500ea005c00c8007003a11644618011063606aa00cc007002e015c81c8019063e462400e800109ed00be0ef82a500f248ea00ec011002e002c15a808c8023001c000801700ca020400e802f010a02d405f849f00f608241e082b5008e0f7c03b4007800e0ad40268007056a005c0328081005e021405f8883009e0f7c008404d8002005c005806700d1001e003801984aa0152003c00109ee005c182836f01320274003809b08e2127c072806500c2078c03e8111001600640c081bd014500660008471093e039494f849700aa005c005824906d206f4152804d09da17bc2c681c4800f027403e8111000213dc00b8065072e13ac27380a70196058c1c98181053e001c2cb82d900320a5434440ab8c9a07ea03ec09d000213dc00b806500fa03c461d8d99072e11dc27380a705b2032c0b18da107b60e4c00c85ef1b3a060424b8d5b019101f602a800b11f2029c03a807c814f0aac02a407d8016466c096800100fa01642624099802e0564274876a810f0a6c4a2849080fb0eec24b809a808f005c005888300d1007e069807c802f015403d8047003e0c4c2758087056a005c0068099028e041c22c809b092e01241068f6d01920c74008409b801603d40ea409983c2011a041cf4d17a600b4151407784020a7a00fd21b008d005e02383130016026c0398473010e02ac0de8017003e006407a82bf1a02029a00fd29f1e52007c0a3403d857e00f4563406183aa0b5404c404780f60004041806100ee192c15a804680ef020c00080490c96193403b409180020f9203bc00b02f6298c5d882c700ed018603084d91af202bc15980550b3e020c000800b01ea13dc6f1813f017602440a881f102f6298c4d88a5e8177002c07a900b052a32d400c81d509aa083a057c08300c20004326825c8107018400080af053602ec15a88ab0016222411b820b001603d404140bb95ee1924584404d892e03b42ee828b009902be00080af016709dc51c40af801603d426c8061000204fc6bc8de305662bdc4ed80af17e200644a6929f00820dd200bc00b056a03d400b40af96120afc57b409f821a042c04f40ad85a200f415f8960814f192c4a440a386760362023c27f0535009e0518027008d028e6618efb01aa3bba050c3bb00f2092a002c2cb0009023615c800481170b0c0024079844a0012037c0bd000901b6133800480cf2d8c00240578d0e0012029c33d000900ae318800480070064130802b1886015c033800300a636f415a82b10076369a033c00500320c840454057800a006402b86311b79015e02b80671b5e310c1588da707163dc2033c59f078e014c02bc26100310006000800480870e5c0cc4003800613ac029400380a6006400182511b01000e0028dbd18860ac46d3838b09e60ad46cb81ff00ae088411585830afa3f34059818f0502362c103829d03fa2d940c590b3000632a43eb85bf1f4d00ae12d8018804311440b8401b8dba1c0408090888033002c07a809d197200640aa802b00363d340b986dd0e0200842ba81568037001400580f50146395c00c809d02aa337402184f504da006c15140438056002c07a80a31cae006404e815509ee08bc0fe402b800a18cc002800b01ea028c72b809d0032055427982b5014206c488188f919ba01e40158f8f0afe019a015c005056a13cc00580f50146395c881809d0032055447c870120ba075200cc005001603d40518e5703b2006427991030bae34cc60b8ebf056a02840c5809d197201b403784e909d605cc0218d9f01b200ac1dd842500c6016404681770cee3a8c364864d057500ae002800b01ea027400c84eb197216ec0104019800a002c07a80a31cae076404e8cb9230e05245b5802b0066042416e809f003213d40fe910307be008430082408033001400580f505ba027c0518e57013a13dc31985450032006c7a681730aea1162051c00b01ea027465c815d1bce367c02181d509d63d348c387f10036031405788f907bd028600580f5013a32e40fe812d1cae05746cf409d84ca015204dc0fd24420ad43f880b90f1d0266002819b0b3e18c40e988b704d6394203bd16b041645ac03b817a812300146bc82b30121025e00280011111025627a80048123074c7354089800a08dc00080a0810f13cc0024017847e005a03fcd03189a0b0403ecd17249901ee39e8004809b17ac026407781b231b203ac5bb0009019e1f081d480c31e7400240558c660012026d029092d009e15882c11995009601282d705a60b6c65f4025804e331c0128cce808f3c141358cd88083018c24b402d805a0104023804d0562064c637404d9dea140c718404785ae0b4c056404180820b5c1698cc48083335c1588ef8805b028c44082d9036d) (q (ReplayFast.packedGroup 6 0x3d8c029849703fa04b400e80050026002c00084f7001a0e7c02182c5012e013c02481ef03f50026002800d000e000c7b18053000213dc025816120c24622003c0050026000427b81df052e005c1898009008613b2001c005001a000c01d8005000213dc007800d00220e3c0034011800a000c6a4800c801f0014001800d0002116402984f70c1e13b2001c0050006000427b800d04420edc2ac800f088a42f42be818e801f00142f08013000213dc0148003044200341db8559001e022c11580110c1e18442ab81530c7e17bc18e816c802300140458221000213dc647818e801f0014005812d000213dc27383970022063c0ff87af0309000e002800109ee00a40058013025a00341cf80171e620da400780030032427c16280210029000e002800b002e00340c68013000207f409684f70496116446183fd00a20b8c021801f0005003e0008445001d000e00280010026002c09680030156036200cc00b002e063411083b71ed1004e002800109ee003400c80ef0046477c00b80a10442006c00985271ec6058483080532311006e000800b096a12dc08191d5006d004e0028017001a006400084f701de008c8ef80a1001608841cf801b23aa07041b28f31031a00dc009810e803700148de88f90036412c463402383b6005c1ba800500da02d4006839f00f23d8c87881ab00270b14009802183421cc436a800b0056025a00cc01903be005c0be8374803300140ef800d003217ac010802f054a0eec03880930bb602a42ab8ea70391008600284590aae027a00cc00103be005c010800503be003400083bb1ec60a9411581a8801b000400b800d253e125c00c802180c60dd200cc0050002003424b8471093e03ac14a800b025a006400a820b0042248c4c18c33056235da010ccff1cea1a5200cc00500020bc400280010016025c051804c802b00141784013800a0222003c00709d90036002800109ee00d4006401188ee004a006c01108ee139c1cb819900120034009c3931dd217a47aa400d805a0a7a004c01706b23c82002c00906e20012004c00d0012004c09b8015004a1f2c0028523036600e2009c015001a002400c84d7056a004c2f68bd280270034004801909ae008401282b5002600140138363042648b45bc814900460072013c019001a0054045805a80470054006804b026a009400a80470f29006601a82b5004a008426880111e9a09e400c8f71006648ec0164021804a002404a803f001a001424b85230366093c09b40098032002c0048a15001a134c7214009802a134c26a80090c7a04a4002800d06c6016a004c021000a003400a800905c2055c2ae8153061a0ad4005801909a6025424b84d5018600d4008400980320022010c5ed0029006600980050a4a0d9401081c1023a0062010c0230009006601280150016001400c802103a2011c16f809500820d9409184d5056e0f640084021800a0084011c17906b20062010c005004a025402083650a4a004c15a81c10cae0b3426a802680330054005800506ca025485b85250026003406084d51d6604d200ac095006a0ad46bc82b5002e486c012801500221354009801c802b00340128005092e148c0d986950422016a009c00500420254006910300be149400a85ef0126176c02d400d800a0ad430984cb012a1334264800d002a07f410b90d7008205d4011400d802600d400640138c260ad46bc85ed035d003601282b5002e486c266809509960014008819b007e010409e8d54800b00d400280010032002c018836d20ee125c0fe8017056a486c009823b001a0042018c22b0009006600c8005002e000415a807501d200f402a8031008a193402b80b722d9015e523806b14c5015601e801700020ad402a8fc7027e45b202ac64d007b005c00080b30002001403a80e9007a00c415a813f053500f601e8ac300d62bea018c0050016005c03a800100aa0ad490d8013047637e470380d5006a316a00cc00b012d003601284d50019004e00b8f48801b00740098d54800b015c00b8031002e00041f28019002e0034002801500ae135415a921b0039015e00c80170002003401a800507ca3a2a002c2b50bda001200cc01700020ad46bc801900ae125c02c8011201601cc02e87590f1d01762928017018d016602b8017001606340a0405780ae016426583b503cd006600b8025056a486c6bc80010032015c26a805d07ca07f400e405d802e00c202bc2b51af2015c008807300b9006615a8d79002e000424b801909aa13342698061002100660008497004a07f400c8017056a486c6bc83750172077c03280f700390196000849703fa00440398d03015a038c77d4019804a0ad46bc801700020e7c02b8011201601cc02e83750172077c06d878f00fe02b40718e731e0a006404340618eb2093202ec0170a4611742ee8b1e80af005c048405581d2125a01fcc2b092d007601f801d053900fe0478f85007e3552003c0a5000d014e7e2800680930124636404f80920caa026c04910ad011e12b8006806b0984003402b80920b9a012c02b000d008604a81fc802b003400a800103f9000e001801d803a0b6c16b8c3e803b311c02e8db2802b000414a8007003a0ad4012801508b2002c1dd806300a6230c171909d0bd2440c010818d02ce01340eb8ed320fa4342011c6b1002100562f49103002a) (ReplayFast.packedGroup 0 0x94002800105e20014009800b0002003400380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34599 : (runProg 6 (evenMask 217) (s34599,get4 s34599 0) p34599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h96 h100 h108 h111 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s34599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4303 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z5383,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1844 u44 44),Z6542,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2945 57),(R Z7280 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4494 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u87 87),(R Z5522 u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2042,Z6787,Z2042,Z2042⟩,⟨Z3386,Z7590,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R Z5639 u96 96),Z1337,Z1337⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,⟨Z3649,(R Z7820 u111 111),Z3649,Z3649⟩⟩,⟨⟨Z646,Z5034,Z646,Z646⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R u82 Z2602 82),Z7102,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4371 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z5412 u120 120),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1922,Z6721,Z1922,Z1922⟩,⟨(R u57 Z3021 57),Z7338,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,Z4539,Z295,Z295⟩,⟨Z1112,Z5570,Z1112,Z1112⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6826 u111 111),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3458,Z7646,Z3458,Z3458⟩⟩,⟨⟨Z483,Z4945,Z483,Z483⟩,⟨Z1394,(R Z5665 u100 100),Z1394,Z1394⟩,⟨(R u126 Z2390 126),Z6975,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨Z681,(R Z5232 u120 120),Z681,Z681⟩,⟨Z1713,(R Z5820 u120 120),Z1713,Z1713⟩,⟨Z2667,(R Z7134 u111 111),Z2667,Z2667⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4439 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z5440 u96 96) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7415,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4584,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),(R Z5600 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6857,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3533,Z7705,Z3533,Z3533⟩⟩,⟨⟨Z519,(R Z4980 u96 96),Z519,Z519⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5699 u100 100) u120 120),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7037,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3739⟩,⟨⟨Z701,(R Z5324 u120 120),Z701,Z701⟩,⟨(R Z1762 u100 100),(R Z5860 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7173,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4463 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5490,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u7 Z1981 7),Z6764,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,(R Z7465 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),(R Z4663 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5620 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),Z6886,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3585,Z7749,Z3585,Z3585⟩⟩,⟨⟨(R u12 Z560 12),(R Z5009 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1533 126),(R Z5735 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2548 121),Z7062,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5350 u96 96),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1814 u100 100),Z6138,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2815 126),Z7249,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4319 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z5390,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,Z6602,Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z7295,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,(R (R Z4503 u100 100) u120 120),Z267,Z267⟩,⟨(R Z1075 u87 87),(R (R Z5529 u100 100) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2052,Z6808,Z2052,Z2052⟩,⟨Z3427,Z7595,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),Z4716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u31 31),(R (R Z5644 u96 96) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2339,Z6930,Z2339,Z2339⟩,⟨Z3658,(R Z7834 u111 111),Z3658,Z3658⟩⟩,⟨⟨Z651,Z5040,Z651,Z651⟩,⟨Z1680,Z5784,Z1680,Z1680⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4412 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5424,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1928,Z6726,Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7354,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5584 u120 120),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨(R Z487 u76 76),(R Z4949 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1400 12),(R Z5672 u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2396,Z6987,Z2396,Z2396⟩,Z3708⟩,⟨⟨Z685,(R Z5241 u96 96),Z685,Z685⟩,⟨Z1726,Z5830,Z1726,Z1726⟩,⟨Z2672,(R Z7149 u111 111),Z2672,Z2672⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4444 u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z952 84),Z5462,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,Z6748,Z1963,Z1963⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7434,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5606 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2163 108),Z6863,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3550,Z7713,Z3550,Z3550⟩⟩,⟨⟨(R Z541 u76 76),(R Z4984 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5705 u100 100) u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u108 Z2498 108),Z7043,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3754⟩,⟨⟨Z705,Z5333,Z705,Z705⟩,⟨Z1767,Z5962,Z1767,Z1767⟩,⟨(R u119 Z2746 119),Z7192,(R u119 Z2746 119),(R u119 Z2746 119)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5503 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1992 7),Z6771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3355,(R Z7471 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5625 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z6891,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3593,(R Z7756 u111 111),Z3593,Z3593⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5744 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u12 Z770 12),Z5363,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,Z6194,Z1819,Z1819⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7254 u111 111),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5399,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1900,Z6646,Z1900,Z1900⟩,⟨(R u121 Z2962 121),Z7301,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z271,(R Z4508 u100 100),Z271,Z271⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5540,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2056,Z6813,Z2056,Z2056⟩,⟨Z3443,Z7612,Z3443,Z3443⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨(R u95 Z1368 95),(R (R Z5650 u96 96) u120 120),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2346 u125 125),Z6939,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3666⟩,⟨⟨Z657,(R Z5048 u120 120),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5798,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2645 119),Z7120,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4424 u96 96) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5432 u96 96),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6732,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u108 Z3117 108),Z7372,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z316 7),Z4559,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5590 u96 96) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3517,Z7673,Z3517,Z3517⟩⟩,⟨⟨Z491,Z4958,Z491,Z491⟩,⟨Z1407,(R Z5682 u100 100),Z1407,Z1407⟩,⟨(R Z2425 u63 63),Z6995,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3715⟩,⟨⟨Z690,(R Z5256 u100 100),Z690,Z690⟩,⟨Z1746,(R Z5840 u120 120),Z1746,Z1746⟩,⟨Z2680,(R Z7155 u111 111),Z2680,Z2680⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4450 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5471,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨Z3318,Z7445,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R Z5611 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),Z6869,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3568,Z7721,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4988 u96 96) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u95 Z1475 95),(R Z5714 u120 120),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u57 Z2512 57),Z7048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),(R Z5342 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨(R u119 Z2757 119),Z7197,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4218⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4478 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R Z5511 u96 96),Z1023,Z1023⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z6776 u111 111),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3373,Z7477,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),(R Z4683 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1315,(R (R Z5629 u96 96) u120 120),Z1315,Z1315⟩,⟨(R u108 Z2271 108),Z6896,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3613,(R Z7800 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z625,Z5021,Z625,Z625⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5758 u120 120),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z7076,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u12 Z777 12),Z5371,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1825,Z6326,Z1825,Z1825⟩,⟨(R u64 Z2895 64),Z7267,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5405 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z6714,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7332,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,Z4527,Z290,Z290⟩,⟨(R u82 Z1107 82),(R Z5556 u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2078 u100 100),Z6821,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3451,Z7635,Z3451,Z3451⟩⟩,⟨⟨Z459,Z4937,Z459,Z459⟩,⟨(R u95 Z1378 95),(R Z5658 u100 100),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2382 126),Z6961,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3677⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5198,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5814 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7129,Z2655,Z2655⟩,Z3939⟩⟩,⟨⟨⟨Z35,(R Z4431 u96 96),Z35,Z35⟩,⟨Z917,(R Z5436 u96 96),Z917,Z917⟩,⟨Z1953,Z6737,Z1953,Z1953⟩,⟨(R u126 Z3206 126),Z7383,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4575,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R (R Z5594 u96 96) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6843,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3524,Z7689,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z497 12),Z4972,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u84 Z1422 84),(R Z5693 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u64 Z2462 64),Z7022,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3722⟩,⟨⟨Z695,Z5308,Z695,Z695⟩,⟨Z1758,(R Z5854 u120 120),Z1758,Z1758⟩,⟨(R u84 Z2701 84),Z7161,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4102⟩⟩,⟨⟨⟨Z88,(R (R Z4458 u96 96) u120 120),Z88,Z88⟩,⟨(R u84 Z1006 84),Z5481,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,⟨Z3326,(R Z7450 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R Z5615 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6876,Z2189,Z2189⟩,⟨Z3574,Z7743,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4999 u100 100) u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u95 Z1485 95),Z5725,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2541 121),Z7056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R Z5346 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,Z6022,Z1803,Z1803⟩,⟨(R Z2770 u125 125),Z7221,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5516 u96 96),Z1049,Z1049⟩,⟨Z2030,Z6782,Z2030,Z2030⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R Z4698 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u82 Z1325 82),(R Z5634 u96 96),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6910,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3642,(R Z7809 u111 111),Z3642,Z3642⟩⟩,⟨⟨Z631,Z5029,Z631,Z631⟩,⟨(R u64 Z1624 64),Z5766,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2592,Z7095,Z2592,Z2592⟩,Z3835⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5377,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1834,Z6470,Z1834,Z1834⟩,⟨(R (R Z2901 u54 54) u55 55),Z7273,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5384,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7281,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4496 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u87 87),(R Z5524 u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2044,Z6788,Z2044,Z2044⟩,⟨Z3388,Z7591,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R Z4710 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5640 u96 96) u120 120),Z1341,Z1341⟩,⟨Z2310,Z6924,Z2310,Z2310⟩,⟨Z3651,(R Z7824 u111 111),Z3651,Z3651⟩⟩,⟨⟨Z647,Z5036,Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z5780 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2605 82),Z7108,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4383,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z897 82),Z5413,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1923,Z6723,Z1923,Z1923⟩,⟨(R u57 Z3022 57),(R Z7340 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z4542 u120 120),Z296,Z296⟩,⟨(R u82 Z1114 82),(R Z5574 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2083,Z6827,Z2083,Z2083⟩,⟨Z3472,Z7647,Z3472,Z3472⟩⟩,⟨⟨Z484,Z4946,Z484,Z484⟩,⟨Z1395,(R Z5667 u100 100),Z1395,Z1395⟩,⟨(R u126 Z2391 126),Z6976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3692⟩,⟨⟨Z682,Z5233,Z682,Z682⟩,⟨Z1714,Z5821,Z1714,Z1714⟩,⟨Z2668,Z7145,Z2668,Z2668⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4440 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5441 u96 96),Z943,Z943⟩,⟨Z1959,Z6743,Z1959,Z1959⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7417,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4594,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5601 u96 96),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6858,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3534,Z7706,Z3534,Z3534⟩⟩,⟨⟨Z535,(R Z4981 u96 96),Z535,Z535⟩,⟨Z1447,(R Z5700 u100 100),Z1447,Z1447⟩,⟨(R u108 Z2491 108),Z7038,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3741⟩,⟨⟨Z702,Z5325,Z702,Z702⟩,⟨Z1763,(R Z5866 u120 120),Z1763,Z1763⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7176,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z5491 u120 120),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u7 Z1984 7),Z6766,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7466,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z4664 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,(R Z5621 u96 96),Z1282,Z1282⟩,⟨(R Z2212 u44 44),Z6888,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3587,(R Z7751 u111 111),Z3587,Z3587⟩⟩,⟨⟨(R u12 Z563 12),Z5013,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 Z1535 126),Z5738,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z7066,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨Z758,(R Z5358 u100 100),Z758,Z758⟩,⟨(R Z1815 u100 100),Z6146,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2816 126),Z7250,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4322 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5394 u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1895,Z6610,Z1895,Z1895⟩,⟨(R u121 Z2952 121),Z7297,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,(R (R Z4504 u100 100) u120 120),Z268,Z268⟩,⟨Z1076,(R Z5530 u100 100),Z1076,Z1076⟩,⟨Z2053,Z6810,Z2053,Z2053⟩,⟨Z3433,Z7605,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z430 65),(R Z4722 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u31 31),(R Z5645 u96 96),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6934,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3661,Z7835,Z3661,Z3661⟩⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5786 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u55 55),Z7113,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z5428 u120 120),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1931,(R Z6728 u111 111),Z1931,Z1931⟩,⟨Z3071,Z7355,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4547,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1119 82),(R (R Z5587 u96 96) u100 100),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u121 Z2112 121),Z6833,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3503,Z7665,Z3503,Z3503⟩⟩,⟨⟨(R Z488 u76 76),Z4950,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1401,(R (R Z5677 u100 100) u120 120),Z1401,Z1401⟩,⟨Z2402,Z6990,Z2402,Z2402⟩,Z3710⟩,⟨⟨Z686,(R (R Z5244 u96 96) u120 120),Z686,Z686⟩,⟨Z1729,(R Z5832 u120 120),Z1729,Z1729⟩,⟨Z2674,Z7150,Z2674,Z2674⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4446 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5465,Z958,Z958⟩,⟨Z1965,Z6749,Z1965,Z1965⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7436,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4610 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5608 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2164 108),Z6864,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3563,Z7716,Z3563,Z3563⟩⟩,⟨⟨(R Z543 u76 76),(R Z4985 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5710,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7045,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3756⟩,⟨⟨(R u7 Z707 7),Z5338,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,Z5970,Z1768,Z1768⟩,⟨(R u119 Z2748 119),Z7194,(R u119 Z2748 119),(R u119 Z2748 119)⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4474 u100 100),Z141,Z141⟩,⟨(R u84 Z1015 84),Z5504,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1995 7),Z6772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,Z7472,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),Z4674,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u18 18) u58 58),(R Z5626 u96 96),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨(R u108 Z2224 108),Z6893,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3594,(R Z7760 u111 111),Z3594,Z3594⟩⟩,⟨⟨Z609,Z5017,Z609,Z609⟩,⟨(R u126 Z1546 126),Z5748,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7072,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u12 Z771 12),Z5366,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1821,Z6210,Z1821,Z1821⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7255,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5400 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6654,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z7305,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4515,Z287,Z287⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5544,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2058,(R Z6815 u111 111),Z2058,Z2058⟩,⟨Z3445,Z7613,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z452 12),Z4927,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1370,(R Z5654 u100 100),Z1370,Z1370⟩,⟨(R (R Z2347 u111 111) u125 125),Z6940,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3670⟩,⟨⟨Z663,Z5049,Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5799 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 Z2646 119),Z7121,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4426 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z908 82),(R Z5433 u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6733,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3119 u123 123) u128 128),Z7375,(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5591 u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3519,(R Z7675 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R Z492 u76 76),(R Z4963 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1410 12),(R (R Z5684 u100 100) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2426 u63 63),Z6996,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3716⟩,⟨⟨Z691,(R Z5282 u120 120),Z691,Z691⟩,⟨Z1755,(R Z5844 u120 120),Z1755,Z1755⟩,⟨Z2683,Z7156,Z2683,Z2683⟩,Z4091⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4451 u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5473,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1971,Z6754,Z1971,Z1971⟩,⟨Z3319,Z7446,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4638 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R Z5612 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2175 108),(R Z6871 u111 111),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3569,Z7725,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z548 12),(R Z4989 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u95 Z1476 95),Z5715,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u57 Z2518 57),(R Z7050 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R Z5343 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨(R u119 Z2758 119),(R Z7199 u111 111),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4227⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4482 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1032,(R Z5513 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨Z386,(R Z4684 u120 120),Z386,Z386⟩,⟨(R u82 Z1316 82),(R Z5630 u96 96),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u108 Z2274 108),(R Z6898 u111 111),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3619,Z7801,Z3619,Z3619⟩⟩,⟨⟨Z626,Z5022,Z626,Z626⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5759,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z7077,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,Z3829⟩,⟨⟨Z782,Z5373,Z782,Z782⟩,⟨Z1828,Z6342,Z1828,Z1828⟩,⟨(R u64 Z2896 64),(R Z7269 u111 111),(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4358 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5406,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6715,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7333,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,Z4530,Z291,Z291⟩,⟨(R u82 Z1108 82),Z5559,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6822,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3454,Z7637,Z3454,Z3454⟩⟩,⟨⟨Z472,(R Z4939 u96 96),Z472,Z472⟩,⟨(R u95 Z1379 95),(R (R Z5660 u100 100) u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2384 126),Z6965,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3679⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5206,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2658 119),Z7130,(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4434 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R Z5437 u96 96),Z932,Z932⟩,⟨Z1954,Z6738,Z1954,Z1954⟩,⟨(R u126 Z3207 126),Z7386,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4578 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5595 u96 96) u100 100) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6845 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3527,Z7690,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z499 12),(R Z4976 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1424,(R Z5694 u100 100),Z1424,Z1424⟩,⟨Z2463,(R Z7024 u111 111),Z2463,Z2463⟩,Z3733⟩,⟨⟨Z696,(R Z5310 u120 120),Z696,Z696⟩,⟨(R Z1759 u100 100),Z5855,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u84 Z2707 84),(R Z7164 u111 111),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4459 u96 96) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z5485 u120 120),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),Z4651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5617 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R Z6881 u111 111),Z2200,Z2200⟩,⟨Z3579,(R Z7745 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z554 12),Z5002,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u95 Z1487 95),Z5726,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2542 121),Z7058,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5347 u96 96),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1805,Z6030,Z1805,Z1805⟩,⟨(R u126 Z2803 126),Z7232,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z5518 u96 96) u120 120),Z1054,Z1054⟩,⟨Z2033,Z6783,Z2033,Z2033⟩,⟨Z3382,Z7578,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4699 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5635 u96 96) u120 120),Z1326,Z1326⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6911,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3644,Z7810,Z3644,Z3644⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨(R u64 Z1625 64),Z5770,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u82 Z2593 82),Z7097,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3837⟩,⟨⟨(R Z806 u76 76),Z5378,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1837,Z6494,Z1837,Z1837⟩,⟨(R u57 Z2939 57),(R Z7275 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5387 u120 120),Z811,Z811⟩,⟨Z1879,Z6550,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z7284 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4499 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u87 87),(R Z5526 u100 100),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2047,(R Z6790 u111 111),Z2047,Z2047⟩,⟨Z3390,Z7592,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4711 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5641 u96 96),Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u61 61),Z6925,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3653,Z7825,Z3653,Z3653⟩⟩,⟨⟨Z649,Z5037,Z649,Z649⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z7110,Z2607,Z2607⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4391,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z899 82),(R Z5415 u120 120),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨(R u57 Z3032 57),Z7347,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R Z4543 u120 120),Z297,Z297⟩,⟨(R u82 Z1115 82),Z5575,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2086 57),Z6829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3498,Z7660,Z3498,Z3498⟩⟩,⟨⟨Z485,Z4947,Z485,Z485⟩,⟨(R u12 Z1397 12),(R (R Z5669 u100 100) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2393 126),Z6977,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩,⟨⟨Z683,(R (R Z5235 u96 96) u100 100),Z683,Z683⟩,⟨Z1723,(R Z5825 u120 120),Z1723,Z1723⟩,⟨Z2669,Z7146,Z2669,Z2669⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4442 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R (R Z5451 u100 100) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1961,(R Z6745 u111 111),Z1961,Z1961⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7424,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4595,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5602 u96 96),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6860 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3545,Z7707,Z3545,Z3545⟩⟩,⟨⟨Z538,(R Z4982 u96 96),Z538,Z538⟩,⟨Z1464,(R (R Z5702 u100 100) u120 120),Z1464,Z1464⟩,⟨(R u108 Z2493 108),Z7041,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3752⟩,⟨⟨Z703,(R Z5327 u96 96),Z703,Z703⟩,⟨(R Z1764 u100 100),(R Z5869 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7182,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5496 u120 120),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u7 Z1986 7),Z6767,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R Z5622 u96 96) u120 120),Z1288,Z1288⟩,⟨(R Z2213 u44 44),Z6889,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3589,Z7752,Z3589,Z3589⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z5014,(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R u126 Z1536 126),(R Z5740 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),Z7069,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u12 Z759 12),(R (R Z5360 u100 100) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1816 u100 100),Z6150,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2818 126),Z7251,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4330,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5395,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1897,Z6622,Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z7299,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,(R Z4506 u100 100),Z269,Z269⟩,⟨Z1079,Z5536,Z1079,Z1079⟩,⟨Z2054,Z6811,Z2054,Z2054⟩,⟨Z3439,Z7606,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z431 65),(R Z4723 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1365,(R (R Z5647 u96 96) u120 120),Z1365,Z1365⟩,⟨(R (R Z2344 u111 111) u125 125),Z6936,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3663,(R Z7846 u111 111),Z3663,Z3663⟩⟩,⟨⟨Z653,(R Z5044 u120 120),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5793 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2640 119),Z7116,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4422 u96 96) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5429,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨(R u64 Z3089 64),Z7356,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u82 Z1121 82),(R (R Z5588 u96 96) u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2115 121),Z6834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩,⟨⟨(R Z489 u76 76),(R Z4953 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u12 Z1404 12),(R Z5680 u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2412,Z6993,Z2412,Z2412⟩,Z3712⟩,⟨⟨Z687,(R Z5245 u96 96),Z687,Z687⟩,⟨Z1743,(R Z5835 u120 120),Z1743,Z1743⟩,⟨Z2677,Z7152,Z2677,Z2677⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4447 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u87 87),Z5466,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z6751,Z1966,Z1966⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7438,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4614,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5609 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R Z6866 u111 111),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3564,Z7718,Z3564,Z3564⟩⟩,⟨⟨(R Z544 u76 76),(R Z4986 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5711,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z7046,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R (R Z5340 u96 96) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z5990,Z1773,Z1773⟩,⟨(R u119 Z2749 119),Z7195,(R u119 Z2749 119),(R u119 Z2749 119)⟩,Z4211⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4475 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z1016 84),(R Z5506 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2007 71),Z6773,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,Z7474,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),Z4676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z5627 u96 96),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6894,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3595,Z7761,Z3595,Z3595⟩⟩,⟨⟨Z620,(R Z5018 u120 120),Z620,Z620⟩,⟨(R Z1547 u96 96),(R Z5750 u120 120),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z7074,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z774,Z5367,Z774,Z774⟩,⟨Z1822,Z6226,Z1822,Z1822⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7265,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4343,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5401,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z6682,Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7322,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z288,Z4518,Z288,Z288⟩,⟨(R u82 Z1103 82),(R Z5548 u120 120),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2071,Z6816,Z2071,Z2071⟩,⟨Z3446,Z7618,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z453 12),(R Z4934 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u95 Z1372 95),(R Z5655 u100 100),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2377 126),Z6941,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3674⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5051 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5804 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2651 119),Z7122,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4427 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z910 82),(R Z5434 u96 96),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1951,Z6735,Z1951,Z1951⟩,⟨(R u126 Z3204 126),Z7377,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4563,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5592 u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3521,Z7676,Z3521,Z3521⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨(R u12 Z1413 12),(R Z5685 u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2427 u63 63),Z7016,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3718⟩,⟨⟨Z692,Z5285,Z692,Z692⟩,⟨Z1756,(R Z5847 u120 120),Z1756,Z1756⟩,⟨Z2694,Z7158,Z2694,Z2694⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5476,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1972,Z6756,Z1972,Z1972⟩,⟨Z3321,Z7447,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R Z4639 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5613 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),Z6872,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3570,Z7741,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z549 12),(R Z4995 u100 100),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1481,(R Z5722 u120 120),Z1481,Z1481⟩,⟨(R u121 Z2535 121),Z7051,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5344 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R u119 Z2761 119),Z7200,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4231⟩⟩,⟨⟨⟨Z194,(R Z4484 u100 100),Z194,Z194⟩,⟨Z1044,(R Z5514 u96 96),Z1044,Z1044⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6780,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3376,(R Z7486 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨Z1317,(R Z5632 u96 96),Z1317,Z1317⟩,⟨(R u108 Z2280 108),Z6899,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3620,Z7803,Z3620,Z3620⟩⟩,⟨⟨Z628,(R Z5026 u120 120),Z628,Z628⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z5761,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,⟨Z2589,(R Z7079 u111 111),Z2589,Z2589⟩,Z3830⟩,⟨⟨Z788,Z5375,Z788,Z788⟩,⟨Z1830,Z6410,Z1830,Z1830⟩,⟨Z2897,Z7270,Z2897,Z2897⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4362,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z5409 u120 120),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1920,Z6716,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7336,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z293,Z4531,Z293,Z293⟩,⟨(R u82 Z1109 82),Z5564,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2080 u120 120),Z6823,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3455,Z7644,Z3455,Z3455⟩⟩,⟨⟨Z473,Z4941,Z473,Z473⟩,⟨(R u95 Z1384 95),(R Z5661 u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 Z2386 126),Z6972,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689⟩,⟨⟨Z679,(R Z5219 u120 120),Z679,Z679⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨(R Z2663 u123 123),Z7131,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4435 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z5438 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,Z6740,Z1955,Z1955⟩,⟨(R u126 Z3208 126),Z7390,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4579 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R (R Z5596 u96 96) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2131,Z6846,Z2131,Z2131⟩,⟨Z3530,Z7691,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z500 12),Z4977,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u84 Z1429 84),(R (R Z5695 u100 100) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u64 Z2464 64),(R Z7028 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3737⟩,⟨⟨Z699,(R Z5314 u96 96),Z699,Z699⟩,⟨(R Z1760 u100 100),(R Z5857 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7165,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4460 u96 96) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5486,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1976,(R Z6761 u111 111),Z1976,Z1976⟩,⟨Z3335,Z7462,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),Z4659,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5618 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,Z6884,Z2206,Z2206⟩,⟨Z3581,Z7746,Z3581,Z3581⟩⟩,⟨⟨(R u12 Z557 12),Z5005,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1490,Z5730,Z1490,Z1490⟩,⟨(R u121 Z2544 121),Z7060,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨(R u71 Z742 71),(R Z5348 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,Z6062,Z1808,Z1808⟩,⟨(R u126 Z2806 126),Z7242,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4491 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z5519 u96 96),Z1058,Z1058⟩,⟨Z2036,Z6785,Z2036,Z2036⟩,⟨Z3384,Z7582,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R Z4700 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u82 Z1328 82),(R Z5636 u96 96),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6912,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3645,(R Z7815 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z635,Z5031,Z635,Z635⟩,⟨(R u64 Z1626 64),(R Z5771 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u82 Z2596 82),Z7099,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3839⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5379 u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1839 u44 44),Z6510,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2940 57),Z7276,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5388,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6562,Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7285,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4502 u100 100) u120 120),Z247,Z247⟩,⟨Z1074,(R Z5527 u100 100),Z1074,Z1074⟩,⟨Z2049,Z6791,Z2049,Z2049⟩,⟨Z3425,(R Z7594 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),Z4715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u31 31),(R Z5643 u96 96),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6926,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,(R Z7830 u111 111),Z3656,Z3656⟩⟩,⟨⟨Z650,(R Z5039 u120 120),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5783 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7111,Z2613,Z2613⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4411 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5423,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1925,Z6725,Z1925,Z1925⟩,⟨(R u57 Z3033 57),Z7351,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R Z4544 u120 120),Z298,Z298⟩,⟨Z1116,Z5579,Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩,⟨⟨Z486,Z4948,Z486,Z486⟩,⟨Z1398,(R Z5670 u100 100),Z1398,Z1398⟩,⟨(R u126 Z2394 126),Z6986,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩,⟨⟨Z684,(R Z5237 u96 96),Z684,Z684⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨Z2671,Z7147,Z2671,Z2671⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4443 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),Z5457,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1962,Z6746,Z1962,Z1962⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7428,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4598,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1239 57),(R (R Z5605 u96 96) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6861,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3546,Z7712,Z3546,Z3546⟩⟩,⟨⟨(R Z540 u76 76),(R Z4983 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5703 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2495,Z7042,Z2495,Z2495⟩,Z3753⟩,⟨⟨Z704,Z5330,Z704,Z704⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z7191,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4471 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5500 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),Z6769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,Z7469,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),Z4667,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R Z5623 u96 96),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),Z6890,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3591,Z7754,Z3591,Z3591⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z5015,(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨(R u126 Z1544 126),Z5741,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2556,Z7070,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u12 Z764 12),(R Z5361 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨(R Z2821 u120 120),Z7252,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4334,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5398,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1899,Z6634,Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z7300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4507 u100 100),Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5539 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,Z6812,Z2055,Z2055⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩,⟨⟨Z436,(R Z4724 u120 120),Z436,Z436⟩,⟨(R Z1366 u31 31),(R Z5648 u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6938,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3665⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R u65 Z1694 65),Z5794,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z7118,Z2642,Z2642⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4423 u96 96) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z5431 u96 96) u100 100),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6731,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7357,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z4555,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1126,(R (R Z5589 u96 96) u100 100),Z1126,Z1126⟩,⟨(R u121 Z2117 121),(R Z6836 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩,⟨⟨(R Z490 u76 76),Z4956,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5681 u100 100),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2423,Z6994,Z2423,Z2423⟩,Z3713⟩,⟨⟨Z689,(R (R Z5255 u100 100) u120 120),Z689,Z689⟩,⟨Z1744,Z5838,Z1744,Z1744⟩,⟨Z2678,Z7153,Z2678,Z2678⟩,Z4084⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4448 u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z5470 u120 120),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1968,Z6752,Z1968,Z1968⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7442,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R Z5610 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z6867,Z2171,Z2171⟩,⟨Z3566,(R Z7720 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z545,(R Z4987 u96 96),Z545,Z545⟩,⟨(R u95 Z1474 95),Z5712,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R u7 Z714 7),(R Z5341 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,Z5998,Z1787,Z1787⟩,⟨Z2755,Z7196,Z2755,Z2755⟩,Z4215⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4477 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z1021 84),(R (R Z5509 u96 96) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2010 71),Z6774,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,(R Z7476 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z369 71),Z4679,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R Z5628 u96 96),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z6895,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3596,Z7798,Z3596,Z3596⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5753,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2584 u18 18) u58 58),Z7075,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3809⟩,⟨⟨(R u12 Z776 12),(R Z5370 u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1824,Z6310,Z1824,Z1824⟩,⟨(R (R u119 (R Z2874 u87 87) 119) u120 120),Z7266,(R (R u119 (R Z2874 u87 87) 119) u120 120),(R (R u119 (R Z2874 u87 87) 119) u120 120)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4346,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5403,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z6713,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7326,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4526,Z289,Z289⟩,⟨Z1106,Z5549,Z1106,Z1106⟩,⟨(R (R Z2077 u100 100) u120 120),Z6819,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3449,(R Z7620 u111 111),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z456 12),Z4935,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u95 Z1373 95),(R Z5656 u100 100),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2380 126),Z6944,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3675⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5054 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5808 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2652 119),Z7123,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3892⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4430 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z915 82),(R Z5435 u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1952,Z6736,Z1952,Z1952⟩,⟨(R u126 Z3205 126),Z7381,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,(R (R Z5593 u96 96) u100 100),Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z6842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3522,Z7680,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z496 12),(R Z4966 u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1416 u20 20),(R (R Z5690 u100 100) u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,Z3719⟩,⟨⟨Z693,Z5290,Z693,Z693⟩,⟨Z1757,(R Z5850 u120 120),Z1757,Z1757⟩,⟨(R u84 Z2696 84),(R Z7160 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4095⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4455 u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z1004 84),(R Z5478 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1973,Z6757,Z1973,Z1973⟩,⟨Z3322,Z7448,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R (R Z5614 u96 96) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z6875 u111 111),Z2187,Z2187⟩,⟨Z3572,Z7742,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z551 12),(R Z4997 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u95 Z1484 95),Z5723,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u121 Z2538 121),Z7053,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R Z5345 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1802,(R Z6018 u111 111),Z1802,Z1802⟩,⟨Z2764,Z7217,Z2764,Z2764⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5515 u96 96),Z1046,Z1046⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6781,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3378,Z7568,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u82 Z1322 82),(R Z5633 u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6909,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3621,Z7806,Z3621,Z3621⟩⟩,⟨⟨Z629,Z5027,Z629,Z629⟩,⟨Z1623,(R Z5765 u120 120),Z1623,Z1623⟩,⟨(R u82 Z2590 82),Z7080,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3833⟩,⟨⟨Z799,Z5376,Z799,Z799⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨(R u64 Z2898 64),Z7272,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4370 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z892 82) 84),Z5410,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1921,Z6719,Z1921,Z1921⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4534,Z294,Z294⟩,⟨Z1110,(R Z5569 u120 120),Z1110,Z1110⟩,⟨(R (R Z2081 u100 100) u120 120),Z6824,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3456,Z7645,Z3456,Z3456⟩⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R Z1391 u123 123),(R Z5664 u100 100),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2388 126),Z6974,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩,⟨⟨Z680,Z5220,Z680,Z680⟩,⟨Z1712,Z5819,Z1712,Z1712⟩,⟨Z2666,Z7132,Z2666,Z2666⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4438 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z5439 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨(R u126 Z3209 126),Z7413,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R Z5598 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z6856,Z2136,Z2136⟩,⟨Z3531,Z7692,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4979 u96 96) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u84 Z1435 84),(R Z5696 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u64 Z2474 64),Z7029,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3738⟩,⟨⟨Z700,Z5317,Z700,Z700⟩,⟨(R Z1761 u100 100),Z5858,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2719,(R Z7170 u111 111),Z2719,Z2719⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4462 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z5488,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,⟨Z3337,Z7463,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),(R Z4662 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5619 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,⟨Z3582,Z7748,Z3582,Z3582⟩⟩,⟨⟨(R u12 Z558 12),Z5006,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1498 u125 125),Z5734,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),Z7061,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5349 u96 96) u120 120),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1813 u100 100),Z6130,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2807 126),Z7246,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4492 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z5521 u100 100),Z1067,Z1067⟩,⟨Z2041,Z6786,Z2041,Z2041⟩,⟨Z3385,Z7589,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u82 Z1331 82),(R Z5638 u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6920,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3647,Z7818,Z3647,Z3647⟩⟩,⟨⟨Z644,(R Z5033 u120 120),Z644,Z644⟩,⟨(R (R Z1627 u30 30) u31 31),(R Z5776 u120 120),(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨Z2598,Z7101,Z2598,Z2598⟩,Z3840⟩,⟨⟨(R Z808 u96 96),Z5380,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1843 u44 44),Z6538,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z2941 57),Z7278,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4302 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34599 ok34599)
