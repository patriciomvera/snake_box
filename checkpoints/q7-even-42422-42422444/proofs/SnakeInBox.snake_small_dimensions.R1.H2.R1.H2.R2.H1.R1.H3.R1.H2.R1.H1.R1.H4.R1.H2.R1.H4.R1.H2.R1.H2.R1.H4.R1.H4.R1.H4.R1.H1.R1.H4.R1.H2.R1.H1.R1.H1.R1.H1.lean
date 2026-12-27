import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s39992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712122612) (lf 90117) (lf 90117)) (node (lf 4228112411) (lf 105560632983563) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 9150620994035402981440) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 693635710233821204) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 614411) (lf 3162395) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 8412535036313332006936) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1117010363385905238) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 8560226089090658467876) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 819749695013699628) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 134701583368234) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941351) (lf 8560226107782356140102) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 18143619768329) (lf 3408231) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 837769592691966006) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 8560289124092278980616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16040943847))) (node (node (node (lf 1335431) (lf 16510599358) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 1117009264881107028) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309487) (lf 117654187327560) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526963769369) (lf 999881586956828694) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 918828891648401540) (lf 3326241) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127555161342116) (lf 83570400493592) (lf 127555161342116) (lf 127555161342116)) (node (lf 98531217785703672605851654) (lf 1035953266137808996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 8560181054193896308774) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980840614172431630340) (lf 3490121) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040452267) (lf 954857685445673004) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920055308) (lf 1103496271203270726) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 66528037642341)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 8486457137089800208438) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150867) (lf 8559955859918876213260) (lf 14430150867) (lf 14430150867)) (lf 7583965233))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 136347495694347) (lf 12013887651) (lf 12013887651)) (node (lf 106115624304816) (lf 128650377510984) (lf 106115624304816) (lf 106115624304816)) (node (lf 122610245066907) (lf 747682204297248794) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1433745) (lf 3440941) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 9150620972045170425880) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 1103490769484300296) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 96762929283120) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117110136283269) (lf 3391829) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8412535051706494795828) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 7674512142180183867400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1630363545429098570)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511056563710617616408) (lf 963872581281824826) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1531272257522401300) (lf 7674584201973245181964) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1859795))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 9150548947436481200212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 1044943972181000224) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 3288604689) (lf 3359031) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511147) (lf 1116978477548503068) (lf 103915728511147) (lf 103915728511147)) (node (lf 57730333745161) (lf 134700509626394) (lf 57730333745161) (lf 57730333745161)) (node (lf 65427854647335) (lf 1044949469739221048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 100615985504407) (lf 3490139) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 954862084565925940) (lf 12550824083) (lf 12550824083)) (node (lf 14027448519) (lf 891787497708126216) (lf 14027448519) (lf 14027448519)) (lf 15906726093)) (node (node (lf 1279039888305635340) (lf 1116978477548142603) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221082) (lf 9150539929242110165056) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103367511432038939215151126) (lf 936825693676175372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130791)))) (node (node (node (node (lf 155655) (lf 2007261) (lf 155655) (lf 155655)) (node (lf 6375858207) (lf 116553870278663) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935570990) (lf 981896874993221704) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332287348761) (lf 747678905762365460) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42334217805837) (lf 3293467) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 837753100017549336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 1117010363386036310) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510338081) (lf 765703202024013862) (lf 6510338081) (lf 6510338081))) (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 819749697698054188) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576194228418) (lf 134703328297016) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076870068535266394278) (lf 936859779073704010) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 48929945346057) (lf 3228009) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772698647) (lf 7822284278442500816950) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027440332) (lf 6051198665889813790732) (lf 14027440332) (lf 14027440332)) (lf 16040943791))) (node (node (node (lf 1597603) (lf 991329) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 119853210615819) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292335) (lf 125351037239368) (lf 12819292335) (lf 12819292335)) (node (lf 103972048137830297449857048) (lf 936831191234314262) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 7896161310237346398232) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 1117018059967430756) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442819) (lf 7453277332776530870314) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516339626131) (lf 3375437) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 121509793849541) (lf 1103509466014089296) (lf 121509793849541) (lf 121509793849541)) (lf 13282160193960349040712)) (node (node (lf 10268885128) (lf 3482023) (lf 10268885128) (lf 10268885128)) (node (lf 1107986125593821334) (lf 9150548930943806783542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698602707) (lf 6125012663782550487052) (lf 14698602707) (lf 14698602707)) (lf 974899))) (node (node (node (lf 13221568645) (lf 3260681) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 1117019160485757030) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867162) (lf 891797393312776218) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 6641602571436743295004) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745223) (lf 1103509461182251016) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307497435301) (lf 909834881834975288) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230218758660702340) (lf 3539285) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 8486340042399976734772) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 819738704125280280) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 102262098362426) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364884) (lf 7453232280287582666764) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2040053))) (node (node (node (lf 40133852209157) (lf 3178773) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 1053958868151566420) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393756520478) (lf 747687701855387684) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 11879456909) (lf 3211577) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 954848890426392604) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829174317131) (lf 134703462531104) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643271) (lf 130849266401336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 118209782145171) (lf 3277151) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 963869283820683316) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966972619) (lf 1071931485487300616) (lf 14966972619) (lf 14966972619)) (lf 15906480301)) (node (node (lf 103914386186381) (lf 94565516541963) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 981890278326222912) (lf 12953559227) (lf 12953559227)) (node (lf 135804653068487) (lf 7674737324360576057356) (lf 135804653068487) (lf 135804653068487)) (lf 2023639)))) (node (node (node (node (lf 286739) (lf 1810621) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 7516782603) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 963886874261880904) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287332425) (lf 8560181044298291658772) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95118293082253) (lf 3473693) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 8486367048604578218008) (lf 11879637129) (lf 11879637129)) (node (lf 1026937276964839556) (lf 1117012562409291866) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 12986944728738332016672) (lf 882796790993584166) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8633913990591875072044) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 134705073340472) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 1044949469739286608) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 48930482233365) (lf 3391851) (lf 48930482233365) (lf 48930482233365)) (node (lf 93696104730989123407855654) (lf 864791191529979958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027440272) (lf 666609714423037964) (lf 14027440272) (lf 14027440272)) (lf 7584211049))) (node (node (node (lf 1409359877) (lf 794689) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 125351037239307) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228145) (lf 136347495694408) (lf 35738356228145) (lf 35738356228145)) (node (lf 1558297154224275530) (lf 8560226081394077073430) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 647179) (lf 3309863) (lf 647179) (lf 647179)) (node (lf 90067113590792198824411146) (lf 9150539907251877609496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963883583311200390) (lf 1103458883646619656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139018789) (lf 1044928579018096682) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 99516339658901) (lf 3490125) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 1116987273641721900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323589) (lf 5460866824533992112136) (lf 130306155323589) (lf 130306155323589)) (lf 136904835916005)) (node (node (lf 32437539397651) (lf 3473779) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 1116992771199860790) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (lf 1666396739890462770))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 136347495825419) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 8560226083593100328986) (lf 14832853205) (lf 14832853205))) (node (node (lf 1187857) (lf 3309873) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8486322014807327686684) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 1103489670241091596) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074083391570215076) (lf 108857557303352) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 47832447000599) (lf 3490135) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 864790090944610356) (lf 12282405043) (lf 12282405043)) (node (lf 7449747535) (lf 693629113164054536) (lf 7449747535) (lf 7449747535)) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 83569326358535) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 963875879145504832) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 765688908372852748) (lf 1761367) (lf 1761367)) (lf 2023543))) (node (node (node (lf 9740205143286557491204) (lf 3326229) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 7896017195049270280216) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1035944470044786772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 792723700276658212) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14027202705) (lf 3359035) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 981870487116922908) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1103489671851704356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777063) (lf 1044939574134636606) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387139475112755220) (lf 98963563479092) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16040845519) (lf 8560172030501967134728) (lf 16040845519) (lf 16040845519)) (lf 62129856929871)) (node (node (lf 990895282651873420) (lf 864791188308672523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 9150566950839874437184) (lf 12953559221) (lf 12953559221)) (node (lf 1108007568553951430) (lf 8191291194421656813580) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577650871)))) (node (node (node (node (lf 1204357) (lf 16577716415) (lf 1204357) (lf 1204357)) (node (lf 53330676293663) (lf 1117004865827602443) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691372703) (lf 1053958868151468104) (lf 106115691372703) (lf 106115691372703)) (node (lf 48933972287513) (lf 1044916484390453268) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 112710479093893) (lf 3211553) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637815461) (lf 954846689523990552) (lf 15637815461) (lf 15637815461)) (node (lf 56630687899719) (lf 1117019159478976608) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 91265371144230) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801155093) (lf 3260743) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 954857684640268332) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 1103496271069052996) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 1044957166320730200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 48930482233353) (lf 3539307) (lf 48930482233353) (lf 48930482233353)) (node (lf 100617327796375) (lf 1035927976699035702) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 7584210993))) (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 9060614240) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 1117018059967332424) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610379350219) (lf 84668301180954) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1053925882802733080) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466157489704943750) (lf 1103475376321282056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 936842186887659562) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 117110136316053) (lf 3260753) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 819754093060210740) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 5534689829625983565832) (lf 121509793800333) (lf 121509793800333)) (lf 136355080093924)) (node (node (lf 85232590957989897410068490) (lf 3375481) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953542169) (lf 864793390553235514) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972254741) (lf 76969572302860) (lf 48933972254741) (lf 48933972254741)) (lf 2007219))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 7822122132363240767512) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 8043744303011894837332) (lf 14161600707) (lf 14161600707)) (node (lf 14832803997) (lf 5906038816) (lf 14832803997) (lf 14832803997))) (node (node (lf 5435957261) (lf 3424565) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458380) (lf 864776896805077020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729259970569) (lf 134700106973204) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 111056580591672) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 84023517546408279848181766) (lf 3342681) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 98962489540660) (lf 12550856883) (lf 12550856883)) (node (lf 6375989319) (lf 1044909887320227848) (lf 6375989319) (lf 6375989319)) (lf 1071986469458493610)) (node (node (lf 18143888236557) (lf 819740897712504839) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 7896161332227578953792) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470535) (lf 792710506137124876) (lf 52232641470535) (lf 52232641470535)) (lf 7986798679))) (node (node (node (lf 684626317392527492) (lf 3277079) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144912193109417990) (lf 810731503327019032) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 9150566962934502342742) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070879) (lf 891802892078989348) (lf 14967070879) (lf 14967070879))) (node (node (lf 1812111379) (lf 3506491) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 1116978477548699676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 134701314932774) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526599) (lf 936856480538820676) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 18143619768341) (lf 3457381) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098981675319574676) (lf 9150620987438333214772) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53331750395977) (lf 8560199052099731406856) (lf 53331750395977) (lf 53331750395977)) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 102262098051083) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 1116998268757999680) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568553853078) (lf 675621310113693716) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8120901689))))) (node (node (node (node (node (lf 155653) (lf 136905708437736) (lf 155653) (lf 155653)) (node (lf 6375596059) (lf 1116998268757737483) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 1053947873438023744) (lf 35738356244511) (lf 35738356244511)) (node (lf 48934106603545) (lf 693635712381304852) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1155085) (lf 3195163) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 9150404799263056248856) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 9150611998930776129622) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 1044925280483475492) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 12013707411) (lf 3309887) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 819749696624312364) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 1103489672254357546) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143297191) (lf 999907975236354118) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 31338296188951) (lf 3424615) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 837769593765707830) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901283135817486237712) (lf 5534689831825006821388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 131407411994831))) (node (node (node (lf 1597575) (lf 15973728446) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 1117009263874179083) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911309471) (lf 1053959967663112264) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526426767385) (lf 1044917583901622294) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 918828892453732493) (lf 3195173) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127554490237064) (lf 1116976278525247512) (lf 127554490237064) (lf 127554490237064)) (node (lf 98531217821732469624815622) (lf 9150621013826612281444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772475619) (lf 936839987864404006) (lf 15772475619) (lf 15772475619))) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 954857686519414828) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 134703462678598) (lf 114912724082885) (lf 114912724082885)) (lf 62129454227529)) (node (node (lf 84122707067016) (lf 3309935) (lf 84122707067016) (lf 84122707067016)) (node (lf 855784546461073558) (lf 954863184077553718) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (lf 13577312605488242360368))) (node (node (node (lf 9463472261) (lf 3178761) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 125351842578443) (lf 15235113123) (lf 15235113123)) (node (lf 12953567408) (lf 1117021358502264904) (lf 12953567408) (lf 12953567408)) (node (lf 122610245001371) (lf 765696602806763546) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1695889) (lf 3457325) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 1053925883205468184) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933703852103) (lf 1103492968507588616) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132933) (lf 1044931877553242160) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 8486322028001467220020) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 8559955857719852957704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1630363545429098538)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 11511308765289750364184) (lf 963872582355566650) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 117112149942421) (lf 738667310608580620) (lf 117112149942421) (lf 117112149942421)) (lf 1859763))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 7822194189957278826520) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 981901274516242516) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 114355115524128) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5436088337) (lf 3408183) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 918820092333621276) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877828) (lf 1103489671180615706) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798918) (lf 1071971067906097208) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118208171548823) (lf 3539291) (lf 118208171548823) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 9150539922645040398388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966989007) (lf 936823494652919816) (lf 14966989007) (lf 14966989007)) (lf 15906726061)) (node (node (lf 1279038238836817932) (lf 864785690750451719) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844155546) (lf 963875879816708160) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122609976631495) (lf 76971719983116) (lf 122609976631495) (lf 122609976631495)) (lf 16712130775)))) (node (node (node (node (lf 155659) (lf 2007229) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 6443040775) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935570974) (lf 112156629106760) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 66526426882121) (lf 936830091722686484) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 80999653353768227677749252) (lf 3326235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 9150422813661565763608) (lf 11879637157) (lf 11879637157)) (node (lf 1026932878448541828) (lf 119854284406874) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 792724797640802342) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14161207443) (lf 3195205) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173398221003) (lf 134703462531128) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8781695141208057757862) (lf 8560226109981379395658) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 48932092846103) (lf 3309929) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638307680295) (lf 7896071254737473241142) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791199888) (lf 6124985642184786214924) (lf 114912791199888) (lf 114912791199888)) (lf 16040911055))) (node (node (node (lf 873787397950718084) (lf 991297) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 1053962166686400523) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 126450683084872) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 82469278122006) (lf 1794139) (lf 1794139))) (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 954846690329395224) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486173379) (lf 9150639029324633423974) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442787) (lf 792726998811541546) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108525670547) (lf 3391821) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 9150548925446248644652) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 134705073340504) (lf 130305886871749) (lf 130305886871749)) (lf 13282196222757368004680)) (node (node (lf 10268868744) (lf 3359091) (lf 10268868744) (lf 10268868744)) (node (lf 1107989974220062870) (lf 981884781841825846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14430134467) (lf 6272586616372495335436) (lf 14430134467) (lf 14430134467)) (lf 811091))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 128650377510923) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253801626) (lf 936833390257569818) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 7822194192156302082076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933166964745) (lf 1103512759717183496) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229124) (lf 936856480001851448) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 837768494254080052) (lf 3691421747) (lf 3691421747)) (node (lf 5436465227) (lf 675614716802023432) (lf 5436465227) (lf 5436465227)) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 864774695634010119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115755) (lf 1116994970223116346) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098995421161226388) (lf 765688906225369100) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2007269))) (node (node (node (lf 9739988966106397196292) (lf 3195157) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 6715425574329711493144) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 116555749523540) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756454942) (lf 7453250307880231714852) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 14026940557) (lf 3227961) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829040083011) (lf 16442392608) (lf 58829040083011) (lf 58829040083011)) (node (lf 128108608643239) (lf 1071984262045827128) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387139475112869924) (lf 9150548929844295155764) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714443) (lf 7305793433487435923464) (lf 16040714443) (lf 16040714443)) (lf 1067481769849749676)) (node (node (lf 846763051944411276) (lf 1116987273641295883) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107381) (lf 8412697187890150195264) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 909804096448970764) (lf 122609976533143) (lf 122609976533143)) (lf 2023607)))) (node (node (node (node (lf 548883) (lf 134156258083004) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 954875276826345483) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 981901273039798344) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526963769429) (lf 7674755343157132083220) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 112710479126669) (lf 3490077) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815463) (lf 864774698855563288) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 125351842578528) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 891803990382542886) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 837764096207568940) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 134705744511032) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 1071971067906162768) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3441003) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 9150449851752004452406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027423888) (lf 7010429357724455305228) (lf 14027423888) (lf 14027423888)) (lf 62129856913489))) (node (node (node (lf 2483101701) (lf 3162371) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 126450683084811) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228129) (lf 1035953265466703944) (lf 35738356228129) (lf 35738356228129)) (node (lf 1558297154224275482) (lf 1044917583902081046) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 385031) (lf 3326247) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 963853889584152600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035941177349128326) (lf 1103464381204840456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727339076) (lf 909820589123387434) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126800) (lf 8486529189186280128556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724033677) (lf 5682227753418909384712) (lf 114912724033677) (lf 114912724033677)) (lf 15638257893)) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558553) (lf 1026920778115612726) (lf 35737953558553) (lf 35737953558553)) (node (lf 8043744303020015894674) (lf 693631314334793740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023669))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 6346382606463792283672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 9150621000632472748108) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 1044919782925336602) (lf 14832853197) (lf 14832853197))) (node (node (lf 1140957193) (lf 3326257) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 819740901605031964) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1103490769752735756) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1044943972181000248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84022336846697872777953286) (lf 3178841) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 8486367063997741006900) (lf 12550840499) (lf 12550840499)) (node (lf 5302214727) (lf 8559982879317617229832) (lf 5302214727) (lf 5302214727)) (lf 129207851638955)) (node (node (lf 981886983952621714) (lf 83569326358539) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414162721943142426) (lf 981890277923422272) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232775721031) (lf 8191120057635816423436) (lf 52232775721031) (lf 52232775721031)) (lf 8121147495))) (node (node (node (lf 9740205143287027277830) (lf 3162391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 810731502253277208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 936838887815708708) (lf 14967070935) (lf 14967070935))) (node (node (lf 936845489248239752) (lf 3391803) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6936768500368374268044) (lf 981870488190664732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385855918090) (lf 1103490771363348516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805324288199) (lf 7674737355146901635140) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7896026205551489900678) (lf 3375461) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995749) (lf 1116991671688233012) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 7674737322161552801800) (lf 1712209) (lf 1712209)) (lf 61030076833871)) (node (node (lf 990895282651824268) (lf 1035927978913873974) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559213) (lf 1026926274868412480) (lf 12953559213) (lf 12953559213)) (node (lf 999917328870719638) (lf 1044912086343942156) (lf 999917328870719638) (lf 999917328870719638)) (lf 2039929)))) (node (node (node (node (lf 1335429) (lf 16040845503) (lf 1335429) (lf 1335429)) (node (lf 35736342732825) (lf 116554675683339) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 116555749425224) (lf 12953575607) (lf 12953575607)) (node (lf 66526426865689) (lf 82467130441750) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 112711552966797) (lf 3244321) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637717129) (lf 963853888912949272) (lf 15637717129) (lf 15637717129)) (node (lf 56630687883331) (lf 128650377511008) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 999890383050047526) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 3293511) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 94564443029548) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104516) (lf 134703328460868) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 66528037642343)) (node (node (lf 48932092911641) (lf 3162479) (lf 48932092911641) (lf 48932092911641)) (node (lf 105015642742935) (lf 100063074910262) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619411) (lf 7674512144379207122956) (lf 6107619411) (lf 6107619411)) (lf 62129856716849))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 7516979211) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 1053968763756265544) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610379350171) (lf 1044919782924877850) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81605370723245044590002182) (lf 3309867) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 83570400690200) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453701) (lf 134699301666824) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 8560226092389193351210) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516339626117) (lf 3293521) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 7822239241346715402292) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 5682263782215928414216) (lf 130305886822541) (lf 130305886822541)) (lf 1925227)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023605) (lf 1116994970222919738) (lf 66524816023605) (lf 66524816023605)) (node (lf 1531272257522516036) (lf 76971719786508) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023651))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 8412417942723020161048) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 963886874932985940) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 127550328602656) (lf 14832738461) (lf 14832738461))) (node (node (lf 2214731785) (lf 3473717) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 864776897878818844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333810761) (lf 1103489670777962516) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 1044946171204288568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84023517546408279781031942) (lf 3359067) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 1035926877187407924) (lf 12282388643) (lf 12282388643)) (node (lf 7449731143) (lf 738665111585325064) (lf 7449731143) (lf 7449731143)) (lf 1062978719843958954)) (node (node (lf 15944730714125) (lf 837755296490422279) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 8043735284817523802176) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907527) (lf 882782497342423052) (lf 65427317907527) (lf 65427317907527)) (lf 7986798647))) (node (node (node (lf 106507) (lf 3293463) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 9150395792063801491480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 1035945568885276758) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038159) (lf 8560181053094384680996) (lf 14967038159) (lf 14967038159))) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 1116978477548830748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 1103489671985922086) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 8560226106682844512324) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 13745439023113) (lf 3506533) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 1053941276368257076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62127843418185) (lf 936823495189987336) (lf 62127843418185) (lf 62127843418185)) (lf 13503521126143666798638)) (node (node (lf 4228128799) (lf 1116994970222805003) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 1026926275673751616) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 675621311724306452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66527500640313))))) (node (node (node (node (node (lf 286725) (lf 16712106216) (lf 286725) (lf 286725)) (node (lf 4228112407) (lf 112155286896647) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 9150639008433912496192) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287348809) (lf 81367618813972) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 42333143965709) (lf 3244315) (lf 42333143965709) (lf 42333143965709)) (node (lf 15503646887) (lf 7084387477402337886232) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 9150621006130030886998) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338129) (lf 1071946878650351652) (lf 6510338129) (lf 6510338129))) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 1103490771766001706) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805189808295) (lf 1044943972181147718) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 48930482233367) (lf 3457383) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638441930775) (lf 9150422830154240180278) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553901350691461298487312) (lf 5682263784414951669772) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 131407411994799))) (node (node (node (lf 1335443) (lf 135255903944894) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325111) (lf 1117010363385823304) (lf 12819325111) (lf 12819325111)) (node (lf 103971162662587912732344344) (lf 747680005273993238) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 918828892453707908) (lf 3227941) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127555161342088) (lf 918817893310365720) (lf 127555161342088) (lf 127555161342088)) (node (lf 98531217821735768226848774) (lf 1053967664647323748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 8560226090190170095654) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 1103509465343000646) (lf 130306155323595) (lf 130306155323595)) (lf 66527500738633)) (node (node (lf 10268885140) (lf 3342703) (lf 10268885140) (lf 10268885140)) (node (lf 1107989974220161190) (lf 9150539923744552026166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (lf 974947))) (node (node (node (lf 10000343173) (lf 3211529) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953551024) (lf 136347495825480) (lf 12953551024) (lf 12953551024)) (node (lf 120410684874907) (lf 7453250302382673575962) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1302663) (lf 3506477) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 9150638986443679940632) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729796874311) (lf 1103496267042521096) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132901) (lf 936853181466918968) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460881) (lf 819754095744565300) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 675614713043927048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1630363545428901930)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511308769138242404376) (lf 9150548933142830039098) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 121510330671253) (lf 6272640659568023879692) (lf 121510330671253) (lf 121510330671253)) (lf 1728691))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 7895981166252251250712) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150531) (lf 9150566961834990714964) (lf 55530505150531) (lf 55530505150531)) (node (lf 12913153249393756520526) (lf 1044949469739221024) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 5436219409) (lf 3424567) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577771) (lf 7896161312436369653788) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 16442130464) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 122052099637304) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118209782161559) (lf 3162463) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 16040730831) (lf 74772696727560) (lf 16040730831) (lf 16040730831)) (lf 15906676941)) (node (node (lf 1279039888305586188) (lf 94562832187403) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846779546229620890) (lf 963875880890449984) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122609976631447) (lf 1044912086343680012) (lf 122609976631447) (lf 122609976631447)) (lf 16712130743)))) (node (node (node (node (lf 286731) (lf 1941725) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 6443040779) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893935505438) (lf 112157702848584) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 48934106505241) (lf 81369766494228) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 864774696171208728) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276495052932) (lf 1117012562409160794) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6510288929) (lf 8781442903887011250214) (lf 6510288929) (lf 6510288929))) (node (node (lf 12013756563) (lf 3227973) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 837764095133827116) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173263995074) (lf 134704133701688) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076843046387410583718) (lf 8781587038866296668234) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 18143619751945) (lf 3342697) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 864791190456238134) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912791199888) (lf 6272559594774731063308) (lf 114912791199888) (lf 114912791199888)) (lf 16040911023))) (node (node (node (lf 1089541) (lf 925793) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 119854284357643) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 128649974775880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909840411) (lf 1044917583901818902) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 8634031073187070640152) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044291) (lf 1117019159479058534) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 936842186350592042) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 117110136283283) (lf 3440973) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 1035922479141093420) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 134705744511064) (lf 112713566560397) (lf 112713566560397)) (lf 13282196226605860044872)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 1026920777310273590) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 693631312187310092) (lf 14430134419) (lf 14430134419)) (lf 811059))) (node (node (node (lf 11074117765) (lf 3326217) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1117021358502264843) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 112157703012428) (lf 5033746499) (lf 5033746499)) (node (lf 990912328639266970) (lf 84668301377562) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 810733702350274588) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1103463281961631756) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041039229092) (lf 107758045659192) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 5436465223) (lf 8559964864919107715080) (lf 5436465223) (lf 5436465223)) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 864774695634010123) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 1116994970223247418) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 7010528436916257636364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007253))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1117009263874277460) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 765702102512386084) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 11879456905) (lf 3277113) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 963856088607408156) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 134705073340448) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726957799) (lf 8560181067388035842110) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 6715326495144419672198) (lf 3342687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387139475112869908) (lf 8634058110177997701172) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14966972615) (lf 7674728314962298044424) (lf 14966972615) (lf 14966972615)) (lf 1957999)) (node (node (lf 990878240020267148) (lf 98963563118603) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107373) (lf 8486484164185122619456) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068439) (lf 8191264172823892541452) (lf 135804653068439) (lf 135804653068439)) (lf 16577781975)))) (node (node (node (node (lf 548899) (lf 16577847519) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 981896874993221643) (lf 14966841503) (lf 14966841503)) (node (lf 12953575611) (lf 116554675683400) (lf 12953575611) (lf 12953575611)) (node (lf 53332287332377) (lf 936830092259754004) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552868493) (lf 3522845) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637733513) (lf 9150449835259330035736) (lf 15637733513) (lf 15637733513)) (node (lf 47834058006599) (lf 1117018059967332448) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913040483) (lf 909818389160460326) (lf 6913040483) (lf 6913040483))) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 1103490773510832196) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 8560289163674697580624) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 48929945329673) (lf 3457387) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 100062001168438) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 62129856913457))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 128649974775819) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 1053967664244621384) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224209946) (lf 738675003700281370) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 8634040080386325397528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035945575395639430) (lf 1103472077786349576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603338648727339044) (lf 8191264189316566958122) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 99516071190661) (lf 3211601) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 1116987273641852972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510062301325) (lf 630578716770140168) (lf 121510062301325) (lf 121510062301325)) (lf 16712016103)) (node (node (lf 85231410240267290920763402) (lf 3539315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023607) (lf 9150620988537844842550) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 8559982881516640485388) (lf 1744981) (lf 1744981)) (lf 2007267))) (node (node (node (lf 13221798021) (lf 3260685) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 7084252369413516525592) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 9150639015030982262860) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 91263223513120) (lf 14832853149) (lf 14832853149))) (node (node (lf 2214731789) (lf 3375413) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 837755300114546716) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 1103496267310956556) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 1071965570347876408) (lf 1892455) (lf 1892455))) (node (node (lf 84023517438318590189256710) (lf 3211609) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 864790092018352180) (lf 12148170915) (lf 12148170915)) (node (lf 6375989323) (lf 74770549047304) (lf 6375989323) (lf 6375989323)) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 1116976279532273688) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 105559559307328) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775720983) (lf 7453277316283856453644) (lf 52232775720983) (lf 52232775720983)) (lf 8121147479))) (node (node (node (lf 10268778629) (lf 3211543) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 8412526029114077249560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 9150639019429028773972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099679) (lf 90165859516452) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 9150566931048665137180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291233317385788735498) (lf 1103496268921569316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288167) (lf 891820484265033796) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7896026205551422750854) (lf 3391845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1026919678603984948) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 891787498916200456) (lf 53331750412361) (lf 53331750412361)) (lf 13503521126143666995278)) (node (node (lf 1302559) (lf 100063074762763) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1035933474257371200) (lf 12953559197) (lf 12953559197)) (node (lf 1108007568553951382) (lf 1071933684510818316) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121032793)))) (node (node (node (node (lf 1597573) (lf 16510730462) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 1053958868151468043) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 1117009263874179144) (lf 12953575599) (lf 12953575599)) (node (lf 66526963769417) (lf 936831191234117654) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 774704907479523460) (lf 3277089) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637815433) (lf 83569326751768) (lf 15637815433) (lf 15637815433)) (node (lf 56630687948871) (lf 1117021358502264928) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 1044926379994841126) (lf 15772459235) (lf 15772459235))) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 94565516771372) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920104460) (lf 1103509465208782916) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129454243913)) (node (node (lf 48932092846089) (lf 3244399) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505322663) (lf 1116992771199664182) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586627) (lf 666609716570521612) (lf 6107586627) (lf 6107586627)) (lf 7584161873))) (node (node (node (lf 2483200005) (lf 3260675) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 136347495694343) (lf 12013854883) (lf 12013854883)) (node (lf 106115624304816) (lf 126451354222664) (lf 106115624304816) (lf 106115624304816)) (node (lf 121510733373595) (lf 6272631660065350516762) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1187975) (lf 3326251) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 1116976278525444120) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 1044928579018358826) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 117108525670533) (lf 3342673) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460911) (lf 7896026217641687826484) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 666607513789169672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 61030076604459)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119897) (lf 918836586081779770) (lf 66524279119897) (lf 66524279119897)) (node (lf 1531272257522515988) (lf 7231862344203410636812) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023635))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 702645112269930520) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 8634040113371674230868) (lf 14161633475) (lf 14161633475)) (node (lf 995415378645057692) (lf 936857579513495584) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 3288473609) (lf 3506485) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 9150449837458353291292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852041) (lf 134700241190934) (lf 48933703852041) (lf 48933703852041)) (node (lf 56631493189671) (lf 114355115524152) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 100615582834835) (lf 3440987) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 98963563282484) (lf 12282388627) (lf 12282388627)) (node (lf 7449862223) (lf 747672308692598792) (lf 7449862223) (lf 7449862223)) (lf 1071985919098699946)) (node (node (lf 18143888187405) (lf 864776894657298439) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 954868680561950784) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 891789696731381772) (lf 52232641372183) (lf 52232641372183)) (lf 7986667575))) (node (node (node (lf 221195) (lf 3326231) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 7084369463003828371480) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 1053959967663194198) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967038111) (lf 909817290588504100) (lf 14967038111) (lf 14967038111))) (node (node (lf 82814444134824463330082835) (lf 3162431) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488437388) (lf 7822230229749414133804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 1103490771497566246) (lf 129206375243971) (lf 129206375243971)) (node (lf 127008828350631) (lf 1044942872669519940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 31337759301653) (lf 3539301) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857884217955877012) (lf 9150639001836842729524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 8560226073697495678984) (lf 62128917192781) (lf 62128917192781)) (lf 13503521126143398363182)) (node (node (lf 6375612447) (lf 105559559241735) (lf 6375612447) (lf 6375612447)) (node (lf 7084401006900703232156) (lf 9150611986836148224064) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332287348821) (lf 7674521155976508391444) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543862660726840))))) (node (node (node (node (node (lf 548869) (lf 2007277) (lf 548869) (lf 548869)) (node (lf 6375596055) (lf 112155286896651) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 1116998268758130752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769431) (lf 81369766297620) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 42333143932933) (lf 3277083) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875298467) (lf 7896044216647034552344) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276964839618) (lf 9150639020528540401750) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332689952801) (lf 765703199876530214) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8633895976193365557292) (lf 7449485359) (lf 7449485359)) (node (lf 981897982156300482) (lf 1103509463463952426) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870068535266394310) (lf 8560289158177139441734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 31337759301641) (lf 3178857) (lf 31337759301641) (lf 31337759301641)) (node (lf 65425170178103) (lf 864791188845625398) (lf 65425170178103) (lf 65425170178103)) (node (lf 101553901350691461298454544) (lf 666609712812425228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040943823))) (node (node (node (lf 1597587) (lf 991345) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820304) (lf 1117010363385823243) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325087) (lf 119853210615880) (lf 12819325087) (lf 12819325087)) (node (lf 103972048137830297584074776) (lf 765694403783507990) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 139275) (lf 3309861) (lf 139275) (lf 139275)) (node (lf 127555161325704) (lf 918817894384107544) (lf 127555161325704) (lf 127555161325704)) (node (lf 98531217821735768159698950) (lf 9150639028225121796196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1044926379995103270) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 963864884700430380) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 134704133767248) (lf 114912724082829) (lf 114912724082829)) (lf 66528037642313)) (node (node (lf 84122707067016) (lf 3408241) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107989974220161174) (lf 8486466144289054965814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (lf 974931))) (node (node (node (lf 11074084997) (lf 3227913) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 126451354222603) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 999920078253867210) (lf 765696604954247194) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1695879) (lf 3522861) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 1116976278525575192) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535120453641) (lf 134699301928968) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 891820483057057848) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7822230220957885309074) (lf 3490133) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544912) (lf 9150404814656219037748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 675614714654539784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1630361895557480490)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308769138242387992) (lf 981886980865081402) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1098999269653364932) (lf 747674507715854348) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1108019663920054450))) (node (node (node (lf 1122313) (lf 3522835) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 774702705234247704) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 1035944469373648980) (lf 46734412161093) (lf 46734412161093)) (node (lf 105784551419033653416149022) (lf 127550328864800) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9731940489) (lf 3178809) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059301) (lf 954848889352650780) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 134703328296992) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 127550328864824) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 118208171532435) (lf 3211615) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579237) (lf 8486466143189543338036) (lf 31339638579237) (lf 31339638579237)) (node (lf 13893198023) (lf 1044909887320424456) (lf 13893198023) (lf 13893198023)) (lf 15906676909)) (node (node (lf 86322065875085) (lf 94564442800139) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 9150548936441364922432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211661586583) (lf 7453340366678639755276) (lf 118211661586583) (lf 118211661586583)) (lf 2023655)))) (node (node (node (node (lf 548875) (lf 1941693) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 128649974579211) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893667069982) (lf 1117004865827602504) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882073) (lf 891794095985967124) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 81000834017446539126980612) (lf 3440925) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637733541) (lf 7896071238244798824472) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172895966150788) (lf 9150639022727563657306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510223393) (lf 855775192826708006) (lf 6510223393) (lf 6510223393))) (node (node (lf 14161240211) (lf 3260741) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8486340038001930223660) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173398212802) (lf 16442392632) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 999913472794493008) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31338296188949) (lf 3359083) (lf 31338296188949) (lf 31338296188949)) (node (lf 65425170161703) (lf 8486367065097252634678) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912791199888) (lf 6493920523659648335884) (lf 114912791199888) (lf 114912791199888)) (lf 1076488969238724782))) (node (node (node (lf 872488965) (lf 925761) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 7516979272) (lf 1581121) (lf 1581121)) (node (lf 50033349713947) (lf 936831191771381782) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 385035) (lf 3260711) (lf 385035) (lf 385035)) (node (lf 58827831861283) (lf 954846691403137048) (lf 58827831861283) (lf 58827831861283)) (node (lf 127008023109831) (lf 1117021358502314090) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 93464394399786) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 3457357) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695672337) (lf 94565516967980) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 1103512766159634536) (lf 130305886871693) (lf 130305886871693)) (lf 13282196226605860028488)) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772813337) (lf 100063075106870) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (lf 679987))) (node (node (node (lf 13221601413) (lf 3178765) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 136348502524016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 1117004865827766348) (lf 13356277955) (lf 13356277955)) (node (lf 999919527894007962) (lf 936833390794637338) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 927837191354318982) (lf 3260721) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 9150395794262824747036) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 134699570102284) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003056068993060733092) (lf 936857579513495608) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 7896071253637961613364) (lf 3959873587) (lf 3959873587)) (node (lf 6376005711) (lf 693629111553441800) (lf 6376005711) (lf 6376005711)) (lf 131407411962027)) (node (node (lf 981886983952629915) (lf 83571943997464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414164371814629418) (lf 954868679756546112) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1098999269653250196) (lf 7453250294686092181516) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2007221))) (node (node (node (lf 9740205138888510980100) (lf 3277077) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 55530505150469) (lf 9150611997831264501844) (lf 55530505150469) (lf 55530505150469)) (node (lf 12913148743045081579550) (lf 8191120070829955956772) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 14026940553) (lf 3309881) (lf 14026940553) (lf 14026940553)) (node (lf 130304007577741) (lf 9150548916650155622428) (lf 130304007577741) (lf 130304007577741)) (node (lf 99739700883462732043010058) (lf 134701180715044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 8560226103384309628990) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387137825643986964) (lf 1035926877187604532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040714439) (lf 882780299661443080) (lf 16040714439) (lf 16040714439)) (lf 62129856929895)) (node (node (lf 990895282651873428) (lf 1116991671687872523) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107357) (lf 981890279399964736) (lf 12685107357) (lf 12685107357)) (node (lf 135804116066455) (lf 936825694213242892) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577847487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 112157702848523) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372719) (lf 1026937269984591944) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426865737) (lf 8560226080294565445652) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 95118293049477) (lf 3178785) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 918817891968155672) (lf 11879620745) (lf 11879620745)) (node (lf 56630151028807) (lf 126451354222688) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 936839987327336486) (lf 7181475939) (lf 7181475939))) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 864785693971841068) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 1103492972534120516) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 8781695128555888640080) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 31338296188937) (lf 3506539) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015642841239) (lf 1026920777310076982) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 7584211025))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 7516979207) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 125351842578504) (lf 4362592289) (lf 4362592289)) (node (lf 1558295504352788506) (lf 84666153697306) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 9150548914451132366872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035945575865442438) (lf 1103473177297993736) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603336999258325028) (lf 8560199070791429079082) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 117108257235077) (lf 3244369) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333661712) (lf 7084369478396991160372) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306155323533) (lf 8559919828922833928200) (lf 130306155323533) (lf 130306155323533)) (lf 16712016101)) (node (node (lf 85232590831888008332066826) (lf 3252619) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136281) (lf 1116992771199991862) (lf 66524279136281) (lf 66524279136281)) (node (lf 48933972369477) (lf 8781343810401557757964) (lf 48933972369477) (lf 48933972369477)) (lf 2007251))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 702645109585575960) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 1117004865827897420) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 114354578456608) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288473613) (lf 3391797) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458404) (lf 8043645193033766928412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166948361) (lf 1103509461450686476) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 936859778536783928) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84023517546404981246148614) (lf 3227993) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 9150449850652492824628) (lf 12148170899) (lf 12148170899)) (node (lf 7449731147) (lf 74772696530952) (lf 7449731147) (lf 7449731147)) (lf 1071986469458690218)) (node (node (lf 18143888236565) (lf 1116976278524854283) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 1116998268757803072) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (lf 8121147447))) (node (node (node (lf 10268844169) (lf 3227927) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 8486313005409049673752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943860034904068) (lf 1117009263874408532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967070927) (lf 1044925280483213348) (lf 14967070927) (lf 14967070927))) (node (node (lf 1543675923) (lf 3473723) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 85769423945756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 1103509463061299236) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608413863) (lf 8560181070686570725444) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574692) (lf 1035926877858742324) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62128917192783) (lf 8560181037701221892104) (lf 62128917192783) (lf 62128917192783)) (lf 13503521126143666995246)) (node (node (lf 2214846491) (lf 1116992771199516683) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 105560633245760) (lf 12685058221) (lf 12685058221)) (node (lf 1108003719927611542) (lf 5682272796012252938260) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121032761)))) (node (node (node (node (lf 1204359) (lf 16510730430) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 116555749425163) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 981902372551442504) (lf 12953575583) (lf 12953575583)) (node (lf 53332287234073) (lf 82469277925398) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 918820095555379332) (lf 3293473) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768164659336) (lf 1053925882802536472) (lf 96768164659336) (lf 96768164659336)) (node (lf 98530627489893313900199942) (lf 136347495825504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 1071947978161717286) (lf 15369789635) (lf 15369789635))) (node (node (lf 83418980732527781374738436) (lf 3408201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 1116987273641525292) (lf 12819226795) (lf 12819226795)) (node (lf 1495237412451287052) (lf 1103512763743715396) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 66527500755017)) (node (node (lf 84628054252200188107210772) (lf 3260783) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135802505322647) (lf 918834387058524214) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586579) (lf 8191020978444014092300) (lf 6107586579) (lf 6107586579)) (lf 62129454063665))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 136348502524000) (lf 15235080355) (lf 15235080355)) (node (lf 12953567420) (lf 1117019159478976584) (lf 12953567420) (lf 12953567420)) (node (lf 122610245066955) (lf 7453223280784909303834) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1302673) (lf 3375405) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 9150611964845915668504) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259987013) (lf 1103489669972656136) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 936845484885475376) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 819754094670823476) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 666607515399782408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 58830516477995)) (node (node (lf 102814874558611) (lf 3539321) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 954865383100809274) (lf 66524816023577) (lf 66524816023577)) (node (lf 1531270608053633044) (lf 7453223273088327909388) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023603))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 9150287705672744402968) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 963886876006727764) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 108857557303328) (lf 1826911) (lf 1826911))) (node (node (lf 5435957257) (lf 3522869) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 954848888547246108) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 1103509462121775126) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 999913472794427448) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118207768879251) (lf 3473755) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 954862083492184116) (lf 12550824099) (lf 12550824099)) (node (lf 14027448523) (lf 882780298319167496) (lf 14027448523) (lf 14027448523)) (lf 15906726117)) (node (node (lf 1279039888305635348) (lf 85769423388683) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221098) (lf 954868681635692608) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103367511432038939215151174) (lf 909804095509299212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2040055))) (node (node (node (lf 352267) (lf 3408153) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 819738701508034584) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 117655261151318) (lf 125908377247941) (lf 125908377247941)) (node (lf 1004422578034032798) (lf 936838888352776228) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10134659219) (lf 3244351) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 810742498443296812) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1103509463195516966) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941383) (lf 936857580050448454) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 48929945346069) (lf 3359079) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098981675319459988) (lf 1116991671688364084) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 62128917192777) (lf 1044909887320686600) (lf 62128917192777) (lf 62128917192777)) (lf 13503516619794991923246)) (node (node (lf 2080595991) (lf 105560632983559) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1035933474928508992) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 693635708623208468) (lf 48934106603593) (lf 48934106603593)) (lf 136905708437736))))))
set_option maxRecDepth 524288 in
private def p39992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d602b90b3800e01ba858c38d201d42be1c6905ca15b00bc047509d81ba154c84e50a98a96015c22690a8a157015c854c4c70941429e499858290cb219405d50a58176216c4e0884300dd428e02b818102a9428639e84f49eb31a1c7ac509f908e24da84ec4cd1077015c41d509b859e0cc283cc18120f1426642d80ba9fe33fc419a4ffd9ffa09d24d6c9c5135a1ec2839c08b20e622c2847c057211d425e1e68406a12b211c46650939fde01ca848c05700e5423e019806aa11b060406d8303201d422e4188224a11310d419a50878d0e161a807c057208a25ac458827300220014807504580ae212c43d9044a06f40dc13c490193422402808c0bb202208a280ec0170176407441b48bb92d622ea486c9b712192476482891ca10b25ac4444fdd9fba41aa454c8a90175217642e80baa03f0f3405d901f03693d6605d85871eb2216a841d0610445420602b80d3011601b483fc84710a50ac61e682b0a0fb166c3308632a0f701fc15848f3938a23ca83cc05701b607e4111815320ef40ec44d48b9934222e283ac8bb20e725ac42b505581d20bb482a483f907e24f2431c863017525064e28940a0e30d341b6506f869a0f4245ac8b51f120cc2836c9b7115a3fe2835c34d06d521ae43589c3108941a62b280ce9083039c4204feb817e3faa833c0bb203a22da832c9c11169418e4db88aca0c3226c423c9b7108d415e02d9056a0bf0604111505d80b202ec81c815aa0b7039405d48f1938e23c282cc8b720820cca82bc03100d521464e188509fe73fcc19950038d6a1ec48018972a0ab013404e5053938622da81bd0371159412602d9048a06702ec04688a990b6270442748418086027241fc0bb1082219241ac8a9116220d441f8843123640ca828c85f017520ee05d885b10be20d441d8843122e40ce819806ea09f02ec250885f209b26dc48b504b916225ac48d5049846209d2823c44d0bba129a43bc05901ba061c05d885b10be20d441d884310ee4116035800302a5410e045833110a241064e188caa07f157c067503da07202ea81ad035017540ee4db88769feb038421c8ff4a07321dc81bc9b710bd40d64308f7902a5234641f88d0a067001c2504873938221ca818c0590066036c0c0902f80d63fbe05d8fef108540b64d08886a057408c44b500ba01622a2814c1ff02a5409e21c8330a04b270445448839386220a811c9c11225408605d901f910640764e1885ca03720d480cc8970449405e02d843904e6088c45489c1112d40561119013817640467f7889690f321e44d088aea01f054c035900d90e6402e4e08842a013088c08e9007913240164e1886aa007271c4d55001907e22c24c8c9c513213ffe07182229ffb22c405d883f10c53fee18f82c69ff308c41394ff7820e074a7fac3311fe702ec7f8c8c91fdf270442d4fed853211127f5c04b01393fa61318e5e9fcf1fc40b2835b074d3f467e888f090031f344004fe5847a08fc3e34faf87ea3eba7f1c07703513f860b283a89fbf06cc0ef4fdd9376235e4e288d69fb31f3c7ec4fdb8fb212642ef4fd986a20de27ebc7e51f953f567b7802a91c3271c4704fd38f9a168432c81330b913f464e388d49f9f16642de4fcd82a20e4a7e5c7c9100126be4d787b09f93223c4a1c9bd1285256e4ad89c711193f1e3ef881e9f8b04343e34fc38c660f447e0c96112e223e27dfc9c712b53ef63198fbb8f6225744de89ae9f7324fc4a5c9c712953ede1f083e306be0b127dac36d1f67223c46cc9bd11b11ab601280270d593ebe32d8fae9f63090c19082c49f5f024c0f84fad8fba18240a885e09e731ed479c4fab87ea204a7d4c31f05853e9e18e82c49f4b195c3b2847f0a79164e3b0865309fe14f22c4c5890186164a7d1c5ff1f43165c2dd4f9f8032009c2444f9d846e08d41f24f9b87c20f9411a8f99863e0b12173c23505ce0b0a7cbc41507c13e562f585e302213e4e1ba810302853d5622b8f549f23159c22b850e9cbf1f3c1f883769cbb397472f84c51cc5397626d84c91cb93e3e7c78d7b098a35d27c7cf7f1afa13246b94f8d86663e2e4548f89938223227c3c3ed07c93e162b682130bd619fa7c1c9c111f93e061f988129eff136c2618d769efb019425987ed09613dee48c8f79934221e27bbc4b31eeb1ba437987c69ee70fac1a983769ee3031c0154f6f846e08e43e345f38fda17cc032856709653db6032856709613dae2b4850e9ed315c40674f678f761f042fa4f658fc2200a7b1c7e919013d862a5858492cb27044b24f5f81fe0512402c7c910093d763e487df10013d6e2b185909eb327044994f578fbe1f9c39c4f558ace141a2fcc5f90f7a17ca7a9c7cf04c61b4a7a4c4511e913d462b08f4f80ca113c2594f4d8ac216427a5c05f01de01e27a4c5230abe141a7a3c56109613d162d585ad0f8a1edc1bb8f4384d6096c0154f3f8ed23cfa7a0c5e503493cfe3db8f3d8cb60fec4094f3b8f6e3ce61fa8f378cb6204a79ac321058d3cce11d82c29e6313b43a24975938a25d2797c4ed0c6d3cb63818f249e57043c0e64f299e5231ac3008c7e9e53181c3098c5e9e4f16942d3802a9e4b08ec18e82889e4719842cd86309e3718142bc8f1a9e433c84303860b17a93c865e8861d17c52e56303860b17293c7e5f38bf90c0a2f5a78ec57b0afe313a78dc49909c5) (ReplayFast.packedGroup 6 0xd341e7513b8a32023289cc6570b91437616890dca26f1a2c112513582aa3de400b51338ac2162a898c44f091144be014848aa25b1384848512b89ba4242894c7c910253e3618186d90f2a3e3413a51278bba056a892c9712031429e4b890a6a24716e408f5121889e12e288fc231204a419488ec273056a0e041e4842ca2371b5425c51198cae204a88bcf6f04d94456423806ea22715bc7a750a181ba1374850511188921282887c537014144363f4881ca2170844884c0ff02d9441e45788ed078144161dd8a78a2070c9c17bc56f019d0bce17b880f05e541661809059056525464a889aaa20321cc81450ff879210bc21650fd908e424287dc84700d543e60fb81d70062420a87bc0eb0a66028287ac44f091943760459075056522d603f82cf045e22d2861c11f0bfe055285bc333105e0cc2856d00d00d542ae22a84530f8d0bc602682f10a760282851c06b201a40a2850c79b0aa2160a84ec8e111a94266181904381ae00e416a904287570eac0b7508d8b32119c2dd50898d3e00aa843c18120510eae3f883a487470e8c3df83aaa1030b3428880a0a0e7412c25048fd91fa2322823c7fb07890cb6072832ca02f038480b407380ae01ca45ac3011169410e03d9042a06f01ec83948a980f622a27fec05b1ff940c602d90369eef01947bb4f8f8102427241ac05d10693dfe0fc90308be717cc2fa48ad80b622b2158c07f05613c8606f90b69e3f153c84349c7860a42224e2c0812141270e04090c29383157433749bd8aaa411a4dbc07b210126d63898f8e93673c8478f49b180ca43724d7c1f9214526a60fc908c934b153485549a380f642b24d0c4dd1efd01be02b806e80d7015c035407180ae01c2036c05700d906d603e81b484e7016c139408f80f6023a159c07f056506de03e81b6837301f40dc44a380ba128a250c05d0941022e03d808a89e30204278449f80ba127a253c05d094d129602e84a484ef016c13b427b80b609ea13cc05b04f1056e02c815a82ab01640aa415780b2055a0acc05902b1054e02c815289df020427744f3810213ca046c07b01190ad603f82b489eb020427a47ff8f921ffa4cdc9bd135d260e4de8982929f26f44a748e5937a23924bbc9bd12ed24ae4e2892a907326dc41c4989936e26224abc9b712ad23ae4db88ea914b26dc452486d936e21b24b8c9c1213120ce4e08832924727044cd49079382248a07ec90701f923ee48388fa91bf241c46f48c7920e231a44ac907112925864b8896092a325c44a8494792e2251a498c971126124864b88920912725c44494995935226524c2c9a9130924be4d4892e92f326a44bc483d938e20f24c7c9c7131d25fe4e3897e920b24144d2498d920a26324b6c90512d925664828958927b241449e4911920a24424b5c96b1345262e4b5898a91df25ac47748a792d6229a4b4c9a112d123b64d088ec913b268444e4837938620da485c9c31215228e4e188a28f6326d43d849ab93661ec2433c9b10f6120f64d587b081fb219c07e4017907a005a41cc839002d20de41b8016906720cc00b508381b6015c84150f3879a08041858406a183016c860502981f6016481450e983ee43a2863c561218d20063f188009ecb1f247b24f9380a23e4a7a3c0651e8d43c60778f4c8d9b1f2c366437b8f9e0dea1bec7cf06f93cb60318f2c8513018c14445c98f9a1722259c065096505b6030816c82e701840b9417580c205d203cc05f00f105c6030817082df01840b746cb8f961b2a369c7cb0da51b3e3e586ce8da31f2c36845cf8f9a173a2e5c7cd0b95171e3e685c68b9b1f342e643798f9e0de21bfc7cf06fd0dde3e7837690071f2440144b580ca12d225bc065096d12c603284b09ee71f3c7b94f6d88ae3db2792c0631e4943be1939068916b22d415950ed83320892875c69f08c1420e841806aa1d301f407c81d7036901ce34584dd00e54386354802aa12f14cc2c648fd938223f420750858ec2204a461c9a91185415e06e9056a0831a743ad41ed8eca204a0f5c1ed102207aa3ffc7e30ffd22de18280e1086a0cc242dd041116d0cb6870854f0d0e216c4e08897126608a41968584910f01f444344b980ca12e245cd03b11fd221e0dc82b51172221a481c96b120541b6187805b040241b484b48b1a10a22c2873c81108793fe61c4900e915b0c3c10083cd1ff2104445689b711fd249e48289269103270444050738606035c7fc82d120e5416e03d80d705aa00e4045501b81c2020482d868b2036216a872c82f0451438e2b890b8a0cf419c15a4ff180923d2a05dc0bb0f363fc213ac05b04e94386072854f0175218643080baa0b7152c82d50df80b60e3481b50dd81e2436e2b080cea1b303c486bc563019d22a6454808ea1ab0cf4067506da0da23fa437c9a110dd434e02b902ea1a31e6c2c150cf886a088a866c07f20b9432e8118842a193220c48a50c780c61bdc25b49ad8dc626064d68980a18b1a142c35077a0ee08a2861c44d214140de81b80baa1830c247fc50bf81e242ea85ec915124b270c49250bb862a033a81cc0570176216c4e0884300de00147fe4f898d0a19aa48bc0bb2072055242fc0bb10b6217c4e089b71086245c0368007093d244e7c48912a16702ec42d885f138226dc42189172166127a85cc063062e033a85bc4d30b0101ce03990610451)) (q (ReplayFast.packedGroup 6 0x4c5e34b86b2a62b1fc42fa53138f4e1ea496853118fd6106c410530f8b52191c91b85faa61b203c406930b83e207bc02580a0a61313fc2a25307926225ea919c6cd0d96015491953058fe217c2981c357025a0df2980c76f0d321d0297fc04f01494bf67438e950e7a3a7a97dc6970d6a48c6918897ca5f31a8c3c0875ca5ef0ffc40f515383ee454a97ac7bd1f954bce1558e42a5e326ac977c9470b754bb61558eaea5d7196c2a14e019c0a38040ec8d90a5d31ad4973c97911b54b961a5811506d94b8e1a5836ca5c3155c3be896b10c54b7e46b906aa5bb1a5c35a52db8d2e0aac3a152d98c2a3f3a7e6c7dd1f994b5e2cb86030b794b567dc85bca5a7166430a811925a316f4967c36d259b237c4a452cb8cbe2082373c6e70f8d4b2615583d30e864b1e4ca88f6a58b25e435951d18aa64742960d2c107814b0e408843ea58323bc42552bf852e111290cc7cf243142763eb834f07620db484e8392a57b0fd421f52bb9022111295cce4d1bc6076472c4dbb83b636ea95bc7e31f954ad67068e4d03b6378a959d00d02a54ac602780a0a55f1e943d585de8483090412187c6a55b01fc1808862a557154c22684a7217a13d2954c0f10b1d20ce02d822d10654a9e2ab844d0dbe129a952c6df09494a8e07d8916a5431424287865324754a7e040855512e14a76187820920a14a6e116824ea5331a04336529781d20b8c0505295841a0f6c0e552939d9a134c76e52918ade12da947c31505be4a3611a82c2a517011c03c52898e4a1c8461e4c378e361c7c38b8c36a50f1a5c35b52858a2a144c6ca5283905e32425f7c82717dd46f68de849ea50336740c48d82a4ff1d743b0850690d70474435806ca4fb15bc40e51cd8a9a131c8e684a4a4f71cf482c5279805e1454046507585a241d293bc051029141d6045907520f549d63818288a4e71cf42785271863210b287dd0fb10a549be83f808aa24700fc891526d8e7a1dea935c31f019d49a67c88f5524cf1d843ab526581ba01aa92fc4d70b72497c03652638ce6074a930c0f701f6361292fc86b023d497608681d2922f016448b525b80aa00aa17cc6a50fde1f1a04ac34307e61da404a82f890b70c04198885b20f54966180822f059e0aca92bc55b0dae128292ac79b0669494e105810702e949462b684b6a46f159c91b503d83f240f40ac524f86a20fe41bc524d841a0f6c18f842ca4970f6c7d4524981d20282923c41306b20f7a922c65b013607ca921c6950d6949062cb85fd0b7948fe4bf8972a0071a54801523d82620de291dc5a90c91053608081ca828f053400c8146a473168c2e3523788ae12ca248c7371005121e243801d092148d6027852d24671144244523191be0daa917c7c30da148b632885a30b9148ae4a089750d661eac2dd52298b461732913c26706f9489623f85cca4471fc42fd52218fe20e9a90fc5a10b9548761f8826306fd486e2d085c8a4330fc4409521786a20dea90ac3f106f1484e23f86d0a4233f44838520f8d3a1d52906c65309fe191a905c655240d48263f881650be9481e0e18648a40b1a84015520380fa02048f2859912ba250c2de50898d424222900c5a30c8d47fe09f837c948f04cc2e44a33948e28ca8fec11b03c547ee46382daa3f30af43ab51f7857a0f7a8fac34d07a5291e4168a46a3e708d416251ed810201ec8f651f1810201fc8f451ef867e10f28f6c57d0a3947ae40c83e0a3d31a5c3a351e7883a15ac3c751e58b3218da8f1c7e91049478602d891b209a400482891df801a09d28eec0810aae25c28edcfaf019d4766329864c9303260437251d7809e027a8eac3cd0821474e42889149baf037c06980dd1bad474622684cd239f12848e6d0cb00dd472e02c85dd137a3dec0ad51c983ba022a8e3c305086a101a8e2c03501ba136403751c38d461d528e0c305086a218c4818406a37f00d426084a1237b432c03651bb8086027a338c671237316a432351b78416041c0e551b58ed215128d9c6411e5546c63c986d70ef146be3f4881ea35b0e140a951578116455c11251ab821a0d4c0e551a9840a0e340a951a7835605b28d2c44f0bd644fa820c75f20814166167822f20b1468e421806ea1c31aac87051a18df21bfc3e3519f8cb2204a8cec45b08b21f1a8cdc91d093d407e03f830b203d46661fc8376a0cf01fc18583cd20cd465e2b084b2a32b16842e3510f85de443a8c9c99b12ba18c28c8c65b03dd463e03280cea31b10cc841518b845a423c8058272a3130d441bb51878ada12e28c2c54f12e1460e0308211019d4606036917fa0fe02328bec84d127a161a8bdc21302d945e63b0875aa2ef1e1c40e501990e640628bac69d0d954476184823100fe016c828886320c622ec88e5173870643028b8c38320d945be34a86b6a2db034c017806aa2d70c3482851698c5606e28b3c3cd040206d28b2c319042a43627b4c2151ed1458e0a2814d02060dda8b0c68b0b01457e224849ea2bb03fc0ba50ef84220184877515b8daa12ca8acc225011a455e4288898a2ab42ac2465153805e07648415151871240a28a7c275002a12828a6c38104f13da61938f68a29715b42f584b6a293022c08e914790da214a8a2c87904f1450e3cd877aa2834184112513f8ada12c2883d1072181430e423886d2076430c03650dd81c2077401b90dca27b) (q (ReplayFast.packedGroup 6 0xb6c45f898f23e2281c3b08a0e93cb284c4f24a2b904e27aa50ec3590749285608c92d69427284c4138a150ed23d7450c4a159eba27aa509c72300fa020403d807f049a0b6c46088bf11b225dc7df898f0d6a1ae48f887ab0f5a11ac31b836f0226284c3b08a1d245a28aa509ca15245a284a4f6c9ed104e3d744f747a18f421472a19c7351ec950c620a881ea85f106c9a241218b72048242fc85f0002003c8de542d87124f0aa15c7c30e1950a634e875f0d9949fe93f8756a84f0604387542581ba20d2a11c35307d60f82a10c4490945507e0b9915d0355507607580a2a8370b3c45b51cf8ad60c843a8878e906b473c41a533184624cc2758c673247538e6028814a9b773b6c775873d1d6136ce6d98dbb1c71328e391871d0e4e328a9dbc4c727b926d661f89b4a73b0f9416f8f9a934330fc6be89a11afd30fe9db939c986f1c543918721187d30ce61c8c37186549be017926ea0eb043c83a541989ba1a2c2c35417817202dc139941590f20562a09c22d061e09ca8ddc0e72375504602280ff03420512a07c5a30c915036107814ca8171f1c85594098d4e00aaa03c44f1e8d5016225851309dd500e377934c9f4f08ec7d35401861e0e0c818526f81a649bc03553d7832e4f5a239c04109a21ac4239536f87ee4dba9ffc7610d5213f43aa5265806249928c6c1fb23194ff61198288a7f7013c04e53f9809201e29abc6df26ad4fde32d81f2a7bf07749ef48a590a6229412853f58cae17322ddc5990b754fce4558274a7e3075494a53ef8c5619fa9f6c64303994fae1ea82e6a7d341ec45d92ac9b9301ec0408dc89b6707740eb8db2a7cf081c9f2c5dd02a94f8e2918f4927c348b424453df85aa022a9eed3dd09a6136478053dd9de6137c77b53db89b234529ecc1f921054f5e06d806aa7ab085c19853d383ba4f4a41bc07f046220da9e9c0d501194f464368884a28f00dc06a9146a79f1b2c9e6c7c10b994e662629398a7971d9439c53c9871a26a29e3c84300d54f1616a808e907f20fc2c253c3845a09ca9e0c94911be0dc29dfc4c909aa35aa9ded3bd1dea138477b53bd89ae136478253bb898213342658efca77334842698d14a76f132c26384cd1e214ed61188ffca76709341b893b1a5ce1ae29d7c4c71db94eb626e8ecea0930c2482453ab8f02470a9d4c8a311954e9e16a8ff2a74b35dc25e8d70a747004c25353a1998e1324660539f91a20cc2957c781103d450695786e2947f45048474a21944228e67ae8a39147d4e769ce84dd09be3c129ceceff09c23c0251cc82714714e6e399848ca73312fc6b653978d361b329bfc7c10f7617da79bc7cf1e6d1c3e18790b08e171c3c3dd870a9a6b195c90d4a258ed23e02510d37f018e02f451085911db928867ae861d0c2218145108d3514494e562608ecaa727003c25350fba1f602328a3c1dd228d4e464398152a71f1684912c65724494e3627f8754a7170e34187903ca6ff15fc527cf5d149d4a8e11693669a9f11342774d3b83fe4a8a69ac7e926fd34ce6998d3d1a62076469d4d339a6634d40ed8d4e9a6707740eb8d32a713093435c4a4f9052293a8a3c08d228e047a9c3cec71ac1473e00a8005239d4e1634a86b29f73165c7ed8fb924813b1e26384d31d8d4e0e32992189bf7018402f8dfa9c4f0aac71351d3a3a602326c0c4c7098a36029c0c767102546fe22491bea46348c4921537f80ca01842d085f6a6fb35140c58d549bf737e46fd937d1a7334fc0c18d38a6fb018402f818f1c0b05e46a34dfb80c237e402f8d451a7a05f46aa4df99bf2065c0c0818d1bf537e69be8e05030e37e29bec17b0326386a9bdc27b10f2056a9bcc7e5100549161fd92449e6f0fe479b5377882a0fa422053758caa204a9b9c11920e223744a392d6a6e34b34838536f8ece099c917d22f06ed4db634d870c92a31f644a88fdaa6d7212448c84c7093e001c03653698ea21d4c38351c783f6471a9b3c3031ff93fe60c38ff8906b20d413a53658f821f141225363821a040c0f7536185960b141ac935f87da0f829aec65503e54d6e22484bd093d4d661169357862209d29aac6590b8d4d4e2c09115a22a24da9a8c04301ce01e2011c01d004600a479385caa69f3dc4259534d8ade12ca9a5c52d26931144283501583f610cc80a534781f2076c0db53458fd6207a931c30701ae414283ac64103a5222620a926285630f3416882b1036a000c00890748563222481688bb10aa0ac4002808aa68710c419a534187de3cda99fc62d037110461048313082141d61809074a67b07fc07d815aa67701641038862a673081407b817d23594cde2d5933588be1f1a999c6431ea94cc6184827aa65f0c5c171823b05894cb608585e702e94cae102815aa653194c27b8670a64f121402886d0a64b04040e947a78ad61d3422f85088c63263c46a40958fa61f543eb87d10f4e1e944148827105602544cb89611472325c5d78c7f17ee4c4420d865f0ce619f433d881f19161e343c086330c62033c64d81ad09da31347d78af703662f241ac83e907c1025651c8c97175e31fc5fb9311083619cc33e867b103e322c3b6878d0f02033c64d87410e8613b41548c4d012a2cbc1558bc9248f0fa49234fbd869e06cc7de53238c66256e4ad81e0a6430fa4409531f8fce207298ec5a126371fc43e3531988d6) (ReplayFast.packedGroup 6 0x16b40b49222a53703948535293a526359294cc7b310254a26a0f81a8a4eb47d47e8906aa4c7126437152559336264c3a3523d88d63e8a907c82f10622dc2903cb51105a2d528fdc3ad25c5475630885fd184547361d892e2a397120c134c2690da1472657d811b18ed46ce4cd8992a07b016481e4ae18c22184c57051b1a78217028d6c21f03bd469e3028c5ca31b08ec18e82caa2af208c41087e7239d44ee4a39240a21f030405f82cb004a072a87cc101029534ae30886130bfa3092676c6110bfa2a6a675cceb0d021a2c6764ceb99d61a1c69550ed8e2a48c286ec0df26a50ac618282b0a0eb03548ab50678426469a80fc201203d40de100906680e7037c039502780b640da090c03f02413f1e06f94189f63065c8c64f9d81c24f7a7cbc0df26d53cce18293429e3f16a49044889841e222275ac07b24c53aa607292549cdf016c94e4e6b81b643b2722c54f253138fe06f91cc9c7b03848134df1840e472a6f6c30b23a9379e2ad91b09bab0c0486e4dd38ae64eda6e7c039278920de02d88369b7f13349cc4db7a7764ef26d8c203267d36be32993089b571f3498e4da780664a6a525c55b2549290e38b92889477036489d4a2d81e244ca50fc0372391284e10291ac9423063487c4a0f81c63c7a4e3c0e1138d27162ab89c49387154c4e149c1841227024dec05d137926de01789b693f3152ca0249f5841e4fb24f6c3f9247927a601b93d293cb1c5492149df864a49d24d1c0eb221d265e06989a292bf0fa47cb49318ebe483a462c20f20e9224618f93ea8f43083c8d947998e9e3ec2172c31d1e65029e4f6880d00fa020403d807f13ca1e6405387630ebe27a4521824d05b622fc46288f1126228d428f89f908c611b450f87a105ca373c6d88dbf0e920b041ed826d00a217343de881e85cb1e8405387990ebe290c4f689e500f6020403f876313d2093416d88bf11e228d44fc8fbf0e76144403e88911c8a39ac172804d0cbe029431a81c3145922463d080a70f321d7c52189ed00f6020403f876313d2093416d88bf11e228d44fc807d0e920b041758e3f07b63f1c50b8a508f43029c3cc875f148627b44f2807b010201fc3b189e9049a0b6c46289310a3a22fc7df873b00fa1d2c4488dab0f42197c321863514591e8603d807f1ba61a143d04891814e1d2c3cc875f148627b403d808100fe1d8c4f4824d05b622fc4788a3513f23efc39d880f00fa0b9432f8635145a190c71e8f9d05d7013413642e5810201ec4f2807f13d20b6c46289310a3a22fc4788a3513f2224c7df851100fa1e841729435145a1a1431a42e580fa01ec03f89df014a078402686871cdd029e3cc89ed13ca144403e808100f601fc5078a4b05d622446f68dcf1b62029c7d389e90ed6372450888f7146a27e41ed8de710421fac3f489f524a60e346d340a780f601fc0408dcf13ca029c05880af059a1d9c1728a431baa47c4199899711a624c449e851f0a3a11a42c386811bd5224617589ed0f32283c52589e50a22203403e808123f627a43b58a11112223dc4af8a3513f228ec4ef8a13286a28b428691e508a211742e38a1e947701f403d81e103c6046c0898a1f1b52157c51d86890d1e37c26d4c50b0a12168c50dc4510b99284e03e807b1f4e284c066856b0ace0b141638029048614340e186491b5236dc6d787bd1435284e28585090052117490382c89403122c2e3464b8dbe20d2175c9ed0f32283c52589e50a22203c50982eb0c9603a44f4876b1476284447b8a35106227e450084150881192e52582eb13ca1444406807d01024ac405180a1009627a43b58a1111ee257c51a89f90c9628b431b91e50b2a173450f4a318d120892325c1c30c950bae4f280a7016202bc040807b00fe0b343b382ef05d6290c75a8ea923e2265c199893111a6147c28e893d08d2161c3408eb2942727b43cc8a0f14962794288807d00fe50e4061850b0a1200745098a31286e0292a1cca4b13ca144403e807f23f6028c050801b003a143428480cd058a50dea1a89e90ed627e4508834d11ee0f4aa1ac80f101a070c96bc6490f8a0f928fdca4b1427279451d808100f61d9c52191f1132e24c428e8685142528d603e807f23e928c606080c3058a00a42844a0f8f32292c4f68799141d28ae2b88a298642033a50dc6df0e2228ca507c9e50cbe284c2888a0f0ed52846040807b00fe230c497899505b6147c3a3824708c61a4c34c86cf0e6628ca507c08100fe285c5288a111252263c3a3869914661f845074a11810201ec28e8a3b0af2284250bc8291475284e406807d010201ec3b38a4323e2265c49889610a3e18d4231846d145a48e450f479993da1e6441687a0940f1efc1ef49e7849a0b6a3d0c9e5101a020403d807f146a1d8c3af89e71462093416d88bf118a3efc498851f08c611b450d85c700fa02042ca85a30c6e28a23ccc9e50f3202043d091f1260228cc50387e70ece28ac507c73110051e864f2808100f6265c498851d0af647b45064799810201ec03f87990e8a26644cb88c712621e8416c479980f601fc507879905b1283e040807b118a24c43cb851c93cb27943b28a17104e286439b880493cb27945218a07905a28c24f2c07b00fe27945038a170ec2292c4f491f1049a47ec4cc4a078ed2285a4f2ca13141e27943b48a06941f284c03d807f049a)))) (q (q (ReplayFast.packedGroup 6 0x317630c860318452ab662e8aad0c1a3062aaecc611562183460e555b954617fc55b53b1a7620daaaacc5f722f617c25bdd25303dd2cde4138b7a94d71fcc53583bf076e2cdaaabc1c30c99555616a926eaaa71e6c41f5551980e0ee45634e858f7e3f2a73ece6d1cfa1cf4742554f889e12d21d9d4c30765553634b874096af0a9494582a0876729ac5ab83b3168d552e38c8cacaa930544715554786964beaaa2d53706ed2c5e4158827162d550e2369542980b20bc60252638ede498aa8acb35049a2dfa977d51505b9109e235872325dd06ee1f7842703760f82aa1c46b181d4a0e9418bf0968316642cd8c60950319642e44a7595022d041db8a74aa4b54941b55541849a5174943553f8fda1f1ca04c6a5281154f6353827f0e1954ee23c85ccaa7324f4450553784aa09840155535895e1c427f0c7f11fc154ce64a9531905a32a2a97c7a50d694fa618093e8aa5b3d74a1e552ba9da54a67ae9436aa4f53e446a49ab8fba0d2c4d55525a5ce4a1aa91c86112d2199aa90c09927ed547e23592f0aa3b0d2c3ee899aaa3706b40f74921924225eaa8cc6592329545e34b8742aa2b231c4be52fb849a4bea43fc8d710fd544e2b4867e85ef019417b5511805216caa87c24d28ed54368ce84b8a78b4f1435c550b86a63fa2968c34b0b324b42a84c1ef03e2012c0a455078fb253de2cb92f0984353dc608860915312ace5598c210c062a722f0c7dd0bc1541630f8c1caa07033419091af0cfe208aa80c5ab289132966528f22a9ff098c36754fd8b561f1aa7dd005122953e67df8632956717fc30c8ab2a9ef181430f8aa89f5b166c3308fac942b046450a54f58ad21422a6ec4671f45536ea6e8b72a97b20a4a6d52d982324b62a2ad455297953ce34d86cea9e34b2c31954ef8fd252daa76c415257953ae40681eea9d3166431954e7803600a424454e588f61b425c4c3bb17115326a648b4ca9c7184c30b861b15392d465a883b5167d2e863eb87d31741537e35082570da1532630a861918610e461a587d707214c269848bdca98332342cc8c6ca61318745e74b4d957a2a8c3088ab094d7530c5358a6f076a29ea59dcb63169a0ed459d4b8d971a5302695d4c91a564c24a6f54e186c20f7aa64d4e329925382a71cc5b18da182c60a54c98c02185c61054c589621c2aa61d4c329925312a70cc310bfe3202a6fcc610c0a3072a6ec82d16fd536e4138b7096cb1a643b7874294e329c4539860f16c929c6310860714e12d6e3938b5aa9b32d643938b70a9af20b462254d586c20f82534ca690c122caaa69c6210c0e187454d54d18b425122a67d4cf0c1e188c61054cf953a182c55954cd818619fa1b0c35f06c200aaa64c3bb2991532e20a843ea9930eb41dc8a82a98b53145c954c787fe2082a62c3af1529530e1d883bd077629f2a22d4450a8953065d883ad17f152fe18a82c4a97b10547db83e30642207aa5dc571103d1e661ef87990f8d52e608f9007044952de20a8820a96b11fca59c4510a1152c61d883bd14fd52be3e5835f0d421f1aa56c34906d552ae09981f2a86b1a6c39987088f5f16543d794350b992e361d883bb171952a63868709294f15bc25853418f961d949a0540b86b210941f051578fce502a286c4510a19177e2ef8ca5929e257261acca50e421c9c61a4ca5994a1c946204a0787d2455c50354a582da17ea91cc6512471528e23f85c6a9431fbc35387c6a93f012c074809c9f33079c2e643e587ca3e641f04a8187620ef4540549d89b613542648ef2a92723644bb836f29261ada7dac34b022a0ebc7da81e2a93719442d185c7245a1144029848aa93320c457c54978d42095c36654958fda1f1aa49c46302261732a48c1132459260e3f7940a8dcb0e0c4c989830dc9523e32885a300aa01442e6548d86b20f9a977d2ef262d522e235931925df4bbc4bd4c798b2e31e2a44c7131009521e4b5891aa90b0154246548382260dc2a40c7b30f6a1c1aa3fc5dd1b3d281e20a8a06a59f4b3c2e0547d9316246aa2cd45912f551ee1a587db107951e63e98b42a40b1b4c3668483240951de1a5836aa8eb1fbc1d44a15a59e2852a39c7f70d6951c602680a4a8df0d2c1d8836aa8db165c2de533588ba4cd2a35c0890a3d51a63db8812a8cf093404482daa8cb0d2c1b754638ad6033aa30c3e906b2104c1f0545f809a027aa2ed2e706dd516e4bd897d11be251ca2d836e85eb097c17a545b8f5e16faa2cc9470b81515e1ff88e1072151563df895ea8a711b47d0545186b20be2a27c3d70f8d513622b85670a11281e503882095db1804576544b9f924902a24c7e90f8d511e2af8590a76f030406193b6a80b0fcca0254458a1e157c2a34a1b8056050c50d54438e421c8c621544187622ecaa1fcfc107a550f6a1d882d104e31b2a1dcc6b105231daa1bd437105e20aca1cc831193d50dea1b8829104e2fdaa1bcc07105a2fe2a1ac11306d950661ff8390a80b0cfc17e53eb8b5600aa9efc45f0a1d4f4e7e8913ca78b251c4bd53c18fd60e929dec7e70e214eee22f84510d954ede16580290a1d4e663098617185d4dae34d87330e0d4d4e1d393438416041c0e6533f9376235c4a0836d0f5e16f28abc41522ad4c7619f825f05f946ce3ed91b299db185467653098c0e187460852a580560d844dac5ad0f8d26864da89a0a53b) (q (ReplayFast.packedGroup 6 0x1cc436655af820e56bab2fc56708ae12e2b2ed1e10942596e0079659802a3ff28b0c4c322c1117e22f864d0c921b3cb2bc45129e9521ea438778ac171d7cb05562d8d3658b29f9c55d0efd20de41b93f2acab0fcc8f75653a6a20a7ab28c4ff23b1593e07f8170ac9b046c971564b8ca23ac2b24c13906fd591e2a58582ac8b015413656438506033ab20d505005604941bc563f86ee203c366563d8d4a12b4386563b87e258e620d843e88bf1f04324864d08be53d2b1bc5690a0d58d63e287bf0be958ce33381b71106259ab18c419088558be1f89188ac5b1ccc366562b84c64622b14c5ad0bed589e02a95a2ac4b19ccaba4fc19f8218ca786c5550a9e157478654258c5a3902600c30328492de65da8c01075a2de2868c0e521a1429602b90a4ac471bdc7a7562181ca0ccc2c1893d11a5587e01880f903ae036c0db95c500d958761c490c0ac37081c2ea959eac3315649ad561781de017c10a90d6ac2b0c7406756138aa6113424f561181f207dc0db518189ae145c8c04243858e0b0c12187549cd71a0c0fe8e6aac1f041c4fa525f8062497a893c207224d583622484bd0b7211c2b05c69d0ead503e328940e923f250448f5609a0e24b3492052cb87fe4b2ab03c0dd00dd47ae3df87bd0386482c1f791eaa0e7156c1169072a0fb06cc83e56058e761e3ab01c0db04464184036560189823bea7d5c6591f55468e3288646906700cc41991a2abff17747cb51f787da47da8fcc76323f157de190824126c14c761f9931c9f3b00dc7ce4ea9860e3aa26f6c2011bd956ae0bc95f6aab7026caad556b87f255aaaabc6552aad291e32c8a46a3971da48e552138eca484a6e7c0d71b9d36be3b08dae943f035450f41c18caa07021f5c3eb2b55430e0bf90c2865b07f4196538b80b64e2a970c08125c140d602c9034a38307ec8e0511f86360d1a80bc309223d28fe18190168a83036c51f453f8a82203429f55fd8706504aafdc30510c6234479955f98dbe4a9c8258278a0e71b7c8399356abef07e4acf55f589a600d403651bd915e2124035800504e93e5e0c08f97098e3de44d78013000646f269dc07d1a7557ce0238fd486770d0c19d80cea8ab1054220834328a957c60228078abdf0fdc12e8376abdb1f9c3c6881eabd7046c83855e980a61222af3cfdf1f6641c2af2c4f70c8d3f262cc81170b7a3f247ef55e3887e578620f841d019d577e2b2881ca9970fa4a6555dd867a110aaedc75705ca1c4284ccec11cea378c84c8e98ab1736dc6b7958b1afd57660b495d78bee564c2fa55d582d20ea2ae9d0f72b0157463de87bf0221573e3f782852951573607380a0ab7b1a7c23e86ca97a32f445f042b181ae0ac25a8cb8d16a1530e32a95bc94d71b4c366869f09110ece1d994c314d52e265c48b3aab9707ac92981a2ab930e8c14586cd2b8f1f0c3dd83a6ab8b220c42255c38e021f1aae0c5990b7d56fe1848834ab7b4d043268671041e033aaddc7ef0e1956162d185a703a553f60f981f1020249daa6ac053029138161ae81d2837f00ac0df94d497af1fc4a7e426b84d656125e8cbd70bfe2f9a16bc2ab05ad2f3e5e786010c2e2f42534ca69166134fe6fc8d551c0a34faadcc6310e8556de46f89bf0ff93aae23e85a50b9926d63f689b49ce33abc76082d11bc539b610a83e09bb339b47558dd905a639c2736ce6d059e0b546e84e6d9b860b44736531ba1ee4c6a0e0c1c118b9557e18a82c6a63716a498d54c5aabe5312adac31506361d5aad9c315058556c615583ceab5f082c0b74a3b807628eaad6c235059156ae1a98378ab53082c083816cab4f10fcad2c20d03a5568e228802aab4305540058970ab3f03dc0aa559d863e0b2aacdc73d0565117622e8506ab330184108810b27d605d2acbc3a9074a08440b7558587f25612acac1e70355564e2b684b2ab23177469d558f8bf234aaac6c1d303dd0eae1d583a2ab1712fc6ba4c798caa16c40e08c792b1353d43264c798caa4d04324850903823dc25a0cb4118f231920dec1bd0c9156167a195052b09561e3f790f70f8d56160948378a9a703dc0fc8916a99f113ca824f15a9a6533a783c10b0f8d36067838d811e29560e26284df1ac156063f889b4aaff1b343e18376aafb04a4015557b9636184c58c550586aa0d5c01550f786b65412592c04f21ed2c7e58f8b310c222c92abcc213035155de0af81a2aaeb16a49a0550586ba00aa2c5c5630b155326a648a990c423052a64c61b0c262a725a6d4c9169a54146365573827e0dfaab8c7f10b5a0d743e3556f8cb23c9c015812b0b9155b60b283a2aad704c41bf53098f8a0e92676cced17ae2f843088bf899db4c2430b861317a930866768c20aad30d8c3e3485f80ba217aab3c62d2555559640d82130745488e0b59222aac7040c08287c6aac31d8c409555d86ba0e92aadc65b23694d0632a864697030d341a58b80a5af04242fb5037846240da60fc579183d31762d8864898b30fec34e8763057a1d5c62c81c30caa4b5c40d83e298b34d0434e8763057a1d5c3ad856b0a0e114412f86d0983f119c3088ef897b3419444b4aad8fe650da30ccc5d1559180eaae955b0c32180c6124b8997121fcc1d88b3a9553185c3118aa8979f2f3c3058bd89827304c30b8601183d304e62c860b1825317662e8ab50bfe2a7aaafc7ed0e11) (ReplayFast.packedGroup 6 0x367aba2d7451d521e6c18386d70a9a5d1c4ce877cae8f1e6c36b84c5131220ac39657458dae0c1c3cd854d2e872324ba0c9230ef95cfe6c783070f36153407284c72d5a3684b9f90b59236212c85a9256ae7f1b5cb9ec96b0ef95ab618380e5098e192c6c5879b0a9a0a3c6c4803300de212c42688d1127a5ab419a573b852a0a6c6c58d8920e65ce62618d9cae6f10e46c3449780fa08440308d912e6634c46ce8d87098613240fb8d9b1b4203bc14d8563053a49ac6c482951b1e36341678d8b0606038471e9049092e2322b9acd312e67132c6ce54e39036368a465c231119653269ab8d96919708c4188829b1b120b3c13a86d5246e366439e82b320a6232c6c38e3d1b21267e1898551096212cc2e885eb0daa367c6ce82090efa39144b4899ea6fb1e4c3ca8d9b1b1e0c644d853158dbe11242ad84a6a4234844837522187aa0fec7d4508181ca15443cd858521020cca82fc55101be1e6c8be90908ddb0e6c79296c523191b9e37686e681230fec04881f29c4338846b784c71df1388625d84c11af52d365a68e1da992538c311861d155538066d68e009c37178c2f48fe49aaf4ff41534bad9c3a1a0471041898312355c72c81871c3d06269be8189033a386a57ec0db20bd2b2e1f68bac959317bc3e34a63a1ee4882530ca6114c62b2c08c8ac894c7045408b8afc94c3298c529811b14c144560b59314837b19540de4e13a22a384c28b8d9aa22b14642898d989f87037c88a8fc2ae6306040ac572f8892495ab96c1f90bae0562b95c54d0d16130c2c35647a11e402c9ac526d80a6052a7e1c5132c8d3e1e06f84dd0b0e427c0364df9809e5b626a2c30d24d92eb67c3820d07bd18ee107863b039d2c0e59f8b03049a2eb229ac0eb0a6a162a69fc10d0395305e3588c169a7b06cc7e1418f9bf234fc0c78d3d02fa3512b94c4c7097635c2b93c4d11dfd18e629486392cf15c962d09494ae47022408d81e49b73165c30085bc9b6736cc6dc531d8ece4c7279ec7691e795c863df87c30e0d5c7e0448520a7bb1a642cd947a83631c4c26693dc835f06bc0d8901ca8571efca15571d9b121ac46ca571b83b20892864c7ef050a1c343e183a4937b26f48648db0ad8b1f9c35196c4ae3316a432752058eca4812b1fc7bb0f7e58fab8bd237232e150ab8ac029004e0d8ab89c7650d955c462cd84ed2a3a264c3a0530387e24c0a9e6c65708fe4f3490951d9804e16bc8ec8d390c8d0cee1fd833a84d31d9c2428268ae1f1a8412c9212ae1b19cc886570b9052209c5d757098f961ed43d987c90e725c1e1498710ae0b0b8c42057038cf65782b80c68703fa08a283fc82d1579265e83f8996adff13e43aa56fda36e17d2b7dc7110e715be614e8cb4adef08b413b53078a424c1c35c56f58f5a0daab79d02312a50cee19d8440ade3432cb0956ef8a4e03ac2af858caddb209c53c56eb8f961f2439c56e9853a1112b73c29108895b9626b84dd1a315b8e42889e8adc3432c03855f5a04624228e9c53323ad2e9606c96130a2a474a5c4c0df2be92cee5c48b3b174a0eb45f056df85020e92b6ecaf9023631b2b6dc7cb0f9a34646628d21009243d2b6cc7cb0f9a43d2b6bcc45105a30c2b6ac723193d5b4e33e85f4959f2bac08c8aceada3184c30d8abaad9f05b4012828897fb20bc5fe56cd9012202c06780e903e5583601f960c8177039405d47a1869a1e6615583d287bb0f743d08798ad971a8c3c08756a33f1f341fd919ead93558c01551ef87e6106c8f756c7a3b2503432352f78eda4bdab62c7810e0d44be00d912ead872aec413943315795b064138abaad7f097c3b386cca947195ca5155d3aba600aab5ec7e90cfa2082b5dc5710ad2470a736c20f1cd95ae63f387810e114ea687b8982a4c71c749314e8d861a0c241808e8c849f0374180822f00660b3c19893a9049d410e21a830520855ade406880f03e1425684a908ead6b1684b59c7f102ca17dab58c7cd0ca2204aa5cc0f703f252e2ae6c0432b995abe2d09208ad47014c2e34e3780a23e4c0a181c907c136b6b518dad03b638dab56c8310b0d42de16a80d720c6233485b56ab8eca1b4ab54c101020a1922b53c6590b995a961c196a0ad4707746d656a1861e09e2984c7bd26115a7e36d965ca097412c824464b8ab6192ab4ec5d72b555a6e0fd80e310c95a663c7857110415a5e19082caad2b158425b5693abc22082b48c6570b9d5a3e23486b2ad1b0a44b374e0781de033c701c4172bb936e66ce8e0303b2381a6d6cdb903ae36b271dc1dd03b638ea452c03905aa22946e7568b806601b26a5c89d119d351eb458d47030a060c6b24d47ad16351c0cd8d4aad1706640cb81811c55125e02e849712e15a260128142ad0f00bc045568581f60552b41d56302855a0618d90d8acff0fd40f8567d84820b0ab3dc5690c864d22708ce17098e3842b3cc569269159de1208fa8a12b42541985675805e01b2b39c827154159c605f80cb0b1959ae0858174a967157ca594b13803259aa1e8c34f07a12bfe57f9071162534e610781ca831f063c6fc8d38acdf0e6c221566d9106226205dc3070175216e11782cf10b520de1848836916b363c6c488b51b1959ae013848aacd300a40138363215541de0fc907702a5599e0bc966583063642b31c301066959864888858a26f038c89b47318d36))) (q (ReplayFast.packedGroup 6 0xe6c9294fc79b0e03c46cd80330dee368426f977d0daa210c4269025127a5f346c587030dee368c6d087931f8e3672be6c22f061209d2b45c0f11b36152c2a6854f0aa236646cb8d9f1b46115c2f594a6a017402c03754e381da34c40198d8701e2366c06880c103f20604be68d8b29c6152c2a697cf1b32365c144965f07021744035900d2e61538e06880ed1a6203c46cd8d872f9a362c0c081f9006601fc06180c1199a538c6cb97d305120e040358f7f10860c2c4398d9302b20e541ce85d12a19538e6c380ed1a6206040fc807f00ae03c46cd80d1098e3e5c2ee968b1b3e210c42389712f4a0c34a718d92afa700a406184b2afa3259433657cf999a152c2a6854f1b32365c6cf8e1b2cbd5f3603f818103f20c247bf870f0a9e15446c994e31b3d5f2e0bb81812f9305b46c150ff86020b3c84a90ff20f55d862e885dd2ec14a761918ccd004a043494e87c72b021fb4144529d804e009419186fb05124d3440d929caf8f408c43997c507020e6c6c18d91030e0562be2cf2d1e4a365c36a86f1094a5f0e2668da0af83138406e8843276f4244926c1991b0d406e2f58d9e9eb3153c7ac4fc58332424231dc3db118a085418f8ccd0476463417287631f8a277c792842d23863e04999865b0c753f166668395073a46743e386fd2b2517a61ed8065042a15b493580d10bd2363c0768d311f8a362c7fccff91b213f161a082e48bd30f6c462856d042a49ac666901b1b323db432193b70bd2074c3a98fc4a0375f041ed88c50ada08549358ccd20363672887c73b0595406e06880590a960204430889d07b60614345901b045207542179295221e493400c80270d46561abe0c059246e564c6cc80271b3a4a540c281d5203550b62e883112f865f0436c8da105363624a168d90af8722bc7bc97bf02b15f0618882792f7f0e246c857bd802600540aa887904e95eee48c891b1ef240040aa97b9802209d2ad0c937126640ecad057b780be03b406757b587020e6c6c1966720515ece1c083c9084a364c219840aaf6301f405780011b0a101cb0197af87925eb60ea81caaf5707ec1828970af53019c0d550cb899a12848659090a02b10cc0fd807f0616218480a890103aa43cc2038d850792072abd2c07f06164142bd1ce07035542fe18183091b1e42fc6c64e0782ca3334bd18d9b1c0e364c1cb839f2f4a365c2ad97a7a7460c9c6d157a5a33a3d1abd1c1650a9a152c6cb8f6d1b31381e70380ef0355381e0d58d8702ca05740b0806102ee0e0405b85491b3a36442198bd11b2e154c2ac855b1b32367c6d180cf064a0c8418d8d8b1b1a363c1188a3f20da07544fa8d8497a3381c7a394072d2a008c5e7943317a15e8622b8f46a4b742ac92d579f80c63334847806b1b1200b41198035005642ac6ca579d833a3672bcdc4311b21429eb9c80e300ba152c040829d1b1e5e0c853893720a207ec0fe8d931b3e5e5cbccd72b1b395e5e3cd94e2af2b0e6c6c55793842605ba853d04d2c265dfc853829b1b11429e2269063052a429c6c88d8b1b4657f4bc8c81b1b255e0e1819782af170c0c2a6805d01ca15c42b58d9f1b3202046c381fd20a24134b9c978aaf1f10e4114578dae72363c072803300de210c811973f1b4615c42b58d9f1b325e2ebbb9612af130b3c6c6578780664742bb0c1751b0551fe7b4947ea7471564bb08d9e83174e8c6c5818b2f125e1c17f80ab016a02e41808305060e05646c68d931b463de411d8849211e34c4a0b8d9b0986584c2528d990daa1d44144842523195e2648c8f792e5a361abc3d3a31b16062cbc38d3101ba132c847884310e6055c0ac8013016e127abc3c18b2f0e153426180e5093e003c81e8d86af0f062c6cd9417016e156c2ac81591b46367c43d83252ec2240c6c9975f8862103aa0bd35b1b2a012414a8da10992584c24f8d99088e4f8a9d1c18b06060e249d1822d2786368ca0b88af116640947bc891d1086055c0ac8013000602a41028207093e01ac6c98d9f2e7234c4193975ea7470c1c2ad86df071209e445788b31ef224749d18156af0b0a746c75783852a362abc0c5d71b395dfebbb8d9eaefb037c037573b81ca1e7c2c350a7ae76429abbdc2cf066551f636b8d952e3a12fc92b947d0e515de636b873d25565dde2e98d9caeeb05841d353b580fe4ed2bb8c9711ffa210c00293d6aec701fc0408d8d1b32157c935498785363684bb1829b1b421e5436f855b1b3a36443fd872d130e408c8129770aee71b7c2ad904d20c65dc6250976f802a4d5abb6d7451b425da4bb5c29b1a615da607283112ecf131c32557659b2a52ce29194b2aec713246ce57618a9a5d7eb0b8d9aaebb190c7c857518db2412445989052eba1cec39e8d992ea23e42baec7950db20c0c3bb575b8f2a1b64181975900fe01f40068d8d1b0a3e3413a83db063e0b3445982c7120a1cec3bc57598606016c7fe886325463fcc115823112d636241668d8d0ef222449258fa90e760f5c1f25757841208046cf86431b095d46ba897559b0a5d4e0fb8d86aea3190c6cf974f83fa361aba6c0810a9640e2858cd83250242c2ba3c1f503f207dc6c18d85020e190cb0781d32d5b0fbc9fb50a7ad5a34c23bdc00f060e1e6c072854d00ba2194853893d120a161cba3877aae97161cba4c6811b395d1e288844d1b32111c39d94f50d0a) (q (ReplayFast.packedGroup 6 0x374bfa909082d70a140b58d3109360a2c1478d8f1b4203745378843238a42446ca84df099a60046cd4a6f82d6126c698828b1b1e36441c081f51f0621cc52a8d93060a5d7a24dc16b1a620a141c08d89006629bc6c782931b426044421887314aa126ac08c06b00e2037c26c84cd1b36603e6ca98019ea2365a24dcd9302d636245378d8f052636846c88d3100660e046c3843327ae2124476849a94df05ac6988033070207d406e806b10863e0c4398a551b26272c6c84a55842208346c398011b05272e06e8431060a425420382cd059e29520b5c381052a0a440b58d83034a272a52acd8d07920b924e5cd911b0e363c21c8da103ea29542e889cb02b129566c88d871b1e10e44e68d85041a083c2218d9f2ea22a3a4e6cd87087240a44e5c87b11de126e8238d9c82d70a3490b8285070236446c382911b1e10e40708d8903ea032c6668211041659bc1cc83a102d605846c98d8503d6272c5378a8f14aa54344e68a91060a365c24e849b1fea4704124824b035d60361478d88b01700cc6c45809841e2082799c213042a360c7998d86b00f36746c3819b1b2160164b48918aff349346ce57318bba129247ec8fd041a08546c38d851b3e5cc403e8181267634c247ec1f51b260c4cbfc82950522361c6d08d8f1b2210d43ca80e1070a23f419a5803908621cc5098d90aff334c4bfc97fd830e3642bfcd7fd1b0d5fd62708d9cae63083410a8d851b3e01f4b98933b8aba0a541488da11b1e3644183879501c210e499d88d106695cc610a8d9f0aba08346c28d3101b65fd4bc64f339b265f8c69880db03ea3ccc6c48033214601ac6c28843041e21cc6cf97512e613ccebfe8da31a62036c6c98f331b2e1334bfc90911b3e210c10788733003421c6c257ff9a62364c21a830501b629f46c48033212a0b341678d8d04763cb479282c51b2e1b543a891d11b315ff669897f51b265f8c6c980db03ea4114481840f2ff710cc6c84f3394fa0e0469880db029e364c0fa87030516363c2218d910346411421a8a9111a223bc1e2871b1e655fe606d81f5099a17742ac885f060a0a2c6c757f78f2a0cd253ec14f1b260a2c6c784431b22068c21a838514f95fd669880ab06260c1c6c98d8f0422083410a8d871b0649846cf818105163624019806b108621ccba889aeaf1b34ecba8c5d51b395c0603280cf24d60c8c18c8d8d1b16363c03f823122060374ba89366adc30c442a4877cab331b5c26696e1094951fe11d8d8d0466362401095990e063f1ca3f8d96ab331744014944f2f02365aa27c56f097147a61868da30602363c7e394e28ddb133405c80ab05fe018c22686ed0daa3c9414493fd1b1a00946c483010066363c03788432046127c2e8879d1b061774a718f691b3d1e7610881748ddb02ac376879d1b1d1bb6266844d0172128448e884d092602ac3898ccd060247448488d8d005a08ec79287010df636440c38d830dda5664a2750c581560bfc07890b9136215942af8d971b46366436b82911a621e7614597871b111dd6180830d1b1e368c078856521711ca61458d888a3f153401984df2efa213449e884b1316210c491902301be1e746d187930dae495c2c187292152112428f8929131e1dd43be830d23d11e762a6803309be5df4426893d01be15c46cf879d2189375e06f81972e0110262b9829505260a3c3788d311b22363c6c480332fea365c263977d1086212c8328f8311a25e346988dd71b1e0c943c7873b24b2363479283812fee360c1cd8d9308620c14204833107920b3417257f79b1e062e0c58d9cafeb00cc37885730ade3d3cbf78d950e76134cbbe884320ca241c92c8d8d239e3664709854b089613c2bf9c7930f363684bf8c2931b1d5fbe192856f0f1d51f66ca844928f95fb614882951b1e5d146d057eb898a5ceabf2cd8f053a3682871c05d1b0e07e40c1854d01c65fa46c5838508665fac871887b2076240c477889b2f4a0f04111840b00fa218418297e48817078c44688f123ea102a871cd8703f201740ac81530bba002c9308d9f10c2083c18283131b1e368c07690e2afd7361c071818303f222743478228afd30e14116830f04e622bc8318f7920a2002c0a957e78522110a0c5c5d703155f961488d8eafc70e146c85145a28a0562bf0c4d92fbf12cc2278d94a2071b6c36c8d972206368ab9ec3cd0371267e6d1879b0aa2039436a82ff019a17444cf8d8300b20814bee8d8b063a3634b9e92acafbb081402c838d26f6414482e9063002209ea9bdc00b001a4dea7c5c79b01ca0bfc191831f1b163634bb68d8920923e2cbbd499f895a267abedc2ff062e0c646c58d9304620e3413d887926794a6e3cd929aafb3368c06680c10aa25f5e2c88d9aaf9f07e40fd97999b065c761cd8d929f8f1c0c6cb86f11b42034406180bf01823f1c69880ef2f6e366c6c38d8f0f3e0c04167833311a624f4bcc4fc7845e091c3818d970de2368436a80d1018600cc266806f23a2210c422884b1b3241947e388a311a2363c18082cf24b20944199873b2e3a1e7c2288d9b0a4614227e3c0f11b363f1c2a685511b2e1c0c6d14fc79b0e03c46cd80d1017e00cc36a807f199a3f1c6cb8e3f0ba25f3c185830d1b26368c37d87012fa6360c2ee97d59036367abe9c39b02ea3c1e0848f06af9f015c7bf89711b0607dc0fd8d851b26) (ReplayFast.packedGroup 6 0x29546c38d9103fa404c6eb4d3b861a566a502ca05181b0a4c6c54a05853a34c452a80af0dbe368c2b8831b1036364c06789f9861e018449acd83040a3fe22f4c07f059e3fca239c0ef1eb505ae6c3805f015e15b40b58027003a11cc6d0829d1b1e17a47a58d91034a367421c85eb17a205d22f4c29d1b1e5e0c6c380e108ae3664040844f1b2a116401380af199a366c29f8e130a96367434584cf0b02281449a8933124a25c4bd589f903f207dc6c9862b1b0636148a585eb02ea5144ad2447382d6115c6cc844f1b2a111c2f48d9b0a7e384c2a58d9b09a229546c38d9d0d16160449b890d08e6362414b8d8f0f3e30322f4c16b08b2009c2b68d8700be02bc6668d9d0bd2360c8a585eb02ea36445e882f908660e5c6c945e982d603bc00e8079029e06920b5c56d1b0e017c0579593096217442f58d9d1b0605ac6c587030dee368c6d086270bd2366c07796428bd315442f44627815e0bfc1838d3a8bd307e402c8a550d161e4c26d95a10b0d05ae313816b1b3615b46c380af0bd20bfc1818d3baf6e363a2f4d5930daa15b425885d10bd6360c0fc85751b2629549da8d3b1b1a17a46c2462782d6366c6c3856d096217ac6c181f90ba2564c36a85511b465e442bac38d282a5a820b5cd870ada12c42f58d8303f21744ac986d500be02bc077816b1b46206c6c9838d019e0564190887b1b1a09c6800933082d7361c6c181f9285902be0fa816b1b1660646cd8a5504e2361c0578d9f042608541078d831b263614930830f071a01f4c0390350aea189a806d6651b0d02be8588d3104e260646cd8a5522d2365c0b58d8b03ea032c05f854f201a05dc94580791b12007402484b31b2a1b5426880af25465f92806d8191b36361c343854f14aa05ac6c5805b03ea40346c182110416364c6c2830f00fa218444e97fb04514036c0c8d9b0a9e361c52a91691b2e05ac6c580cb21be08346c9830f071a403436a84b7246e17446cc80812079437e6c8816b1b1642c469890df0606363c14b8d89045a3614c0c8d9b1b0e1a1c2a791691b2e07d4065838922a221ec43e900112da09dc36a84b7246e17446cc862d0ccd437e6c298191b36153c52a978ca16309c4c0c8d9b20ef13746ce42719b3a05ac6c598191b3609c42a78d9f042a364c1098d83071a361c107926114aa1a2c0c28627aff641da138d8191b3607d46c382711b26084410682151b0649846cf86872cca36742ea815510fa24f44ac8a0f104e189a138d8191b36295413880af1b0e05ac6c5805b03ea0c3c430889d201a360c1098d9f0d0e5fecc038228a01b05ac6c598191b36295405781f5061e437a057d8191b3629540b58d8b00fa02bc6c2820b041a083c6c18d931b3e5d44bee4a5581c6361a138c6d504e229546984c09846a0b7c1624a559b0e45a46cb98191b3605ac6c580cb017e12cc25b9237003a113c22c85d11b3214fc03c8081250a05dc0b18d832716364c10682151b0a193c6cf862d181109c6858816b1b160c3c1388d932ace403452a50b18daa45a46cb80cb2fbe00d4858515f8976457a8b4d8191b3615348b48d830416361403e81f502d6362c02d8d8701c608446c9830f10c225a41098d9f1b3a174c72251699b3a361cc0c8d9b03ea038c345818522d221f481d893d11364394b955169830a05ac6c5972d27ca45a2c0dc433081d606606580bf0b21605e21c8d90b02715646cb855d0aaa368cc098d98b02b423cc08581388ae500ac08c2991b115f5e06d8d86a01b4034848556784224a02858d7f902d6362c02d81f5205e01f46c2820b041a42c2a3fc2410595509e291858ca16342c46c95169871a364a84dc2cb0a1e0f248b44f33a84e361a0b5c16b1b0d233e26c84cd1b2a365c3818f5082d705ac6c8849b833636720b5c1f5119e363c14982911b4234c40b58d911e66126c6c98d9f109222746c380db0866604411448cf919e23f60708d86919f233c6c8416baace21cc0b581f5042208349f28d8324c2365c47e81551b4651fc4ef48cfae6e559c43981f5213623344678847113a126c6988d870452604cbeb8d96b0274f946c998153026367ac0ac213041e360c9308a12b027361cc08c6831b395f5e14a8da12ace248c0b598110daa1c0cbeb8da311fa360c1098d9f0aba0c1c3be58118196032414480290965426e194816b3022604c6cb98151b120a9c37b8f251b1a0c0484d581584660a3c4ef8da12fee368ac09d8111a62126c42380572ace21cc0b581f501924f946c983050662604c14793fd1b421b547998d9f0ab2414400790cab0270b341828d310652559c4918f8302d607d40648d89054e272c16783851b1a360c11d8f25058a084c36a86f10e76367c9f98da2b023559c439816b01920a541468d871b423624bfb8da33002363411d8f2d1b2e01749f28d93116e0b3416287511b3202042a997aaa7cb07d4108820d042a360c93093e51b3d559e0b588431192126c6988291051a361c6c88d8f1b12559c7928d8d30030c041678e3caacf0a546d082911b1e36446c3843901c25fdc6d180c90daa09fc38187011b2e5f5c4e383372cc6364c1668d8d0422083410a82c526d2360c6c28d9f0e7636642ee9566afaf032c05f879f2fad5fde18397f68937126c6d08293051e363c6c4975f81ba423a24dc49b1b1e0a2c6c48d91006629be9eb8d868937))))) (q (q (q (ReplayFast.packedGroup 6 0x640128ccd061a0c1c3138d8d1b1e1d4c24782890dee1c141a083451b220b0c95283eb100a5f4c0d183b2891f0af46cc856707aa0c346c68753068633341ae839d2b020a14a8642bd868602d405580f5091e0e041ae93611b260e6c15e8d831b224a746d1830d060e36346c7928f1b120a446988187215b00cc8568152a53b009c381944f0b5a4a74088536186ba0f541a18027199a0c4c1858da31b1a1c0c3a78f7bab02513a15ec3c9091e0e041a180b501ea0e6c6c182bd1a62361cb33815310ea220c7bd856f0ada368c6cf830d1b6236347e3c3db1b093dee1a180270c4e368c38184b28eeb007c07790da857b123c1a1839b06ba009c05782bd1b361dd42b08d8d07b604442d684b0857b02d424783430736360c1c080f51b22061c0a98f7910920fac2728027057a368c381934c857b0f541a18019004a1db41868307126236346c782bd2e5a09b4c05448f89ca0f541a182ff004e006400f8025015e333414489df0d46470c37b87051b4624c43ae87610ec6368418983070586364c6c7836126fa26c414582910f8e366c6c48d311e4e137c0198fc3091e36521eac34305fe03d400f80af07aa368c189830d060e364c6c68d8f231a3e9c1ed83c905be36146c4829306820a446d080cf1a6243140198d9b09be147cbbe8d97108615b42b388811b3e36c46cc49bd9ef6056a1eac34305fe03d401283d50aca15bc2b8856b1b36365c6cf8d99137a0a241c097391f8e360c2ee91271ef73decb094fc7804a0d0c17f89bd05123334083810b07420e6c6c995f72ff526f63c583d586860bfc00f8025015e033c1ea82cb1b1a0c046c7878f1f8e1ca21eac2ff003e0d0c0138019199a0d841ea878f0df71becae143d5804e007c00c836107920d0c17f80f5004a042c2d8810f1b06143c6c28d9907aa1b543818d9726c226f4bea5361a6be3e9c1f343d5851210949b0948c868702ac17f80f5004e006400f80af1b160c4418783030612368c6c98d8f1b1a42fc6cd98232f6e361c698834307920d841ed83d51b0a57fc9ce8d8910361e3c0198d9f102e1a1cc12810b0b62360c28781811b32423cae28db0b04b1b5405c80ab199a1f1c8d086e71b2e368426391d121ba366428887a6abff362c1878d930622368cbea8d8b061236341888da30ea2366439d830f1b260d0c1ed8d850792007c6c390bf1b3602e405a80f5004e1a1c3168db11116249c4b684f50cce11342e894a71b2d0d0e6c583031b1e02bc17f98232f6e34c41878d93003e361c06790bf1b360c246c683111b4602e40558027004a33341658fa90e9e0d0c216835d2b02206cc1087811b3e042ca278d832bfe365ac11cd8b0622368c2b58d990ae2367c00f90bf1b360c246c6830f1b2602e405a82ff01ea00943c382cb07920f6c6c2862d1b62222c4b697490cd542fe1888da3015e159485f47758eea0c246c55821902e1d3c3e3581f903a1eec3aa52a18ad61d3495046659a6213743408664b03b14447aa466594aa42442a78a55108621344b2893d0cca1602c0ad1cf1b1919962888f550c561992b70c6d9062209d445989052dc152863b6822b005200940578ccd0daa1a9cc0e838106b652843f782870bce1c246c5816f053a0c4413d81771a6240944218f471b362954c0a581d804a02bc99681751b3612bca62c0f10b214cb635386d50eda00a401280af199a2954c0e8d8302ea05b499684af0fda05dc1208f6f1fca53146c68d891b160a74698981f2f99607636a981d04fe362ac0ed7e514aa08ac0578311303a01fc0408d8d1b320c5411a85671b125edc6988d8704ea0604c0fd0251086423ac0ec3110aa229541158ffcafcb07e46c3579580b2016cbca8d82af6715442ad8d9b2f5b26c46cb48cf9b0e03446c7806701e636440c081f9070202bc21c904512065ecc20581531ef22124848908f119e5dfe6c4828f1b41102e0c081f901ea000c93097ad210501ce19280331b22295403380af0526368426f840b00de42e44218341068a3e0c811887312ca361c0cb80731b0607e4bc680132efe538c6c682e52f663c92039cd911b0e065cbf28d9303f610cc0398d9caff70c2c6c657e5864a02bc666839b1036367c40b854f03fa1a1c33685d12fa608fc37d8288af1b361c6c880af029e07e450981530346364c1c0842d07d620141d94fb1840a211c02c8a552f4a363442190230016004c00180fb12e20c3c1828d8b1b1e0a44698977f1e4a36441c083c11b0d102e2b7851f1b2d0f0642488ed10863e0c102818108663ec420583c0aeff1b5438189a51b2d5cb652a806d09be590e1498da0ab3700cc39455678aa20c4c828542d9b1a364c421902522e745cc6c84c0b9b0e367434594151b1e07f42a78a551816115c91b94030daa1c0c6d08d8b09b628349514c0b8ae615bc6cc942d1b161c0c259844f1b2a14fc94284cf181550b6040854f14aa016c18192a3253e1b5449984b3089e365494284cf0b0150562b780af27cb0c6cbdb51699b1608b46cb93571166418c48e91692efe11cc9c5cd9b1b3a29546c58d97045a4d5c459893d1b0e5cac3cd87932fc945a62ad83110dbe016c25384a5001e45a46cf84732e72366a8b4cd8703fa41440708d8f1b3a0a742648da0a1bf0c6c83450b181b60664036503d9166409448e88430942001c0385013853a0a443854f4b885e) (q (ReplayFast.packedGroup 6 0x13cc2258511091636521c7c54901ea00942b785710ad6365c6cf8d990c5a36c4226910e871703746c5805b020e361403e8109057a03d401283ff040212743358a8f205a0e2c2a4856f0ae215ac4328d971b3e3664493862d1b6211341e6882509e90e2e547902d093a19ac0838d8507fe03746c5810b02120094666838b0daa46846cb840d071e3632206c201057a03d40138231079a4ed482481b90aa622ac3158d9920a6143c39d82b4871f1e041ea438b951e40b424e866b020e361410083ff01ba362c085810901ea009c012929d27e60e2c6cc92a107aa3dac6c6862b2e790e2e013849d27e619ac0838d85057a080406e8d8b00b60424085929d151e240481683ff01ea0094666874f07aa363440a83cd203e37b43e381b9081a0e3c1c586930c5e266c447843703c91d3e02d8ccd0e7620543e3874f206d4fce24e866b020e361403e82bd040203746c5805b004e0424085929d10ca249c547902d07fe03d40128ccd1b3e4fcc6cc862d1b620f346c683d50e9e1cec3e384f5089a365c2f7944ea7e73614950935f8a1e14243298648a543016c39d8751206f40dc6c6529d999a4a746cf85590aaa365c6cc8ac9a89e4a84564529d999a3dec6cb929d0aa636627bdc5eb289d2a3e0138109021612740838d85040201f415e80dd1b16016c33588610a923dec6cf88af07fe00946668a8f1b2e154c6cc929d0daa41246c6875107a94a763c791878e9a424e40a87c6951f33345474f7b999a15646cb8a8fa3424d32335c01f015e034452a80cf0aca366a24ec1071b0a03746c5801f015e368c24e80d114aa033c6cd85610ac6157c6cb8d9f1b3218b4bbb866a904b1cec1ea8d8c8cd74a9cc0289c0893b368c0838d85040203746c5805b00fa0af4335882510c241444b4904d093a17445478d970dbe59642534a8f8ba2041c6c28201004e17ac6cf8d9d1c8a465c6cd449d820e361403e82bd040203746c5805b104a218c4b58027151e367c24e86df096a365a24ec2bd27e61cec24e4a8f81ba362c0838d8500fa08044128027230e365c36f8915a8023642412c109020e15742ad85571b3e365c6cc8f952cbd19ae3f3866a893b041c6c2820107fe03746c58109057a009424e466b8daa368c0838d8504020ffc06e8d8b0216042415e8025199a1f1c351849d87aa36349da84078212041c013855d0aa2156c6cf8d9b1b2e3e547a343d585964d7c16240dd81ba0a1406e839b0742007c05783d501a229540678d9b0aca158c41243d587aa365c02e81071b0a03741cd8d9304023644084810b199a0e843e3838100fa0af43358da3093a366c2a688631206101c2188d8f05160a44b9c8d891a6200cc852440784020af401290f3080e36341e4874f2d2d12760838d8501ba0e041cd8d931b220f546cb866b1b460174100815d02d201f415e801f015e15946c380cf086603c4077966f1a62065c5488a8f093a1264849466b80ba080403e82bd003e0094057855b10c6218448188d112d220ec6cd866b019e03c46c38d8f1c7a10cc8e382cd21e60f241618d8c8cd7366c2ad8201057a157c2b18d991b3e18b420788310cd520ee2ad97ed1a625cfc263829310761b5c6d043d581ba0e6c084810b199a0e843e38169004e1bf4a2784b90ada209206ec10b02120094666828901ba365c1a1c6fd0e0a1f1a06ecccd0216042401282890df6368c36a81071b0a0af424983d5091e34c406e83430406367c2b485631b32366c7bd973e81bb156c07a802514aa03746cd8d8f0abe158c1498d991b3e3684226862d099a1284bbc89151b1a220c4928db1221f13d44e6c3c9221d0d0e66686fb091e34c46d1855b00ba1b5403e97f90685123e6d1855b00ba124c03e9013052a361c6c78d911b4207dc21c80e110c62344bfb43d5999a042c084802505121bec6d1801f015e033c1ea8d312fda03bc6cd43d5803e02bc06780d1199a042c084802505121bec6d1855b00ba1b540838d8500fa0af4bfc9753068720ec81784cd00665dfa15ec025199a0bfc1a1848f1b46273414482bd1b06042408586fa857b0bfc00f80af07aa123c6d18025068627341448783019e1bc46d082bd1b2e02d407a929d291a34c4bfe9581af020552a46c29101de01dc6c38d8f1b36599c3cf84c515414d86bc0815aa53b0bfc00f80af07aa123c6d18025068627341448783019e1bc46d086d5057a365c05c80ab10fa3de448e8849218a1314bc084a4a18b366c0778d871a6206042669090939b0d741c0848f1b460af46cb83d5068602d405580f5199a43146c78301060a36346c9874f07360e743e38d831b22043c6c2929d1a620a546c38da12cce273294ec18702a6428c7bc80331092432e6c49091051e5f0a862c0af05160a441498d891a62368403990c51b35123e15e8d97068602e405582ff004a1db418983071b26363c2478d99089a3dec1cd8d831b220a441498d311b42061c36b90ca9ef7365c144828b0daa404c1498d891a625e1c6d0448f860e363c15e83d506860bfc012848f05120a4cb62448f87aa0c346c68753060e363c1898d93068602ac666838106ba0e6c1ce87c71b0636440878d8505160a446c48d310066061c85142bd87aa0d0c66682bd1b32189c6d18313091e364a313c027004a277c381874d06ba3dea247c2ff003e02bc15e8d990ace033c1ea8343004e) (ReplayFast.packedGroup 6 0x5f6213dc02709661b5425880dd1b060af452a88251b3e367443c8d3110b6055c94084dd1b1e21ec7bc8627200221246c5806d000a09ea43cc16b030a361a42dc0270962367406e81571ef24a0426e88490efd209652a802709661b5425885ad0ba203746c182bd01ea3334103854f20ba01f49bd8d851b1604341a1477f91fa4242313c0af199a19bc18b89b12f66189c6cd474f8e9e01ba3bcd6070e9f0014139415781ba360c07a85d12502055a337c0dd1b0603d4013866f062e0c6418a8d8b1b26363425884b30ba21b54995874d90f24cc2337c0dd1b060af407a8027003e02bc66680cf13625edc0688d9b1a62361c0c081f902a640d47bc807d000221246c2806d021a043c26f8f771b41189e2a58da31b321c0c313878e8c5f0374bf18d82892f4a04848440d851212e41c085d126790e2e442906304620ad61c6827281bb0af407a8027199a041c084810b1b0a01f406e84970716368c18d832706420c946c78d931b1a362c47e83cd00b6103415a8d971ef6367c5648d991b62155481042b581ba0e2c6d183251b160c9c6c983211b1a0ad48b9438f8706364215ac0dd0716368c1928d8b00b6041c6c283271b260c846c683cd04620c6c6c788fd092e033403e82bd01ea009c455906320a6220c82882b50372154c39d838e881b03741c58da3064a362c1908d8d04620c6c6c788fd064e364c06681071b0a042c08482bd199a1b548d08d97081a22c413a438b81ba0e2c6c78315062e36346c5862f115619bc36a90488cdf18bc45580dd0716363c18b8d8b062a363411894c901ba0e2c6c78107063204243b680cd004e12e47ca91e28c5f041c6c280dd0716363c18c8d93062a36341e683171b1608c424b80cd057a03d4013905311060ad40dc873b0e7a0e3e315850f1b310e2e1c78d970716362c06e80cd004e0a0c259438f8716362c1c78d3100ae041c6c280dd0646364c18e8d8d079a23f424b807d057a156c43188d12f3623f442d97f72efd0e3e0838d8501ba0e2c6c583231b260c746c683cd1b26361c21a88fd10b60a346c4438b91fa125c06e80cd020e361403e82bd004e0e2c6cf855d071e34c43178d9722b623f49da8d8d063e24546c9462f91fa1b7c95189871b110e3e24b805b020e361403e82bd20a241344319001015e0e3c6cb86df26ae40c400a80050702129c81785d102ee05ca1c7c497020e361403e82bd01ba03340858109004e33341c78f77093b5fd46d0438fa072429436a80352fbd0e2e013838f0aa2156c6cd838b1b2d0e3e137805b11fa125c06e80cd020e361403e810b02120af40138ccd10c62344800838f1b2612746988d87138e1e546d0829b1b123ddc8b4449d892e016c0838d8500fa0af482880dd019a009c24e8d972e665dca24ec5eb09610e3e47e80cd01820c7cbad8d8d1b4208c446593571a620e3c6cb4497820e5d52203d7330c950e3e0578ccd2e0217ac6d08f75097103766c3849d1b46101c06e438b8bd63d1a06ec1071b0a07dc1c5862f1b3212746d1801f015e0e3c06780d101ba362c02d807d057a03d4013802510c2218c816896b276a1dfc6c6873b21350e2e1c58d97071e009c8ad438b8c5e366424e8da3003e02bc1c780cf01a20e2c6c980dd1b16016c0838d8500fa042c15e80270dbe156c6c381f710c6125c4b5935f0e761dfa317c49d1b46007c057838f019e03441c58d9301ba362c02d81071b0a01f415e80f5004a155c3178d970dbe361c0fb886110c6125c9da902d12d6367c6c68db1139a1dfa317c49d1b46007c057838f019e03441c58d9301ba362c02d81071b0a042c08482bd004e333431784b90daa1f9c3e386e91b424df4ba992e08c5f12746d18557003e02bc1c780cf01a203746c5805b020e361403e8109057a17447ca8d9f040618b443089690cdd125e02d807d10c659748008496893b007c057838f019e03441c58d9301ba362c02d81071b0a01f40858109057a03d40138025199a205c40d87c71b3e080c24e8d990aaa18b44308865205a25a44938db10cde0f242e8862f059636349da86d50f1d18be39d86a309ea513c2268d96893b1d349af438f81ba362c3a7838f1b1a08c42a4838b1b26016c0838d8500fa042c0a782bd01ea02bc3bc8d970ada159c2b78d9f0c9e36646d182030c5a1cf443188651ffa18bc443911d2002249c36c90c1093a368490e873716da42746474779904a366c06e8d8b0e9e0e3c6c6854900b6041c6c2807d057a1de46d185710ad6367c6cc82030c5a21844b48f888ef308c42a481071b0a0af49ab86df11664ed448e82030ef2367c22685691b3120963a7838f1b1a1524061838b1b2603746c581071b0a0af42b090ef0ac6365c6d18d9f0dbe080c9da474f81ba19ac3a797d71a611d3e6d18d8701c2363c52a8d9b0ac20a5c8b48d88871f041c6c297530a9203746c5805b020e361403e82bd10c2218c8288865205a40048268927071e368c3a785670abe365c6cd86df2ede1de62a4973909411d3e0838d8500fa0af42a480dd1b16016c430902d10ca249c1c78da320a2413443190010716364c07a80251b3218bc16583c91b62367c2b68d970dbe113424b84a08c5f36646d1854900fa0af402d8865124e4144826886312d61cec498849d0c5a367c2b685631b2e366c36f844d0ef212842bd84f0893b1524013801909ea))) (q (ReplayFast.packedGroup 6 0x5e4200fc66b003e09ec6cf849d02ae365c06e8d830c5e34c47cb8d868cd7055c6cb80dd2f02360a317c1572fda365a00fc27b1b3e12740ab8d9701ba360c00f80af1b36158c6c380cf03f203bc69881812f0209ec6cf81111b0a055c6cb80dd1b060af407a891710be02042608d991b2a190c7a4449d803e02bc0688a55019e158c6cd427b8222361432f862f04f60e04012849d1b160c8c1448ccd021e043437d931e84f712746c5862f064603746c1820702ae365c2ee81111b0a043c08682bd01ea0094666912710fa247413d905d00fe02040078d8d1b32129c1ed86d5231a0a243a9839d0f8d09ee0ab8d9711fa19ac13d8d8f1076368a317c49d1b16055c6cb801f015e364c317877501a2295447e8d9b1b1e437c18b8da304f620ee36b96428eeb364c0ab8d9701ea03746c1862f224e21f448e903b093a362c10385dd022236140868059057a009482e97a5001e3634253831d0daa0a243f583a68e9b1b549c9449d893a363c0ab8d971076368c36f877502ae365c06e8d8301ea0c5418c8d8d1b260e343a691268eeb03746c1877502ae365c41d8da30dbe03746c182070bba0af41c5483b893a363c18d848f1076361a247c1111b0a009c012807f010236342478d98907712746c7831b0cd603746c1820702ae365c2ee82bd01ea218224ec0dd1b06081c0ab8d970bba0af407a88fd1b0e20ec6d1849d10c3599c48b449d804a01fc0408d8d1b3212743a89696907723f406e8d83040e055c6cb85dd057a209636f838a893b04446c281571b2e03746c180f507920f6c6c9838d224e22e48e3448f8ad61d4416581c90a1d0e2e8f0965b094d04461c5848f1b4604446c580dd1b0607fc03e81571b2e0af407a801f015e0c6c335849d019e5edc0788d311b0e366c0c0854d2b2240d44128d9e893b123c6d180dd1b0607fc03e81571b2e016415e85490ad615c42b288651b32367c6cd891d089a1774b9c849e871703746c181111b165efc6c7838b0222362c0ab8d9701ba360c24e8d9310764e8c69889a91b0d20ee6c788fd10c112761c588fd0222362c43081571b2e03746c1801f015e15242a680cf1b3603bc69893c91b0d0e2e47e848f1b4604446c580dd1b0607fc0ab8d97057a03d401380cd064e0c846c98d8d071a0f341c588610372154c3158d990f12143a247c1111b1603746c181ff02ae365c15e86df0ab6127441d8d8f11fa123c1c688871b2520ee24e81571b2e04446c586df01ba360c18a8d8d2f025f6a24ec1571b2e04446c586df01ba360c24e8775af7e09ea24ec0dd1b0604446c597bf091f055c6cb855b01ba360c0ff82bd00fa04446c586df206109ee0ab8d9701ba360c07a801f015e034452a80cf1b36158c2af8d9f1be23662088c1571b2e03746c180f5003e0094057811104f6034452a88fd1b36363c18b90b921be4364144855f1b46367c1c082931b32368436b8df084f7044413d80dd1b06123c1918d932fc62182247c07d01ba360c0ff82bd022209ec0ab8d9701ea00941448381093909ee0ab8d9701ba360c00f8025015e15242ad85590a9a368c6cf8d9b064a436414480cf01de233c6984111835a09ec191877501ba360c0ff807d02ae365c02c82bd1076368c088848f0ab60a3c69889711b2236244218187211d20ee41d8d9b035a09ec191877501ba360c0ff81571b2e03d400f80af0de215946d080cf1b0e431407788431a6221cc0c09580907706b413d83230eea1b5406e8d8303fe01f40ab8d9700b20af42a6883b10ca368c48e86f11b421314b9897d48eeb055c06e88fd0cd6363c149811084f709ec6d0877511fa5fc23bac0dd1b06364c13d8da10de2368c31781571b2e156c3ba486182ae365c06e8d830eeb01f40ff80f5057a1276bc0905c84f7364c0d681571b2e03746c1801f015e1c4c08883250cd609ec2a4854d019e366c86280f101de361c4218d8f1a6221cc843818107025ffa13dc0dd02ae06b43898111064a19ac6c181ff00fa365c02c82bd01ea21847bc862f26c10446ae897210e0e1f04088415782ae09ec3178d9284f703746c18059093a333413d87751b1622c46c281ff057a01f437b8da10e06368c14187050daa007c057937d119524162b08d9a919720743be856d120a033c0688864916304340878342910f0c6418f8d8f1b1a23f49da477581ba360cbdf8156893b055c06e8d830eea127442dd7e31b25127624e8d310a92007c057885b019e0c9cbec485b81de05ac6cd854f1b3d1dd66c380dd2cca360a24ec0dd25021dd405680b70a9209ec36a80dd1b060af407a8027212212c42e881551ef246f46c586f7093920961c697908eeb009c2a480f5016e03746c1884310e605542e884b08cdf03746c1801f015e19ba13dc02704f612ca337d16501e2364c85c838d1b15189e01a8a551f86160c6cc8511266509ee06e8d83057a03d42a4856d0ace15846cf8d991b36081c0408a5504f6245c8068d8284f703746c1856d2ea2367a0abc0dd1b060af407a81570a9215b42b385611b3e36646cd820701022954ba8905c82af03746c182bd004e006405784b10966174436a827b1b36055c698877501de361c03c81f9050605dc8a28d8a82af189c6c788fd004e12cc36a84b101ba0af46ce928102ae3de442491bd1b161bdc8968da08c4f09ec6cd801f015e19bc07889b121be) (q (ReplayFast.packedGroup 6 0xe741ca8d83208a234447783c511963634bcf8843109221cc44e902915fa4fc46c248cb887223f4b3198010e365dfa45cd7a3034501ce6c380730783065c6c84073851636240198d8701e2366c03380d1003e0f04792829300e636340358da11b46538c42684df2fe6360c49e8a0f20ce367a1e0d64301e2366c6c38d912f9e0e041458d8900ae034400f80af09be424442188471f060f046c1839b1b2610ccbd8956700e6368a1e0c0d101e2366c26f828b1b12424442188731b0e36441c0803329c640a46c68d85078208ec6c98341249522b64568d90916308ac87f8d8c915b363c456884911da1c4c03380c1033a355c1c09737208d22b606893b6910f0c0c47e801f015e211c83190910ef205dc940838102d921f622788fd2e76161c6d0879b2806368a430cd95006a1374bcb8fc3246e366242fc84d127a210c483854b1e9e3654942844b21a213c4b028da29077132c26b980e8eeb1a74368445b8dde3d3ca01878f0e72116c3af86d08df7473c6cc46eb8dd61bec6d0472b8d8e0a7a37dc5651b221cac0778d310eea362c6c78d870872007c0578d9d035620ec6c686fb218258741c097c890771cac07781ab1b3a15946c88d310eea362c6c78d87032e10e4060883b0daa1bbc6cb84cb18022a34c0997d5088520ee0d58d9d1b2234c46c381971b1e10e47ae8739053e095c12f86c705863654a6584d715191dd66c78d87032e10e406088fd0de20a3c3c78d890e76423c45a88431e4a3e0c1c097cf119e272cbcc472b9b22363c2b280af1b3a1cac0678d9d00be01840328d31034e4a046cb84cb139d1bee18188fd0df51cae47e82ff064e0c841928d931b1a362c1c1843121821bee8319025119a210c19882cf1b120a6c698819d2122135c2658d951b2e1bd622794028dd736446ce8f5d0dd6017c0308d31034e4a043fc89d48dd702bc088466f80c2019c47e8d8f14aa366c05680ab01a202bc20890df136243643358da31b2e367c48d86d720025ddcacc8005006609d46c4828b1b1518be47e8d8f14aa366c0578067082226c46cb8d832f024a046c188fd1b1e29546cd80af00ce10444d88d97099a02b405480ab0c5e367c86c80631b161b6cbde97bb094118be9408d8311fa363c52a8d9b015e019c20889b11b2e1334056862f0cd65cc403186db1b1518be2668919123a3de442693e7000601c2208cd3111fa363c056801f015e0c6c18b83151b46362c6c686d9209222cc48e84111b2e1334525903d0ba205dc0b79280882334c447e8d8f0632364c31783c31b210af600f80af02de05b42e885eb0702367c20889c1115a0f2431582bc8c5f360c94088fd1b1e0c5c6c583191b260e3418d8da30db20c546c69049204a210c4578f7914aa366c054857502a61744001807109b2501c6ca43c39a621c4c31782a31b160e0c47e8d8f14aa366c05680d1015e018486f8da30db25a9445788b3204a23b448e898d108619ac19c8d9d033a1fec270807107861cac81e802d006a0d943578d971b2a09b4a508f508cd702bc0688a551b3623f46c790df1b4626c40678d970abe09c42268d988c5f23f46c78a551b3603440578063062e0a2c14890b921be26c46c48d310abe368c6cb80331b3213342268271123a2134bce8070893b015c79293fd1b1a362403f830b006640ba247c4312fed09ee832848f04f63632247c5572fe208ec1918081003e0ca447e848f051e3c941cd97951b0625c40ff8d85252a0f6c925922105961d8c17e448fa04602040578ccd0daa1bdc37586f51b2e017422684a712e21744be997e51b0509ee39e827b2fe10af60e98d8484f74964c064271899a495a0adc0af00c658546c688431246033c85c83251b1e368c3ca85571a89055e0fe929e822303c486f40dd9b0e34c40c080dd2f2202b405b8063021f1c3c6c540dd815e5a046c38d311b1e03742a480af019e043c6c5881b119e364c21a8d3101ba060405680b92ffe29f46d08d890de242547929788821f4f24bc840dd864a0c9c6c593c91b25007e666802702ae365c0888d85021a043c00f85490ab615642a98da31b3e366432191870a1d007e0ad827b1b3e007c6d1848f093a19ac06e8d83057a03d46c381f910c1007e0ab8d97003e362c36f827b1b3e056c24e866b01ba360c15e97e50715056e335801f1b16055c6cb80dd1b060af4317815b0df6368c36f97dd1b260c6418f8d8f1b1a3e2c8248d9b1166247495393151b323d246ca415b819a19ac00f8d8b04f6367c0ab8d9701ba360c07a80a914aa23f46cd8d8f0cde0c6c18a815b1b46363443d86df04e11bee335801f1b1603746c182bd01ea0c9c1908d931b1a08141c690cc8c5f19ac00f8d8b04f6367c0888d8501ba360c15e80f50c863664040862f0df6368c1938d93040a42ba37dc62f0222361413d8d9f0c863664315866b003e362c0ab8d9701ba360c15e86df2fba4aac6c9873d063e3632317c0cd0cd609ec6cf80dd1b0603d40548a5511fa366c6c7866f06360c540ad8da31b1a21d4492862e803f09ec6cf801f063a36341928da300fe0af418b8d8f11fa03746c180590646364c1028865124e18bc06680f5015e361c43085d10cfd18be0888d8502ae365c31586431386366200fc27b1b3e04446c2810f021a03746c182bd01ea0094666849d0cd6007c6d186fb091e0a241c0905d040a) (ReplayFast.packedGroup 6 0xa340c58d88866f36446c983851b0e07e40a7819b1b42362c1d186db13e250042ba8495170d02ee6c88d8703f202c46cd80ef11fa0ca40cd8da100be02bcbb180bb1b160a8485f86db0712261cbd39030817702bc02f80ef2ec6361c1919617019e367c2b2933b1b4502c66c380b11b16364421c80bb1b0607e4b3383370936365a19bc19b1b421e7c47e8d870e9e08a444d889f20762344b3189c7066e5fdc6c68d93059a368c11d8f2d24965ed46c2449b8162362c6c380bb1b06599c0fc8d9108720a346c488fd0336368402f974521c6368c6c9849b0d0e367ca468f68893713142a682292a725cea05dcd870162362c6c88439033636843cf801f015e1d3c05d816d2f9e0e6c6c98305138e1cfc4698d97127a1534bf540bb8e9e361c0588d8b1b2210e41468d89033636843cf88fd02ee367426d87fb0176365cb958937127623ac4c488d1078e1cbc12683368177066c6d08d9d09b6361c0b58d9f0a9e07f46058a0d141602ec6d140b1833636843cf8d87003e02bc18180b11b061d3c24d8d97066a234c49e8d9d09b65cec5078d9f0bd605d4703816e866b23f46c398170669126e181854d098a1b6cb9d8937209a418c8a740b1860623f40cd8da11b0e07e40588d970a9a1314b4f40b18e9e36740588d8703f20c0c02d819b1b421e7c47e84db1eb221e46cf40b19b0e07e4181805b11fa066c6d08081016200346cc84570ace367426d81852e7624dcad090630ba2446c13a419b9b0e066c6c1805903f2126c6cd8a55053a0a5414d8d8f1b1636246c896672f0610e41c493c3115e418c8008f79113a23340a98981066a002c2bb886289375e1438986eb1b46066c6c18d8701de599c2398d9f0aba0a6c6c481f900b2017c05788fd2f060a546c58d9107124f0cbf490631b265d8c828419b9b3a1c4c24d8d9b0dd6368c3bd8d9108e6367c2ae89170ba2361c0cd8683053a363c4c097d1112d260647e978e922f361c0fe891588e6367a24dc77b1b0e007c0578ccd093607f40fd81f71b3e364c6c285eb0bda365c8538d990ad25d1c321850703a60f6499b48ff8ad64f923bdcd87003e02bc0b78d910ef623fc6cb8d9b214e366424d8d87015e07f40fb8d9f1b0a15a4321867e91ff1dec6cb801f015e05d47038d9d02ee1c4c6c3829b0dd636246d184731b3e07f434185d3053a363c47e8439045245a444d904d282d1dee00f80af02ea36740bb8d8700be05ac6cf81fd0936366c2b08bd108725e1224dd7850e9e5e0c1948d8714aa007c057849b1b2e364421c873f02ee05ac1148d9f112e153c3bd8f6d02ea366494f9795088627f23bdcd871b2210e40bb8229112e25940b58d9f0ba219b239fcd8714aa007c057816f0bd636746cf819b0a9e274c4e8901089373644b9c8d870872429c6cc873f1b2a1144024854d00ba1d3cbc1805f14aa007c0578ccd0936003c3bd89711b46225c499856b045216040bb851102de05b43d3931b0a0d1d3e6c3868b1b39126e6c38439214e366400f873f1b2a017c02495a304561534bc180af09364134831849f0ba205d41c0829504e6362a24dca551136126c114473f8976361c8538d990a9a0174bc18a551b3a1a2c6c8819b08720a541148d8b1136225cbb989712cba368c03f86d5302917a62a684bb2221176e6cb8d8b0bb63624116978b1b464d5c83188cd1b0e605c75445db8606017452a8549003e02bcbb68da30ad615c46cc8d9f01021134b9c974f2cba218c4b890510db64004421904d1b42127cbb083810e9e5daa1e5cda30ad636642b88d9f2e721134040822b00ba29542a4801f015e09bc119823b1b12363418082cf2e9e17a4431905127d21e7c45d904d24b2127c250873f2ec2176c2ec85dd1302360c1e5971c91df363c3cf88fd0ade159c6d18d9911de08cc11d8d8924f63632477c5671b3202042b68d9f0ade368c3cf854911fa007c14488cb10be34c46c38d91267610e46c180bb2d1a27fa42fc4df10bd232e10382092f31217e02b8081060e152494d90a5250a00b42278f708eff10346cf854f14aa0a2c6c48033117215bc6d182931b42137c3c9862780de213449e974a881b15b445c8d9d09ba15b40318057015e33346c7885f097217442f58e1b1b064a043bf8843109a211c439893d11960a2420683811b0a056405b8205019e364c45697971b42189cb118d9491972954191831d064a364c6c68da3040a01fcab3485f889e365401a84571b32367426e856d14aa01bc7e1879b1b460c9442f48b9815e01cc85c440b8792471a1d0cd8d1b1e102c6c983a11b1e102c6c9843507825f3c1c088fd00ae019c00f80af1b22110c80a828511722a1454883cd1b0a072c0ea82231136227c47588d111960f12205c3c12f9e23f400f839b073a0e546c18d9108725e7c1c080af108621cc0a984250815233e1428d8f1b2210e41e097cf070223f4033801f015e233c4778d9307360e741ca8d8303465e7c5488843082621cc205815291df0a146c788cf146609f41408d9108720f04be7805700ce0ffc18283a108860b0c54882cd03465e8c7fa48cf84fa0a046c8843907820e0447e88cf1b260c141d082c3059a38f484a88cd1b12211c475828f21220f1438f8da087430f04be7838111fa007c1e48359238e23fc4818847208a5e7c1d08d82919f364421c83c12f9e0e0447e801f0736)))) (q (q (ReplayFast.packedGroup 6 0x463a113c0710176362c05782bd067a089c6cd83351b2e463c0558d3100ae15242b685670ade367c6cc8da301020c447a5433580e202ec6c5833d044e366c21780ab1a62368414c8d89006636442638a052efa367c424889d1bae361a15ec811101a02ac69880711b420a646c480331b2202ec6c58335019a15241138d9b14aa0d1c16682fb05520af46cb86df0dc21b742638a051b465df413b8d9f0ad6210c4228d992046241c4518081089a584c6d388330bb217741b388670f62265407e8411aa2e18b427a42bd9b3629542a480ab1a6215b42b78d9f1b463674019879705790f0e15e8d9c866b16446cd8811101a02ac69880711b420a646c480330176362c36a80af066a365c0328f4f2176365417d84d3068e5df418c942c866b16446cd8811101a02ac69880711b420a646c480330176362c36a80af0dbe131c5028da32efa367c88f884305f6408c85d91cf00c236646c185dd2c250c7ebe58d86857b1374340917d2ef909de11680332efa0944453884a844f02bc3758da30dbe5eb205dd64300e302ac69880af00e21b5405d8d8b00c622e41458d89044e365c36b8da302220af2113c0ab1a621dfc48240bb80e202bc36c86db1b46365c18d82f680e301c403080631b06362c05d82272f7e27ca113c07101761c4c9bc8a491b221fec6ce40bb80e2019403180610e2650aca3a80ba82d75bdc019900a817701c403180ab1a62362c0308d831b22061c1c481a7139101c605d8da30e2602ac69880af04ee01c46c5870b02d642ec0678d8d08220c648248d93115e409448089691086089c05597f51a6101c613b80bb1b4602ac698801f015e42e419a8d97099a0f0c6cd855f1b321134138891d109a0a141458d8900660c7c038862f081705dc0b643c394aa0c7c39443358a920c5c00f80af136215b42558d9b1b3e0cd40168f71050e4cb219ac0ab1a620c5c05789b11b36137c3c98a550c4d09de0558d31015e09dc6c588b9062e0a2c6c48335063e365c4d8877f1b350cd60558d31015e18bc33781771b225b3c1cd83c31b250c7e0558d31006647446cc855f057b147c6cd42778176368c0558d31015e0c440b590bb019e363420883192092364c4579025120225a442182771b2e156c0cd4277815634c4bf080ab1a62089e8488177057a4a020b5c311015634c405780cd0a9205ac0cd8d97136215b42b38d9b1b3e36643c984df2e9a5b841018209046236146c98d8d07b64a3c1168d888337133441a416b815634c400f80af0c5e19ac337891b02ee40048a6816c817702ac69880af02220c6c6cd80cf14aa15242b7856b0ae2365c6cc8d9f2152020448d904d200247440198d890516362c73790491b2636343c3928f11220f6c1eb939c8163406c6c140ab833636846c3805f015e02c46c78297052236246c88d8b017602ac0548a551b3604446d186d926b222bc480816b13620c646c98383303505ae0588d8f052e362414880af00be02ec52a8d9b022245a46d140bb8162363c14b8d890522362c11680ed033636846c3805f003e02bc05d97b70a9205ac05a90bf06220c3c6cd8da31b26505447f85712206365c6cc8d9f098a113434384a11232246c4b4900104ee0e04bb0866c82d7066c6d080af0162363c05d97b70a920a446c58d8700be05ac6d18111282a15c46cd8d971b3e131436d81fd2cb905ae0cd8da1015e02c46c780bb2f6e15241488d8b00b60a5c6c48d870db24d64831816b20a207f46cf85630ada4e2a0b5cda11b161b643b68081146636642b3870a817702c46c782911b16066c6d08d8705fe0c6c18c83151b46364c6c686d903f64ed42a8855d122a366a058c19b1b42361c02f80af11fa02c46cd80ef0176158406782ff044e368c18f828d2516362c6c8817700b61b6421c891702d65fdc6cf88cd11a2157483191df10c50c7e0cd8da1044e368c3ca805f0162366c07780af0176158406782ff11fa0ca46c38d89063e362cb0a8323050636442218d8d05e610e448b807f059e41644f18ff30ee62c5218fc19b1b421e5417f88fd1b0e1b6411682751f1a418c16788cd1b1a271c18f8d92844f066c02f80b11b3603bc05780bb0ac2033c19483250542361c02f80b11b3603bc05780bb0ac2033c1938d9303f610d41928d8b0642363411882ff003e4a2c6c88177070645c41398a3f1b0a22bc0ea89010317102c0e540bb8162366c07788fd1b0e017c00f80af1b2e062c05d83351b461594067832506420c9c6c58d8d1b2601fc1189049086a07ec9b388af0aa6156444e8d991b3e089c0ea89f51b0a45c46c843358176365c0588d9b033636846c38795060e126ca3e8ff102ee11cc6cf8d9103fa0cd46a5898089370a344c38d8a817702c46cd8d97031623f40cd8da11b0e02ec0bb82211fe2365425f84490936368cbfb891324ad126e0cd8da102ee3fc46ca84bf031603bc02f80af0aca033c19283211b16363482488b3123a50843048d9c831703bc0cd8da100be02bc36d86d71b16368c19290688177365c05d8d830162366c077819b00be02bc24d818b00fe02045198d8d1b32157c067961506421c2a24dc5591229062e6c3818b1b2610d402e80ef11fa066c6d097ab11925fdc6d183378aca16420c5c0ef033636848778da30dae1e54183855b2e860cd205dc8fd0652361c6c884390176364c2218385066e) (q (ReplayFast.packedGroup 6 0x1b6c2668f8f1b32473c6c69049204a210c24b4071892600840378d8b060602ac69888fd015e5da42ed84c70a9a368c41a86d500e2363419080cf00c2360c05d80c701021bea063c05712e2414485290b31086418c002909102a209ca05dc205018e364a038c06f1b1602ac69880212ed2368c24985db00e2364c19380bb018e460c6c140c7840e5f5205dc06f1b1608c403f854d015634c42638021060623f402b801f015e25c482890b31086418c2e8909104e605dc0a880ba80e301bc6c5823100fe15340558d31098e008418188fd00ae007c057807112e24144859884320c61744848827302ee0e3405dc16f1b0501c62a680ab1a62131c010806f1b160c0c47e801f015e08146c1807104e622cc81288432c0e4244003817702de17448cd407180de0e3c6c5406f80420ca40558d3100e20c946d182711b3601bcb9f8d9680df09c46cd80710646364c18e8d8d05fe033401080ab1a6201bcb118d95006a134c05d406f80e20c946d1802104e2366c1918d93063a363417f88fd015634c46d084df00de0a0c6c4923702b501be03f805700660b3c117806f1086212c83288d124b241ec063833108061dc44b8427180e20c746c683251b46008447e80ab1a6209c46d0879504f6362482c80c70e761cf44668d99108e52cc8e28d9484f7008403882711b42056c0558d310646364c1928da311fa0a0c91b8d911b2e123c26688d12169056e1198021015634c4038831d1b1a0c946d180cd00c6007c6cc873d02b647146ca80550056113c22a8d970eba133436b8283187509c6038831d1b1a0c8c6c983251b4600841388d970dee48dc13d8d9884e301c418e8d8d00fe0c8c6c983251b460bfc01088fd015634c402b855b04e20af46cc94b308a2148c7a4873b2c16122cbab805510c6362445d9258857b01c41918d93063a36341928da3004209ee47e83290e7a0a3c6c88431116909c603883231b260c746c682ff004202ac6988d95006a130405dc8fd015634c4147806f1b2236244258431059e4e7a038c063015e01c46cd903f1b3209c405d8d9684e301c46cd8063015e436a05dc0711b36018c05780bb21ae367a05dc0ab1a625ccc2a9808100e2366c031802111fa02ac69880bb1b421bac6d1830704e24294019980c84e302ac698801f015e232c10482071b26360c13d816d108605dc84840bb889a008447e80ab1a6202bc06785651b461b5c3ca90b504e223444c5891d2fee1cb44268d91077e4242038c063004223f419480ab1a62015c05780bb1b421e7c26f80cf0a9201c44778d972e8a368c1e585710ad60a246cf8d990702232c04082bd1b060e6c6c895fb1b250af62ee89bd2c26000c48e884d044d01c60558d311b42008447e801f015e0af46cb87030ada159c2578da31b3e3664142827f02ea01c442f42bd8daa02ac69884df00421e7cba28da30ae215ac6cf8d992152413449b8a0f1b0d09de1668332817702ec6cb8021065202ac698973f0812368a063c3012ef502ee01088fd015634c437b828f081a36246cf80330a9e02ec6d1879b078502ee05782f680e3081c6c14021818e366c6c7802100ca02ec0388da1015e0a641498d891b1609dc42190252f9a4d646c68da30ade42ea13bc0ab1a6200cc83b977c818f363c0108065017601c46d080ab1a6202bc37585611b4642ec6c6830d0526362c118829904ea36446c490250066210c537402180e236846068021018e365c0558d31057a3664a138d950982365c0388da1018e008415e8d99284e365422486eb04ee368a15ecd9700e200843758da31b4211340b58277a0e660420b5c0ab2e6903f6b9988348043031c6cb80bb015e366c0108d9901fa363485d80ab1a6242a448e884d098e29546fd909081fb00846cc8d971b3601c46d08c0d017602ac698904b215100866cb8d9b0a9a02ac69884c714aa031c05d80af2172362c01080fd2b7e363207ec0bb015634c4057831521760d1c03082df1b0636446c4838902d5008606380af2172362c6cb8a55017602ac69880fd1b460c6c067802104ee36343a882cb082a27e46c942778a9a02ac69884c714aa56fa07ec31101f9031e6cb80bb00e2031a07ec0ab1a622954bb340c7819a031c6d080ab1a6202bc14c82931b12362c01980fd1b464d644599025123a210c1138d9b21b2157c6cf8d992eee4a9a113c4c72ef903f60558d310066007c05786eb0ae2366c6cf8a551c7e131cbb0838102d502ee0388da1015634c400f80af0176362c14c8d911b1200cc11382bd1b2e1b7c37086dd066a368c375911f1b360b3452a84c70a9a281413b977d1b3e210c4229023204a241c45195fd1b4e364c1b382e10ad63664040844d2c2620cc2ec85dd2ec2219c3d88381132a03f4860841085c31b7c6d1831b0daa02bc666878f0e761d8c80b881305c2363215ec22700e2368436a82bd1b3628b47a89695246e151495b93ca857b089c0558d3100e2368414c8d89006602ec6c586d5057a15242b685670ade367c6cc8da3062210e46ca844f096a19c483b808114aa02ac698801f015e33348528207040608246c18d851b2617bc2f3974903a60f642e490dd0f8e144435d8486887315cc2698e131f86112cbbe876f1086241c27842bd815634c40388da10532362401980bb1b16364436a80af1e9e3654269977d10864094afe8d930632) (ReplayFast.packedGroup 6 0x363c43b8d90804301cc002400f801a360c6c98205000a03440558f331a6100360558d311b0e0f0403780b11b16031c006830f084a364a006c0b11b1601c4812806f070243046c68005018e00843f8800f1b0e03440558d3100ae09cc0068971143a07dc7e3400f800a5a2c00740c78162362c038902500de0e048608d8d12ca00140078d8701e2366c01085d101a202ac698928f1b12462ca09968b016a0c446c98da31036367c05dc6870cd902c60378005001e01ce0558d31050a01ca037c0af003e01bc0b64071908600140078d8701e2366c06880ab1a6200566ce84dd1f89003e01080ab1a62363c00a8d970bce17bc2f58d9d1b3e003c421893300e2366c2a784dd0d0209c443e8d9480e3001406880bd015634c400f8ccd1b0e0664848908f00d620ec6c4802d095a3f52007c965004200546cb85eb1b3e36746c7800f1b160c0c0558d310ba2001406880571b0e07f434181571b3219b4334855d0c56368c91b87811f2100566c7800f1b160c0c01085d100e2210c811902502d602c40ad8275002a128a058c0ab01e60012038c0ab1a6200140688d9d09964eda007c021000a03440558d31003e02bc007816d0fe20e646c8807110865e74bcf407180e2365c0558d311b1e003c00280b11b42133405d88ad1b3902ee057801f050a05b2058cf83015e007c0b68d910736364c1478d891b3a02ac6988381033a272cbe78d8680e302bc00f800f02da0e6401087f1000a030c66685e7233a0d0c259400f9b1e008400280c1015634c46668165001e365c2f385ef0bd636747f28d9f0512277c36a86f71b4636842ae83072f821e54ba0400f82ee001406880ab1a62003c421908f2195003e811802102ca05dc6c785d1015634c40388d9f0ab2003c18383011b465f146c6400f815634c46c79065000a034406080af0162364c00786d51aae0a3c792828911623622007c5592046001406880ab1a62015c253800f2e9e25c2058c5592046001406880c1015634c402b820912e21d3424e40718156007c833406f815606aa010c0ab1a62007c05797a902dd00160558d31004201c46cb80c71b3600142b6856f1b3e368cc038d9d09ba1a0482f400580e2365c0378d8b01fa00146c182051b2602bc032926b1b1a0af442190252c3a3642002c0b1018e366c05d80711b2e0194010806f1b160c0c0558d31003e02bc0ba8381057a210c81290c104e609e46c680050daa597c89080cf1b32365419084391b450af605880c71b3601c46cb80ab1a6209c46ca827b889e12c2058c0c71b3601c46cb8065015634c4010806f1b1623f405780b11b2649ac6c6827b0daa412481288431b3a4934895427b8162364c07e80c71b3601c46cb80ab1a62008413d8d83040e367c6ce8f4f10c109ee2e880c71b3602ec0388d9700de362c01088fd015634c42f58d9d1b3e493426e86810cca221c6cc89370b0221f494240b181fa01c46cb8205041202c207ec0c71b3602ec0388d9700ca00840378d8b060602ac69888fd015e09ec6c680fd1b2a00d42698271214a210c040800d204a3664139856724d60e3c6c940fd80e2365c227827b1b1a031c6cd80711b2e019401080af01fa12cc93580cf0962364c190899e81fb031c6cd80bb00e2365c010806f1b1623f42b785671b4636643cd8081057a12d436a80fd2eb2364a15ec5d1004201bc6c5830311fa02ac6988057017601c46cb85671b320204432896d0ada367c0638d9b1c8a367213dc0c71b3602ec0388d97004201bc6c58303015634c447e805700fe4ed495690510daa25ac42382711b2a113c91b934d1b32368c39e914284e300d4269977c833714442c640fd817600840378d8b060602ac69888fd00ae007c0578ffd206200141c0838d205e102c6c140c780e23d346cb40bb817603f46cd40bb818e367c010806f1b160c0c47e80ab1a6202ec49a8d9300e2365c03285511ed2368a07ec0af00e2365c03280fd1b46155c6cc97d9207d03f60638d9f004201bc6c5830311fa02ac69880bb126a364c0388d9700ca3da2063c02100de362c18188fd015634c405d89351b2601c46cb8065015e153c2ae85551b36368c6cc8327207d02ee0388d9700ca02ac698802100de362c00f80af199a02ec0b6816f0702179c2f58d9d1b3e153c2ae85551b36368c6cc86eb08ae40fc27083211b1a430481288432c0e47140168d9521ee260c7a840bb80e2365c03280ab1a6200840378d8b11fa007c05781772f4605d42f58d9d1b3e153c2ae85551b36368c6cc86eb207e138484890ef064250b2038c01f015e01c405b80bb018e17440b797a302e901c60378d8b00e2366c0ad8021060602ac69888fd01f9056e36f815a818f02ec030819b0aa6031c6cc419b80e2366c010806f1b160c0c47e838b104a056e36d86eb1b45031e0388d9b015634c4057903f2e6601c46cd802100de362c18180ab1a6223f43258da30dd60c8436d8d8d209222cc812891d1086128c0039606817701c46cd802100de362c18180ab1a6223f46c180bb0daa031c6d186eb099a066c2ac8d9f2f025e441c696a1115e40947bc88432656000cb0340c7815634c4010806f1b160c0c47e84068177360c010806f1b160c0c0558d3111fa015c05d8da30dbe156c4128a331ffa40c44b8800502a24f1a05dc0711b3600840378d8b060602ac69888fd0dd6))) (q (ReplayFast.packedGroup 6 0x171c09b8127095a4ea215ec2a9079d011e0288047034d0ad6407918884f319f49114275804e00740a1427384e6045c08c8acc84e72ba408a8b6080c7018c19294628327157c293850a82fb2bec08a8b7e82f705ec6fe8e29032635220bdc17b1a82061c705417b82fa05ec6b1427187d210fa11dc20f2a2508ce1ac8e0484130a4c22142058f7a1f141d3419d8f964e020c5ce2109a635d20c4c6a30d3a1ce20b5c0f11eb5056e6a3818882b30d3412687a10556279c0ed836e82af1684a51415387ee0d5c0949226821f1d9c36840fd87f247fa079d42908bd03765bd81a2818f36bc23c80bd80561aac16080b989fe45e2057c09d018203ac2c982c4815700ac79384792d4d02462a2807381d60272038c7c30f760e92037c76704be58b2034c1dd208500b61fa844080430e0c207401f8a9e036428a862d036e222c816892710aa13bc003808c802b038c8c2400f889649ca006cc33148630dc62240058ec2470a001c52d256100060068d830042216c0078d8b001a360c0558d311b0e0604000800501a2030400f80af00060a2c6c4803323d201ac6c68843047621cc00a8293068a4984bc6400380420e040078d8b001a360c0558d311b0e060400080b9000a03446c780f3060e0c040018da31b1a365c3758f250dda1c4c36a87011b3246fc9b497648043003c6c5800d1b0602ac6988d870302000400280d1003e02bc0108d8f01e60c1c18083050006368c6c68d931b2e1bac11d84cd2122005442191011b0900860078d8b000200346c18005004236348f48728804300846c9800f1b1600346c180ab1a62361c0c0800501a2007c057823b002a3614acd90a2804300140788d9b001e362c0068d83015634c46c38181000202e405a80d10626566c6d1806b10863ec49c8401587b64a5492581d30caa0242007c00d1b0602ac6988d870302000405a8005017a007c18190bf06220c3c1848d8f1b36368c6c98d8d001e36141ed9295251e07546c485410d0e5f52007c00d1b0636441c48001000a02f485f8d9b0606363c0558d311b0e0604068915121463de401988491b12424414c84df1b41000e00083051b260c046c683071b460c0c6c580b9016a00346c1800501a2030c0558d31003e33343818f2d072a0e746c8950d030e1744bcf97c71085000600080ab00e2001407980151b32361c0168d97001a360c698800f1b16000c4218873204a3db491b85d10daa5ee44d74015801a360c05585570aaa0052001cd87001e362c0068d83015634c40c08071000a03cc0378001005a365c068806b0042000c6ca8f51280e1b542e891bd1ef226ba007c00d1b0602ac698818100e2363c0378001005a365c00280d1001e3624119828f13be36446d08da300d2367446684e121f9003e0068d83015634c40c080711b1e01bc00280d1018202bc84788431096419446880731b1a506c0078d9280e7212c4688843124601c46c7806f000200b46cb800501a23c9479686d50dee368c6d0879506660b347d3873b0eed01c600080b7001a360c00280d1018202ac69880af01e25ecc6cd8d871b46153c03881811b3e362c40d870f1b2501be000838100de362c05b800d1b06001406880ab1a624a04807406f870200b46cb80b7001a360c00280d1015634c40378d8900e2366c0788d870302423c85690450742210c93088d110e605642e890c71b4201cc6d180b18e064a42039c00500e2366c0788d8f1b0e00b46cb87950aba271c6cf863b1b2501c60168d97015634c42a785511b3e368c381840c80df0a2c6c380ab1a62233c1d04069800a0344b9b97f6805b00346c180ab0a9a156c2ac8d9b002b368c06e8d9e8003601c0068d832fca0002007c22f21fd000600080151b1601a40078d8f001a360c00280d1015634c402b902f005a000c01a8033206a36546c4838100e501a6002801f015e01fc040807d1b1a36646c2823b07b64a5492581d30c7a024200ac00d1b06001406880ab1a62361c0fc8ff8801f00346c180051b0e07e40788d9b01a202ac698805712e2210c00a4001801a360c00280d1015634c46c982051b0e0604087800d1b0602ac69880050002363c6c381811b2603441458d8900663dfc035800b3005000600280d1015634c402b800d1b06364c102800120a2418c81d8971112e210c00780c3004236540388d8b071a1c3c8188779056a01bc36a80690022089c9958d970ba24482038c00f001a360c6c98205015634c402b800501a200044b8884300423654038802d00663624039c233000a030405e80ab1a62007c14486d50056568c2278d99051e365c7c78da080e300346c18d93040a02ac6988057000a034400097fd205d00860558d31006a0082000c00f1b2600346c180ab1a6200040058021108621cc6c881871425008600280d1015634c400f80af063e01aa007cd93001e362c01080711b2a007c03f8d8d047602046cc8005017a589c6c4800b070200346c1820501a202ac6989281215901c6010800b00020e040068d83040a001406880ab1a6201c46c780f11b36361c2698181256601b2038c02100fa36140058381001a360c10280ab1a62007c0578d87030210d40a9907910f60754481818a80df00346c18205000a03440558d3100ae007c0578d9b01e2361c6c79087086a47046c297af15f900860068d83040a02ac69883810042) (q (ReplayFast.packedGroup 6 0x20045ef49bd935e0fec1f683f3105a26f456d882d02363f3c49f89491f7e22545dc868983663f7c34494e8937b4adc2da83f319d926be1fb83f3135e481a4d4c21d135126be1fb920e935318547e4472f91ea23e44a1889312c23f3c397868329d126761f9899d286d24868fd8fd11241269683791ad07fe3234a6094f0933f486c636499d8e6a1ffa4c3c5a1130d2636adb907093171fa422789010965261e2e396b5130e5aba4c4c3f31559261e22795929307020c2a24981ab264dfa4bfc785238525b60d985991f820f424b5cf5508ba17da4b4c0550d8e43d249dc0e10662352c1144935845e08b474449339f3e49b2491d3711f9d045e4918acf022e04545b149239562297c08d8a7a92370fb41fd891a82fb05f4563492188020f422f9c5a90be5247664f861518ed246e40889168be717cc32349178b5219cc75887e92df90c2e187830b1d0d17ce2d4923b236e17ca48acf2505120c94b0549138f7e17da482d2cd06dd240e2d486732e1a592c3f4887b236e17ec98787812899240633d927c91ff20a44138c7e91fb04243ce48ef893a1932475c10d03a1234e4168c56919f049c09b802a919b05749d4427783ee09da37dc6a30df5147e0fb851e881700d420548cb898a5ca2464c7cd2e4922ee27d91d88cc7009433146038192180a158c201056122e62a98d4e916b03c419b48b38a9a457a207c39b081d22c638197ee915f03c488f48ad8cae54ea453c6a32d71227e069967491171fb4b1e488782fe586a43fc5d32c3121f60eb961090f7194490048798ebe45d243bc20b1fed219607591d29077017caf9479381ee430a0dfc3ef037d1df62d494c28e170c44afc4663803231e2301c41d2a0517a6300860287230ec41c845839eda501c2a144a58eaa1d6c2b78a28839b16847e991a3039908ee321823a894301447ea427781aa5c6a128c143028e014c91c422783fe5a1210cc2d12d0d02a605482191bc502a6331822d26ae409442188b3123a418c36f83110ab600e406c82271ffa35940548ee7216e0a747604219845a4d5c459891d0dbe17a47669063119a22ac4518311048e09bc10c8ed90a5a160c357827701d212942508007059a094213bcec1053e03943cd82772b99086611693571166247436f85e91d9a013c3319063119a24f4188855b089a42a42528d651d82039c0728ea921023ff410c8e588cc708b49ab88b3123a1b7c3b6826f092601ec0408a331bc63b6438587332dde3b742f48ecd0b07013c228852d0915128636f9359204a210c459891d20c60c442ad85e91d9a1294003844d044e3b646b28003053a378c77380d909421314b2e44a58dbe4d64459891d20e626942628d65053a3b9a250c83b1d9a26740548edd01e212942c184a1089a3b642c3c55f284d160e0fa8a21099a1c8c6b28291052e3a6473a822d00724d6445588a304a20b4c757831521b23b940fe8e58894b02d43be40a9815202d44ce89370f2613146f385830b0e1284252873b0a22145433184471db253d4772486181ae4e9a42fc20d24d5216e21d881290ab190c7b5483b897e5cba0c5c18b1c42132c26184bd1ad9062e0c5883b09ae133c6b9483b9de613746b5418b83163bd241bd3871d9d20d64908f1a90671f143de94b70c82257a412c1511c5d1fee1f494548f631ec459b8fcb16f91ec659b87df16f91dfe1a78fcc8ef71cfc91e477984fa0ea23bbc281050a1e3a3bac7eb28160d6421293528ee7044ca8d4771850a0e8a3a7c61721191d3634a846d28a61cfe96289448317062c77f42f58ece0fcc19f82f48e5f046c0ef472d8d6a4b9c36e47298e522d545bf83b516891ca63948b9107762eda394c3ad0762301a387c70f019e19e4b49470f8cee45da380c67503791bee3c091c30eba1d8c172461b82120d8a300c6010c162aa2300c6010c1e186c60846019532180454d46ed98422acc60a8aab0c1a316a375c6570b8d1b862fb80ff2ab1067e0a8819e8dbb0d341b746718e6e4de2337ce87079a3a3a191c323051119b611888368cd70fc474283768cd357340d14667826206aa332c75f0ee90af68d7875707fe0af2325c6731e3d18ee2d4920c8c5f4bd45234627807611c4b30808c8bb709344ba88d72dea1ad22ecc345088915de0fc82248aeb06049ec4559832244da2a0c1912245147e0c6961e85d30d349d840af8d3a02e43b287751b5e08d402682e9015d13d63c5881c894f1c5c91844a38fb2252c4bf914080cb0194a67449d839607441078646801f155c007449ba33a12c224bc01b004a0512247c0250052539c902848c88e704ec09494088893014c8aa44398e6a4de2218c11b236102b6312895312ae408c44d849f016e02b411244178ab21a0c2e9849f2de61892208c7e71041103e1088323085910362aa86830ccd102e26b8e6b20c242c2204c191226e401c891440781f2497a201c2ab16c90f2e08293ea87875f9c1d143c18502105cab643a18e864b1c1e7419f822a0ebc0cf887f25c50e763e795050f8d0e3e5a8838e85f71d6c17d856b269500360068ca307161c9438f8ca08717328c1c58ca8871f2e345b9438d8ec24e321c5c6af1946552a1b3c02905860b2419093fe866b17acaba431fa5de1ad218ec0950ff90c0e1fb950506f90bde36786d30f86203c1be42e189024fd216fc3f106fd0b3e2d0921b2d6a) (ReplayFast.packedGroup 6 0x5fc0bd91b71c9603e400b83f707e200f41c09217029e378401b81db046204744348881204a093c448840f00c23ab2158c03701ae0b44216424f83b603e476291671d5a4a341909344846346dc72581db006e395c0c68d63052e0a6c75f8ee104623b1415884351d5a2b6c94683210f2a3b8a118c891081e3ab48138e9680c3430474b403d802e0fc41fb817f07d605ec8db8e4b06ca382c01e8025004e04241bd814f1bc2018472b81911db901860ed803701f20474434888104623afc94780611d5a08448b38ec48463076c07c8037023a21b442988691102035c216808d05a2144475682e5251a3ea41908e971d8a3b8c02d82011d6a15742ab93471dbe3b5c3159636807b05fc1f5817b236e392c705803d03ae395a01ec01707e205ec0bf83eb046205dc01e805b13ba276c4ec8e970802103c762423182da05c410896bc807b005c1f883f71c1605fc1f5817b236e392c07c8365007a0dec0a78de1006e125408e842d10d221b44408231019207d4108928d036a3b141e68eac846305d40308ebf05a23ab411a928d1f520c847628ee304023ad42ae855b1dbe17ac7674061a51e3ab48b392711d8900f600b83f107ee382c0bf83eb02f646dc72580f906ca0dcc1aa8e73007a0474434886f110221240308de11082358cbaf8ebf2b663ab48b38ec5042249c2030ce0b06ca05fc1f5817b236e392c07c8e73007a04744368853002e0fdc24a824f0859005e705817f07d605ec8db8e4b00c20d947ec837f06f20d5c19a8ebf20aa4a3c1458de11d5a3a5c01b81db0462016c00b84472a6d005e07c807d1072005c442886f22ce04747628177042205b224ac0d51cad0cd61bf825d066910b607c81db22910cd67ec837906ae05ec19a8ec5042205b40bb87bf0f8a0dfc705817f07d646dc72580f906ca34340a796771bc23ab401b81db01ae0b448a4433586f20d5c1bf8fd91c1605fc1f5817b236e392c07c807d06ca0c1410089af029e378401b81db01ae0ac475682e5251a3a5c064832100b605b47718177023a21a4436888112e2477442981b70ab63b5c046862b303a3b3a178d2370fda17d20bdce0b1c5203dc1b28e5702f207e40bd82f11bc1093e1f58e7306f6416c16983551d7e56cc756417b866a0fc41fb8e5702fe0fac1b288411ac6053c739837b242e0d540bd80c1017e03a4161842d1d7e3ab47628435049d05ee19a83f7029e0dec1ab87c30f7e1f1472b817f1082358c06d81a31022203c7058e2902f20fac04e80a305c2013c39f8ecb0da205ec0eb8e4b1a7e08344fa882082f7382c6b1803102fe0d9452d817b08d629620a7c17f009a053c04e43359c1638a472b817f06ca0dfc19a8de1009a053c12e809c866b07e40bc80f705e300dc0ee80d5023a4024436889b21150b9e4cf81ea829f05fc72b8e0b01ce358c0c6803101d23afc06883eb06ca053c71491b71c9603e40eb81f7023a4024437842f086a21247629057081e3a5a0a7c0c1017e03440748ebf1cae382c0738d630062063417883f1029e068c1738a57151a087c54e42f183f2382c07b83eb06ca3f641bc91ab1c96075c804842f086a10b476242e781ce395c70580f71ac6063401880e91d7e034406180bf01820fac1b282e71d5a01fc18082f11c96075c08e886f10924992178c0570396009c178884313390bc60fc887312e256ac2e8849509623b3a062cd3f11d6031432988bb2a0905fe435886910860fe41bf825d06f20d5c92781d507d6382c1b28e57133a358c02f829b02fe3b8407395cd2a6e196c0f783351c5203dc0bc811d007e3b2c1788f36866b144443b92530c5613ec2e88edd1dae0cd476784c91171267601880db031a01aa435d24f03aa382c1b28e5710d6358c01880db031a01ac4229005023a03dc07c8e291c9606acad4486ba04a0fe41bf825d04c60de41ab87bf07d6017c146829b02fe3a5c77095cd2a6e0d9c75690490daa200c006417b9ac6382c714817b01ee21aa0bfc3f906f20dfc1f5836503d626947058de10f7e1f140ea82971d7e26740bf8edc935f09741bf49a59c52267e9ae8876933b03dc06b80371a1a0474434886d10e6214c04582d11d5a0b94b3b8e9723523b124c4c5d11e2a30c43048aa281533ba473a8edd1da202a474c48b9917242f4b094921882a00b248fc7c50b4a169ca9b80fc92373c5455b8c250c3e32023f1c7bf0f861c2239fc54327f614f2271c5ff1f46247c27145c18e321a54b47449b80ee0a7a248c49b0e2110dea5187c1242510ce302859b0cc225421dcc3fb1312124495b94991312246c95b8491135e26741f683f3102217045e58c8d036610dc1dc8b8d157a1fc44c38c6d2982046c21988f511f2250c44989610b7e47f48f284630a2e020c27291b5189d10ce0d9906f07fe10cc4108fdf0cbe53e4446443790221cfc21b8113133d10de64681b320e2235446e88f1112641bc21b8fde8e7f32340d985b5023657ac49088d511ba2ec47df88f111261fc44d245c1906212464d7899d1312246c1fd83f30b822fa456c8bf917ea1f8c4008bdd0b32046c39f849117e51cfe34a8bd50e3211ac39f85be8b83246c1f983fb135e26744c489bd17e22b5c5f6880117b627045f58bd30d2a046c308871908d61cfc2e049c1937a246c1f9898917e21f8c24849bd93120fcc4de882d180d26f641683f3137a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c26f3d6a30b91377e4488ddb8e4a2dea6ebc829192d374e9888571285d36c65b883bd1575369e4148af69b470efc8824d8b9b1641c26d0c12d0055367e1a2844284e3104c1384ced904e20ac5fd4c29895656ea19dc57106751e363c6878b019d22464138890971b0ffc1d049058b2e046c48285bc88e730a43938c92824b0fac1a98e5f04aa09845c687cf0796367c67684730d4604b40928d989b3f0f2ca4a4d9d901a171a6cdc5ab19d936661a983e91cbe09847cd83eb020205126cbc32907fe00b26cac1792971247e48f85c8981714143aa42f185e217e213fc27f18151e1619f965328091e0e3c18785019d2df65be91c29b1b0aac6c6424184820b221eec41507d21fac98883dd285d364e34b88f511ee25dc46189950d6e279c28b874687bb0f749234d9185564952253c34b094d363e3e68faa9b1b13b42cd81b3287e18da4adc95b0c6d067e10e8609033d362e0d995269b1324042f84d87ad32207a6c2c5d91a7908c63b0823084a35aa41284341949e0e8a19cc3390682033a6c1c67b019d35de1a692fa9aeb2a343ae4d599ab235d428a85131bb535d676485191bbd35666f08ed70a2e3b2a6abc345019d13d63f4867b09e9353e02781f2830f35fc0c38e329a9b5694b5e81d29a97003439c8ee69a930a8c150804901da01e2248c7c10f8a12426a2c20d03dd125e24b837c940f20cc5034d41868a30e251cc827185d028e07480a2939728e44e546ab94721aaa515ca39145521ae51c886a9a7b28e4af1440f9472103a200ca39080116be51c85ae939b28e44e644a19472128248fca39123d233e51c88ce919b28e446644a59472129242fca3910bd1c3e51c870e859f28e4167430394720c0a247ca39091d0f2e51c83ca9a6328e4a044ced947254fa239ca3908e50e7651c839c999b28e481f4ca39472496a650ca392c4d044651c8110815728e40554a639472298a647ca392e050cee51c833a98f328e4ac34c3d9472422261dca392d9930e651c90d4986b28e4b494c3394725382610ca392bc1304651c9640837f28e40df477d94721df2606ca392b4509ae51c826a981728e4ab74c01947254125f8ca3921ed2fb651c953686c328e41b04beb9472455a5f4ca392409286e51c8a1a97c328e485d4bdb947249aa5eaca3923b52f4e51c8f6897a328e48b24bcf947243625deca391e852eee51c8f44819f28e4067402b947200aa5d6ca391e4d2e463549500971b0d4caf74b87951a47e24c1c4e513052df67b6871096f73d745b6d6d716cb209c4fc47ad849a046c7e78945129225e446f836f06e21eb4a394b6387fe41ba5a8c6a32bb5248e08c83af12452cde47a83ce95b320b456c4b1b87e22c5619f844495fb0a14453499b869e1f5c4cd4adb904e310a56cc82f17a92b5e0129510959f5b144538f550df52b3651c880f0bb2578a564c7e7255d2ace4138c1a817b11e424080bc9557121499385cc818f28e406384811b5d2aa605292ff0096173254dc0a525fe01343324a99849a43b2547cc1d2a8630e205eca39091659440e480bc951b28e48704a859472551253ec789103d262632987612641246e4c4891a940f281c3234a6f88364af252ec6730be9296e3c0931e94b311e437545ef8bde1fbc25c4a57947204ecabe4a5581fe05ba527cf0702dd292e34c9262832f35340cb8e229493061c0c18d58948f099c3b3957e94870fc421f49138f8a244a51fc3f5088903f609f80fd0f8a172251cca39105a293a519c597084d1dee23586950ef50b7604482dc945319449144a218a9a127a509c62b0a0d283631581b6940b07f411249ff827e0fe4b5387c506f127f63518781277905664b9897d11e2231c46f815893f320a461749f3adaa30c24f8c80d13b5278e2cd8d3c9197232c6be96011e01277e1f88444827304e416f83f1257e06aa4eec28f2df5276e3aa875b064259f24ecc3ff087d232e6e988cb1aed27564168bcc8cd307bc0f992530cd1274e4138bc893a31d9423f8657279d273e32c85ce939b1f2ca5792a493971f34ab185c3094127264c585f6938f2f343918bba938730d46539443195d267e3e68d2b1a590a564058444847f327c9cc8c6a80bf0124b6c844f052a0a3402f899f1386553c25980cd051208f411f94d1091d270e4e18049052a0a3402f87030e0a271c2b6881c938f113c4de87052db212c42d089c1024e3f9401549c380925b642278295051a01e40618f7d096612c437e827f023a27064de921b1a6a20349cb848a937b123424489af8eca4e5a4cfc049133e01e4024827d089e0a149a7954f0b5a564c90449a5904e30f24cfc44f00925b6402f80c321ee12cc25882870dfa16ba4c0c4bf2e4d23ae77e8f0509763c4245ccf031e1e131478c463f979e2f9c2ff8be088bb18fc2b4845c912320a4649486b8fe217dc9bf87c50b5d20e641383cc8d573c9c2e645af97ae574a27dc05d0ab6413a23ac5b9007e11d2216c65f085a1a0c5d6442d885a38ba24ac827177910b63438e1e881f1f1c200c5b10b5e00aa1efce3924da1b421ecc53923ad0f367948c9f191217f463b439b90fa57144ce43738ec61aac15d8756866b08341ec8d3e849f3f743fe42318f9a44620bfc41507d20f7a0bdc9811ecd053e30b86131635047602f80452d9101861cd8322807b09cc52e811b14f1005e705836507d6) (q (ReplayFast.packedGroup 6 0x49226dfc7652431290e5218b37a51208440d4499b869e266c1558b369b73158c2b2931e85bf098409a82de9b6306ac6b5814a8e2f324c38b8c969b4f209c6d34d97823636e26c8c3f3162935ce2b195de9ad706ac07f81a89a9f1c4c3de953d1759300e1a58b829783084c1088820873718b41cd4bb98cf221ea5c7c7d728f11c7e3e9871e96a72e3c1d883b516a52e3e5c783bb16852e9e10a843e973f0cd4106814d06f12a265aa826104aa2a22380c7010b520704a524b778b5655625b2c7c506ae55625aac3f923320dfc09d8c0095130fe452b8c0106f1291e5e0860f1511125e1aa849693f31eac35b49a587ee291a3eac34f1b211c7e3ea87d7174d1c6e0af817a814b1c7c05289a50e3627e238fc0a50e3e1c9c6eb4b0987fe4af207ec659027e3aac07e85c90b4e2ef21dfce1f245902960528b7a84ff1a6c74440a5877e01bc3f9943729961c9c052827f0863188c30e8aba84ff0efc218827f0feb39cc90e8fe908bf11f41aa8da084ff029438983bf08621a6c744872702ba117c3f3882929b236c4584824729e6121423e87f504fe16ba3facc9b17922cbc1558c4d0fce19643e685a109ea0904a5a8b77191613b4759445f814a1c4c1df84310d363a24393815d10522cbc5d78c9b189a2f24a6c8db115762bdc15592e50112236c7da88c3035a06cc16d8c8b048e168c328845e814b1fd41df8431014a0fc41319648814b1c4c1df84310d363a24393815d0cd220a45978af7175e326c6268bc929b2022415583b116aa0994ad680a51b952d56389869b1d123b9497f8de28cd319641fa8fd3026619a20d8c1b11b7e35ac2688d72962f560c6b184cd1d9d2ace2d0865714b21fde467921a8863377c0378431156610c4393882918d510c641389f90862377c1318b5508621c9c30b882b0fee2c5c6018ddf0e2653cc9cb876529ce3dcc16492ed17712d6e3b2938296af16b45de4b559bbe10c41318713272e1d942c494f307e20ddc1bf805300ca50acb7389a0935f098c4d74431955a1fd45b28727086226f64148b70886310c43938ddf02ba1c4c41487f7137a091c584d52b175e2cbc64d8bc928ee0aac46d88d5118623c416b8d97227926f63f387cb29e64e5c406876507ea54acb3489bd2bd2353a218c727105210c45b84afdacd21222218c71302ba377c39387f710521a6c57e824716122bdc626846708612c26b89846308622bda57ec71329e64e5c231876512664bfc57e834b259e046c57b4afd96122b4c5cf808902360002548c34d1209298e1f8847389ea36121dfc725105211ca141c0c105062d5a13cd44116e905763898ddf0f961fac0ae8a910d3a1d7c43c95bd090a2fc43e394971759057613c87eb1bbe1f2c3898a910d3a1d7c57e942910f25afca4b826314c60d743e3815d02160efc1d3415d8d3a1f2c3f5815d14c71d7c34e87cb1d610efe20d8425077e209c4158bdf17ca298c5aa937317712a465ad87f31c0650da1dfca91077e2d5438d8b529c071fac6d1c41b1c06361a1dfcda30e360efa742c47b2e2538fe02481aa82bb0d740ae4e3d88565dd25adcddf0e261fac14282790b5e1fcc6ef869b0e263c643654a93ac1641043c385069117558c0a245af8d364db422794a8856b0aac5a542799bbe222c13c82b504c62d6a15ac88b1bbe09e43898b5b056a16bcb554a91877a0eec531ca910e362a4a13ccddf0fe61c4c4458ebf04f238fc78d848508fa2fc46d586c114c529ae3398651261d09e678d8ddf06ca1fac3f9871304f22d3453586c1104e1fdca1b943d1d0a29bc01e4a6b8fe6377c75f871314c750dc6e9841b235e1ddc6a445af88f638f41cac5ad1c8909e678d8ddf0f96298c13282570d8216bc3e28bf1089e4c1413c867b072a2ab2531c1651e36377c3f98a6b090611ec531841b286d29ae6ef87f30e263c640b28a6b00a601240d14e3d8eca38f278dcf1b101e58e45564f1b9bbe1c4c36986cb0f861a7c75487eb02d20e9c20d8aac9d1311fcb89488b9bbe1f2c34d95710fe61c4c142888b1d123c664078f0fac7250da5bbc67323712d6e5bb871b16b52dde5ae871f16ed39ce1318e729e0f0f0c0d14ef38b4e3aa2772c7130d9e1b4c3e0869f0d42203446785cc9c7f261c71f880d2b793b8e190928c9d934d048db44018802191a760c33f147d0deeb688c6b0c422aba15ac2b506f53afe3f887cb0e261a743af942910f22bb4b5f94971d633aa46508ca308a60d644ed43958e260f040678077068a367c1ca82a49d53099412b802a9d131c4cb16949704ca00aa742c7cb1c1a558c93b94d50d9d39ce38986cf05ee1a7c3508da09cdf0304066858e847f187411f4aed8f961a74ab843a9987a1b2a0d3c41902c20e8a0aec15d07520a34ab181a695cf2bb4573437b8e26525c1a882631ea61b341bd869f1b4257a2722c7f12bb138fe2d092092b265aca71ec7130da611ec5f4417b8d3e05ea71cd1970a7d0efe1df83bb14ed388e1fa94aa8bf716842fd4e21a81e15a470f47018b521c023acc2430eb1387e2d186511c3723bc080864c82df05bc1d44e13975a1f1a703d575236e5c62702c7cd0b461f1a211c0450b9910862108423019d37f61d283a90842460a0b7c35102de03fc1bc4da1828236826fdc44f294d37c632b8df10b92171c23c88ce9be3195c2d28bad119e12042e74ded825a) (ReplayFast.packedGroup 6 0xa2c7d3800d07e209846ef8d6b1a6210fc0d48b371852460a7d3cd7f22da37ca560c56129892ade7ae83f10e263e3472f918906fe0d247d391631c4201147d58e7302b6109e5518ac7156e2ac456087d90b2e109a4d6c6990ede26b27d5c3f11f1a0dfc7d39163008a46247108f5d1f1f17a47c78b7a9f4f277c7c6829d1f370fc47cbd1891f2b2cdc21f416f87e20d443f783a5083205ba7c7c15b0d0b2b1c3428ab082df0d443f7816e9f1b0a644ef4f7b81da11127afcb35105a2cc2650d07f158d096e650845104b61232796c37911fa068a774c031005e000276cc2a5064610f2465c37f008a458a0d8c1b111953b0e029805506fd3abe14d866a9ac336dc9d24d5f8ada09ea58bd28b00f205041bf46ed962e1bb241bc8371abe4e546b1461f88f23cb2306c60d0c3e181455b460d957a18346404a33a63e207c20f841514652a162c4812d8cae0fc42d386eb0b9211e40968ec3150931a66348d6309863582634c4cb27592e7e2d383f1243a098c7bd85c7101a48ba5adc47f0b1128ce7b6856d077e19fa376cd671dc2131c76946a78f861a9435382439b420de20b9c24302e51a1655b8a33157d109e34c876f18d10c0e2359459263105ce1f8843f0dda0c0c7ae841f083605cc72c8e2b0d0a20b42134685956e320410e8aee884f2af40a88bb086073d745638c892c763884aa48bb684873d741818d2b07e2532c3428edd048630c457c8c6d19022f2c64f8f1d0b2e10fc2138b9f192a39345ad81b31919090e41682428d0b36e47c54243ac76532c69583f1188a2bec5db8c8918ee2f3421f85970fba0d3c5cf8e4d036632443428ca904862d6c76e89518af2315a342c6972a3d0c0e69594cb2c760c0c6188c6d19322ec46408bcb193e1c747af4303905a1a12121c3f10b123e2c3b28303019a157c2b282431db23ba439e8eae8d0b31146568bb7191231dc5e686990b2e12641a78ed112a25a543428edc9f1753142224ec7992e31fc24c8c2e9abf3b1c25d8d5e9ebf1a643b787d9069e165c634c499135930b62b68d3c98470ddc1bc80511ebd30666348c23183217f46164c6998d247542ff8c7c98d3469c6344f8988d64f1491e4f7b8d8e117c72f47f5988632bc1f889c30e3a1fd47398caa9eeb32bc7b5c82d1939389e713837e9ed315ec7b444e388ce138a7b4c4670932138a11fd399047e306a7b3cc3d17e236aa7a2d3cd08fe195c3b28eab288a0134355970f013a030c075850f1f492abe2d18aaf08a219325c5c35911762fc2192c325103d0fde9e69213024e04dc61e430387ee0c0c133936f06ee04d47a24a5d87762e2a1bec5a90fd22972181c2670ed20df418187c329c90c0e133837d06061f0c8e549178ca6245a7acc5a10dd53d4e3b387cb26e9103e34d840e9e9711fc5144f4588f630025dece85177a2fa27a1cea92c593cce92981a49e5b3b0c1bc4aaf8b465624a0745b78b6e4c5a3d4c36b0f521ff2356c4ad2ab104f69e69213027a04ac61e42738d5a512201ec03d04e62aba794c7652c59360e33e8d8287cf3c9414f4317862e0a221eac3d507cd36560718d948077034c01d4ec38f8a3b0a0bdc69b02f5262e4c5954e8433034c10c40bb8a9e02ea573c0e315cd2fa67428be89e4f0ebc9724f1f80664f5a480c7e9120122ee32988ba8cc7009c3314e858d3e3a1247ec39711f922b62d288ac9dcb016cbb841af80fa06ba167c7cd059d0bee17d875688b715bc22d403b807646025bcc2032c651e4e0188792891f006c247440d83fa1032203c195080d2d4e07097aa802b07f400a40bb83fa02ea010c30f0041007e101801e963f194cb634ae78a9a4582572cb5316f1053e0a78b1e94971f64525426b84d62d5213fc73304fd053eabd814f0c3a2c82309cae70c26181c5724e738e661a6c13194ff243a389e02991629c43593c0b883572429384e39994f2935f1ccc4d74b158eca1b32248c7bd092105b60b683f7162a2ab2388c7ed0f861c44600414d9c3e1424065814d1c4122263f38e1282db2224399869b04c653fc9cb880f0eca05b4b24963f06fe57a4227936b1ce62ab23c5c78b1a79218603d88609337557c1504889911258ec556423f8fe608fa444c16d155a04e44138a6329960fc43f9843f105250f447f83ff175e2cbc6498c9b1792165c34b899a8cf719ec6c2416d82da2ab41a887ef050a17ee20d83a482db209c556816d07e20deca65843f1ff620a455d8b2f19362ebc5e482ab076e3aba0b6caad07e210fc20f8ded06ae05b4a658ffb104e17ec41488ff15762cbc64d8baf179205441db8e268bf72ab43f383f1087e107c6f6835702da0d5478c94cb1ff6209c25685fb0ce6222477288291b4e2aec5978c9b175e2f2464581b3076e4bca78dc18b16f5384e6988e1287f30fe4ab94711895a1c4248fc13f123d3c666d08bed06fd2dde01384ad16ed3b962d0813f2d4e19641fc8a89004e11440f796251a993b0e1aa8da105c23002311c61d0c465b0a75fcebd1dce441c75342b185623b0a6efcc011bbd37b63f385a70f9e397c90a87c704c237b22d3c3f10f8a169c2d28a849d670cfc1534c8f991e46ba6f1c4151b0d037606e865b1bc53ac63f3881d1ce710fc222878b068a308206ec3f501b9103e3f3840e9bc70fd4ae585d901411e661a787989bbf30440128a848ed71dac90c4dcb85da))) (q (ReplayFast.packedGroup 6 0x1f141aa8b7b02820cf41a2824305120d0c7b6850109fa16340d8428383120fc412a83c7050658ec76c428383120f1c152825504c219ac22f806102720fc414185a704860d0c7b696c486871a8c3e7846106861c1405883532cfa1d721e3c25504c20624335806107e20d141e38f6d0486140427e858d14a50f1e12a82610312117c335806107e2169c12186a908c20f1c3f194cb2b650f1e35484611b3a1f3c8e1875b078e0d4cad9445f84ba3aca0c4c66b00c20fc43068ec31eba06249818e5f1ee60dfc1aa845f181a1ce437888b90df60a7a45cc7392b664be2451cbb1111320b45db46f18ec60cfc8e183eb8de20a7a0c4c0610cd618347ae818907e23b0c3e7825d04aa090c2d3845111120fac1bc85c90f7e27c2444c3f10c1a3b0c0308f5d04c6095412180270e721f3c1ba8888911731a460c428d851a2aec2bd8aa48fc73db4620476b9eda4a4449846db981235720b7c28502dd19ae1f880610562397c1aa837f02822c6c121866b08be171423c876a8cd70ac472f83550f7e1f14b1780610dd616245bd818b0c1a0a9c151833d116228cc144460d856219ac0308e5f0f8a1bac2c485c7101a1f0c3688b7b03161efc39c86ef146514962c48f8b0a4a158423042b180c204e43068f5d023a098c542800d0e720ac46bf8b7b2a9e30fa306c06113be0fc41a2828b05321f8c6f6411d823a246a24bcbad0dd5061e6a5818711450ac65bd811d1269090e6008242851b15e42bf8aa6823b3c54306406187e21f3c1b280610562125c72f8f7306fe1f143df87c306aa0114a08888b023a308c0bb828d16361b6c45c89db0a0234f245cc42f0ebe11140068739052256cc45c46db85620fc424b8e5f0db63db4222829d052250aa36dc2b116360fc424b87cf1cbe1f0c03087bf1ee60d5c3e289db101a1d8422288ef053a2b3a24bc68505610d463b1940485630fc422288bb00c20fc419f833d056258bc24b8e271cbe3dcc1bf86650f8656cc8b1801d06a21b6c14482a30cd61ce236dc33d068a2dec643818a86a33db4a53875c856322ec1a8842f06ca098c82a828b05321b6c2f48c9b001a352c1588e331d4e3e9c1c492c099370a6414588a700c1321e2c49819116a333400246db8532201236ccc870db21b6c76a4c879d261b5c74f4c758cca30348204c55890e30348bc4c438b1a15946668d7498834a443ae4c29890e3c6a60fcf1d18ae31dc60f8c9e98333b449d78d6498133a4c2638e96878f0f1c9484adb9eda1bbc4984ac386420b0a55bca8d0ead294e0d88b7a94932a844138aa294873bf477c84df1add26966ad8e7f098e39e2474cdb31bb2294a465c05309191bfe4d08b7a8c33562c5bd442d87e23cb421f43c7a94e1bfc8ce41839cd2371c1698e86828b4a44230406187e201840a288e90c320f1c1a88805085a060c46548e9828a0a340bb806107e210bc1b28c19078e01dc4d28e5f1ee60dfc1aa81a116360b24222829111d21f8c4518caf18861c7465549a58d0a05121e3c3c702891fd663a846718a90a367578804828b01840a288bb0c321fd4216828c832f29240cb48bbac76290a3fac805028b1fd41f8837f134a458c00e8e2700c219ac45d8e73245e12d43b28589031605124d2c3f10fea3e5a45dc2411ee91fd61318241048e1c4c0308f5d194e321c63a8f8918850a36158828c885b02943fa42b186a2061c773428d958a209c5614173904e20a464d414595b63102030c3f10f9e05cc3f980a500c217a40a283510306397c1bf87bf0f8601144454183885e0d94146829b04aa09747338e331dce36641648183114505160b987f300c217a405283f1085e0d94216816d06a23b9c0c389a52a9e3b0c713826304aa0974243848d1b322dec45d8027059226840a281d11d7a228c2998e191ca60a2c1588df2934b1fcc2f49673126b3bf46bf958b09a65a5478848ed8912162422789a0885b05cc03083f1048205b4131921d06a2458c00e8053096a48bc3b285890316056cb39406182e60fc4030842d0d0a397c8c4835502da23a42218323054123a61f8868506fe3dcc0d08177014a1fcc217836505220cfcaaf88b99a56228e6148ee68d0b0fc495f442d80c20f1e1f896e884a71d9423d922e80c33e6c1318173048205dc05287f306ca05b412a81a900c234ac6bf82531ccd018615280610885094e217905505160cf46f98c0922a63afc729838124a509063f9816d0e7105ce1f88f5d156e1a1472f837f0f8605cc8b1835100a601143678f8e82e705cc1f8868506fe397c1aa83570f861efc3e28f73156e3d743e7836502ee04d447686af134a1b3cabf8241181a01944068765093a4bfc7cd81a11846111421f82910fc610bc1e388e710e623a44518d2b0b123084698857104a65b5c45c8e5d126a1a1c2168ea322a2393a49acc9f0e3a3262129ce831be624d401c82529a6339f449a8253007237ac6fa873d1ba123b60b986851cbe0fc41bf88ed1ee6308c0d08f5d02ee2adc69584450f7e1f141f8842f0f9e0d9419e829128fe1f8c0068c299c663a9c1c48ebe98470fc47bd48ed87e23e5c342c26307e24afc7ae88ed0d0a056c1a8c3f11c420d4461146858bd21a1455148ed84c623b23f1c78b0fc523b61f892bf156e06a447682a5088659bc59b48ed9eba34ac0bb842f06ca05cc1e388ed10922adc19e834520aa) (q (ReplayFast.packedGroup 6 0x4a6030812d067a098c2d34065824a487400f812504d600a4ad9869f003a009c1f88061026204a419e834505323fa412987bf16ca0194a2686d10efa569c986412d804e1fb4356412998ea0dd4255412593be04b409a8125003e0fc41bc813b025227b4030842f0f9e0d9454482991b361ffc1458b4d027e54ac947413f9a96003475381871d7a56a48858e5322e23bc2092c12d026a0dd41a983570f7e007c03083f115120cf41a2829904c2200c09281a302c60b9c0678dcb2652196cac64135803e0fc432c813f13fe3b0c1588dcb03e504b600f919907e201841fc956b16aa0dfc09492b7024b1efc3e28b7b169a55645608065095a1ce421640c5804e0e5200fc061256e58ec062801f07e214c41318524803f007c03083f1095a04941bf837906ae2fb2092c061003e03143e7812500a20dd412a84270dd21bf41524125854e1bdc14f40c5803e04d41f88ac1018a0dfc1bc905506ae019429f845717d9031609a812d003e031491b833d067e527c092826304c243d429f98191361049691b83f11cbe05b40328e38818b007c03084af298a007c03084af0fda04b409a83f10f9e26bc19e8345067e2dec067949f018a0ddc224829905ed03160308125026a2dec00f84ad0fda0fc43e787c50f860194b3e853f05ee1bbc93486530cea17ca00fc01f0fd2018200fc3f1026a04b40a0801f06ee0de40288fe90e72018412a83cb0f9e11242f88ed902d6294a00fc06107e21f143df835706aa556416f8ddf02da098c39c8ed906a601841ab87bf0f8a556416f83f11bbe05b41ba80c5003e05ac45a881c803f41541318b7b0e72003416f817700c20fc421781b104b619ec6c0801f1c223ba42808a1103fa36d471d908282db0fc42988253067a1ce42d3414194c60182096c12d026b58ec09a92b700c104d62c489df02da116c0a0813504c20a6423d8b7a826b01841f8837f1cbe1f143df8355050604d460884a91b090a0e8b1801d2b2612cc121c2830be905064ef845b07e2050412a82610486113c14c85890af90506030845b13be0d141f8837f1cbe050460084a91a79116e0b689df067a162422d860d0b4e098c30c460d82da277c03083f105321ce472f8bbb0f7e19ec2f8445b82da162422d86fe8b4f397c15183550511116e5cf873882db277c2c4806107e2169c256860d02da116c13184870af9116e1f8837f2bd215f20b6c3f100c212b4306833d068a12bc06781250fda0cfc2c487cf05321ccc374829308b60dfc72f848716f61c443e281352cfa2d3430f816d289a307c7898ef91d723c2439e87f48c3f49fc3ab8675101a17ca306c6a711920d5c1aa8f188b4f277c1a285890b4e183430c826307e2397c3c597208c33121c529460d8b121ccc61445a787e2018435388c90fda04e45b2457d85ee2dea298ce5f053e0d5419184428a4b095439c8ed880cb3b0c032401f9a8635f469b8d531a6635e407c801e8a0339942638e6089571f3ca24950116ad11ee4d0913105ef0bdc21684e109aa136c6b6445fab1636dc9df8d60884f26d46cd802a878f48dc9a6893086071a8c46442f7885a0bdc26b84cf1af90bde6b884dd1df50a0e065910884bb009c24642418b8e203436840fd9afe38cc7338df31ca606048a9406180c203f41f892bf06fd05be0d2935080c303f403083f1026204ec2ec807881fb3d74030828301fa05bc23d826a82df0a0c12e805507e2018407e82b1091a113c0b7824116f50ac609f861e84bb018407e816f07e20dfc0948be907e20a0c761806107f205bc07e848d16f6113c120c9a10a623cda07ec28300c20ac4131828300c20ac407e94e71f3e199c2f4816f07e258bca1481711d8623b4120816d1a920c5c15342418b12109a0b7c28300c20bdc0b786c708f62d520b7c2f700c2199c08e83f105063b0c39c816f1c4204b4544830304ba0f1c22f82411941117e22a8453004e00a43e793ff18aa1b9c1a98366878f01841418667023a0bdc39c816f1c420fc47618a8908a60c0c01387cf031e0dd45f54303825a1c4c33383f106fe2dec089815b1e6e1d841208ac5157e0c0c55842f780c2199c08e83f105063b0c2c482b101fa1b1c7cf84892c5e05c422782f71492075421789a5051a35ec71780330aea398a17bc28300c203f4333962f1f3e05c40ad42b18562247c243428385060f1c030826305ed109e22f8aa285ef1b3c17b86a10d3e295a1e3c0610cce0a0c1f8962b0506018471089ff0e260f1c1318fe90e6619941a4815b153e59cc21343c785060f1c0c58fe90e661efc230d2512522207222fcc25173a0d0c41243c780c2162432d8dbf050701844ff82830bd20f1c22f83c700c227fc14185e907e23e2c2b08618878f01841e38f3707e21ce45bd8a8908c2062c7b684ab0a7e024c69e44618e721a941f88f8b0a4a15842b287bd0f8a27741bb445f885a2dea1e3c06113fe0a0c2f4858916f60f1c216ca43085a13442698d7e885b35ec26c8f10878f3e342c48b7b03160fc472f87bf088a0d14616927d1a790d0e6228c0f0afa30c2158c6590cb6121a141c131085906265508a970afa2a72030c06102720fc40c485d9162d0626335806107e2062422f82831d860ac49818e5f1ee60a9c1aa806518022decad9833d068a11e44d0967118850a0e0c4845f0cd601841f882832c5e397c1bf82a70546) (ReplayFast.packedGroup 6 0x5cc4dd8bc911e60aac58483ce8d4f34ac77341c58fe650dc3af80f30f960fd49ba8d8f0389126e5e385bb177d10a61fd8f5287c3209c3884355904e2cba16fc11b26264cfc3fe425b8ce653ba122c275029903ce55680f30ece501417a806f067e096a079c0f3117603cc19288250277209c4de970b07620c744dd8da711ae0ec43f9964d287903ce079882706aa0c94122813b155a0f8416f817087c30ec445c882902e6369c0b88c8b0fd2532c5e4847b041a0aac3534355975e18745cd424596e218745ae40f3904e03cc4148c4c81e70c9441280f312760c72079cda71376235c4dc8325104e2ab409d82450ca203cc16f882902e65c2c49d8b71165e325c76380890d3251ec3d792ff13163772122c9bb1256235c4dc8325105205ccb858b71165e322c8e684ed022651ac2318e13243e325c9ee88fe81e7168c328869b0e661f9c70980f31c0a11f42428335021a0d841aa841082772ab419287cb0d3a199409d824529ce3e7c1f087e90ce617cca5b836287c32ab432e82f78ebe1f2c9908428848b04ec556824505bf19444818673140d091609d866508fa12142d0869d0f961fa4a6889cd119104ee09d81719052209c47f860b185d04eea1487330ebe1994556813b05ee539c7cf81712c160fc402494cb05bd05c6192893b155a532c3c482f70cca50a439994e7122a3e7c192893306c60b0c1228049035616243328f9f064a24cc0b88edd031e062217bc13b155a50a4399875f0cca0c9424296b107d2126c28183e12c1625fc48f82df05ee23aa4bfd22d028600941618fa92bb90f863af96b107d2126c28185a3090a1a743e5897f07c123ae01288ea92ff247c17b81a311d646dc0849093281d0bde32885a305ee06a248fc29d00ee308422143e18ca248b40a19563102a5aa209dcaad02760716a65842882770c9449d8665155a247c242847d095225fc1608361082a00ac1f0813b038a24c42ec877c92ff19943e5875f155a247c40985c50952180c54d82c3004a074495a8da6923f0c9448f893b9052209cb8583b116e1247e55683e90cca12a454d8603058600940e892b91b4d24766d98da69237265c8b648ed860a10d449d48eb834646dc833940e91a71fa496b9448893719442d1869d1772126c3268d3f1c0923263e587c50f7e1a743af89db1526141c066967c9177209c11f48b9965e187458e473f8aca1cfa411cc7118be126460d44298ebe199434e94e71f3e208c3c48429058631d224dc49b1261209638994290149208eb058931058603349a442bb85760bea0d8c901036110b60d98e34859310b4164442b8fd603242158d868c1f183c53447ff8f02582a2bec0bf2999117e5bd845f232e15f22facf2b268617d23fac82718991f8e3518b7c8fbb1efc3e2881d2682479c410477d8f121e1c06743238fd2589433983228eaf01346e54749905a31c2388c829165d1c162c48edc8e031074af643d387a6479437fc2a90dfb139482046b58d6a291a37dcc99105a32b237bc82d19291bc64168c888dcf27545e546e3905e2e4a35ac6210c0e2a1a356c6ad17521f645da46ad8fb61f7464246a78366390a352cf4b1e89183e30786210c0e2992307ca670c1e2c9a342caf915d617f4577467595f620b457c466b91a6313a333c71310f2029230fcc7d0c1e2ae230cc603251918363ca82d68a4b1f6429245f38b5251222d3c7eb1c79071e33c81c718b914c624186d08a4b12641584197832e2a3a280c089260d12be4188c6a85bf3c9416f41298252315a256c4ad105e20c464944ad97e620b45fd44ab8eb61d543c4928c89532a4c2289040864b3d741bb4323a89a1c02139c5ad04e50a2614483230649126e40a887a88f73cd47fd881e88b750e4603442d85863ea453e437f8e920dfa214c01d00361e243c382c30a0e1d6a106c1cf041a6022146c67903790626146818887f351140258073013a14f406193de8277141cb3c813a84cf2a34133802a87e32a34605802a87d7126c06743e78fd610a4b6f43cb8b4613fc58f922c872b11ac5bd437facee207a002c7610fce1e040028f6d16a10de623193f486eb1f9c1ba4377803e50da110d49b077d05ae0b5837704422be21bbca9502d62b72122c69d048a31d21bac6a324ce0b943844367ab5207ba1abd23722261d520a9c15314bd0d564fa849c86a755e494443438d4625fc946875a84ab095435c4317a88e151217bd1b722ba084c32442dfab660a7a158c6950dc648fc35a42838d52099e1b3813084c72dec0c5829b04c3098ca4e82611df6130c77b426391d6260477c84c51de9098626784bd1e01086e1f582a6832f065c10d8c6e84b746ec1f34255a50e270a129c2a7062e0a8a10fc76122f22b0c3aa421b88ce11ac628419788d211ac62341879e3a0d0a0b6c6650ebe30344ed416b843a086c5fc4153957a087c54a41418e7a270a09fc0270ca21414477413b8f0e208a09ac5d9184104c627e9178825b2474563412988da31da092c1971ace396c0c08e2c80cb20b4646406190525b02022c2f305fa1d8ca3f401f803e1a141f884451cbe007c1f8837f008a01840768079034219ecb1a401fac76007c03083f100ca0494133815326de2eecab5919916aa113c3df955880cb0494a8583f1088a007c092826b003a009c1f88061177601945de8129026255ac0d18dcb05cd)))) (q (q (ReplayFast.packedGroup 6 0x14bc13981ef057a3e5414e86a6857b1fcc3f48d8309ea24042f885ab0bf2068439c845e84e7079c1398f3281331d844038415083e196c1fa93f72cfe048c0e983930cee13dc75893410fba1ef4224404186121d84403841f1a82105432d83f5085e07541b3846f013214ec4d1852f094e5424012936305d60f443008ee71d9a393472c82bd1cea0a740fb8d470082580c6b244a783aa079c13986011c1a3b9c7668e591c5600fc14e85751ac909ceb1284f51a9a4974139446f882a107c32d83f527ee59fc08094d50726074a184c41f1a8215241a284150cb60fd421781d510263ce494c8d1319ca031c23d8293053a0a646808cf9197633bc03f830900663dfc66e836702ee420c0fe81f71a22338433d925286cf442c1b34465947e07221f0c9910bb61ec45368a79080629da1e8c4f504e50e4e33b84f70a7e4d043de8d7281f7105420f80fb0126031c61040fb8cb60fd407d93f687234af40e44375a532208440f820f06362f3c0e986430a8504be097952085d70baca7e417389fe555a07dd67f020253546d781d2812b072476094bd06ea209c41480950fea0f84b858b2f094e05cc1a585db049a543c36a87e70f02238c46d88d5103e25e447883ff082a1ae41c88393179211bc23283d1227a03ec3364375a97a20a4413831d1376176c0e48ec1165d0b06838877320dd06fe16081be857b3b9c14e929283930c9449d82bc818f1d843be96fe817b168c9069651017a07247ad80eb018d0af615e8aac85830b0461940bd8b4602f42c942bd9bb60af21aac78106e90af619287e306aa1f3432b8a25057a52f41f0c82710525c2caa38b2e86ab0af43f994bd287a5c2c6d3834b0fae1a5cb2682df11b623544bc85b710790af66c88915297a05cc3f186570f9a1d8499083e10ec2093441388292e160d545e4872528ee129c46a86a30f021f9c9d588f116a20af47b6492b828644e248ad4bd0fe6209c6d3943d047e0b7a3f1c3250fc61fd641487f48fc7376c49d831f297a091cb85947711b625e428686b88e4b0d346014721a25e591238bc46d0b7d18763f58781050a1f8a18fc31f15590ed61da83b114b90ed65a783b516790c7e04b831f1121181e110867e863f36445bd8725063e532c5bd861d12421fe44138b2f17923134126846905d1129e3fc88272e162cbc3038c96863f36441928097063e20a4390815d014a1c4c38b8b71165e2ebc3f388a70f0209343eb83b1069651bc137881f28ae235218fc829122a0c94490831f0e02532c25382850836374c0d38d570885129e4958355904e2f2404a824f9276093a18fc7f512420c942538da706aa106c1268089104e325c34a831f0652110a253c4a7125709341aa44a7904e325c5d7893b094d2456414891512425b0c1de831d1376176c1aa4915924220a4a6588271b4e2aec1de8915022a2cb458687d31319248619294bc922b09341de81150bb60dc44dd88db0ffa25e4a974341849a02246de42f78886367c61c428188361fac9888903285e1e2414082f70681240e14287712aba5e4a475c77f1695232620a8ac8917701dc1a282a6917317246f385c71626050a3eac1731ee904fe2d1813e892f11fc24b47af8ca22aba3ccc7cd29a104c635481308ef7169452c472f864a445a38dc7e914d51c4620d93c08e1f1a6c38d43dd87ba518232ec24d1b2518c6391877a8c431f244cf461f82361cba128c65104a248b21bfd3ab25f2201c1bf46178c2e0b7a303c24d094d180e30f86070c422ad22d7d2e7271114362348b7a88530c1caa94413ae2a4cd2200c82700790fc66068400879f57340f542058cca2bb41024097812e2ab21dfc8271052369ca1e82df16e10816242847d1ecd05361df922d247211440a6418982660f9cae681aa812f062404b820508361faca17831b079e5a621f3c6591c450f3e3f78733050a384c6a4956d0b5d0e9eab183de86af168490d8de704ea39140a14351aaba5e4c1d142fb8ce64c4217bc7bb0f86106c1f38d868577203c2224205812e071620d84428313071404b869d0312199423e848517e236ac20d87eb285e4c4454983a70afa084c51541c5812e199434e8189090a11f45f887eb1c09062634e86650ebe025c3f9962d06ae06245a68d2b02ca5accac7820508ba206c4984189812e29bc3af869d012e07140c495b5068a1fac38741c58cba47bc17b4189812e47bc3328f9f29ce025c3af8189009231d41f883210586104c22141899536025c3af86650d3a58b40e28325126616247cf829f03564c449bb979305ca063c6ec818914c238520e2c3570b5219cc98240f387ea4dd204bc32512765c2c07987cb038a1d9c55680970cb23e0204bc2bb079e025c55681c50ece0bd430182cb29ce537a15dc0f3038a2ab419f8920812f07143b380f3233e1fcca1b832501e6071462c83cf0d3a1d9c33283fb05f60aec3e5833f06a23e7c04b923506c600ac4988453304200b21e7c0f30852071607981c5155a1c441e783f50cb254ac3eb8325104a1f2ca5e8827105205cc6268bc919162cbc27682ab10261e642868e13192e1a643ea87470c621eba286c50d0d863ada3ccc603058d1c4607983cf038a0c9491c86552a562abc0d694bd104e20a40b98b2f17921e6447a88d929224b8a1e7c825064a07140798aad297a209c1a5952b0fae08fc38887fd1052) (q (ReplayFast.packedGroup 6 0x2f432b832507220d5c03043918f9a1fbc14286a30ee2293c1c98442817b1abc05e83ca84430e2c01080470d5e088420c83c52d7a0e421e2c4190ee2084c98843c187d21dd2110c38b083600841c58395044201841e092c3064a0d5a1e0c5a10fe20c9435782850726439c45c40619ba601821d2c679262108861c5841b07160e543e6822106b247dc1ee42218d5e08821caca6f07150e4e35183451a821e0ca9a42819b0e10ac1404209841255921c8c739001a04742c481871e210e2e7eb943686ff0a143f5861d13fa1e043b18f6d09220dfa1bcc469106a17021b3d1390916172a175c35d01fe0baa19dc0191bce1f14acb42b5aaa22dfa158cb7f19120f34a8a8afb15222f320b0c6950e5900860b0828702c247bc023816100420c9415a82b11fae1abc006833b105a0de4618863119010cee357800d0e720e2c1b342b1864a1abc19d93790e2650bc5bd876d05622d7c6338b2118b6093429242b18e260c943a4882d16c2317c4118b230fb20934158433b9a561ce40068c7718c23074639833b07210ad60b081a7850a069ca17841b1b3e1e320b0c2b50042058456c882f105a11ac5ee4161872a05821c8cd2b18da30746308c73093215fc49a8f0521e23c421c5cc7708d6311215ac021056a50da1bccc2b16de31ec596824d1f110dd67b685830a890d9e6568c9f188a31dc3088c891dfa0cee24c954f1e090ad63f2880308724adc5bd8713056a20bc4168bf517c618c45ee42b582c20ad49c2897b128e3e8c63f883117c90ad65ff8831192d05862578bde81571fac15a4021aa5247bc0b081372a5202ac010833b0fd650bc20d8dd326220a1c1b38777074a10ac5c5867e86cf0a1498483670dd50cee010952901561f34357942f1ba64c441ee82870eee069c303402182c2049c09b952901561f3401083dd0506099c5f8833a80430584a948fd7008e05dc1c0842f078a239c7c180ab0f9a1abca17841b26220f743c0940d00410cee13e8710804316240c3800d0e723bbc72890f30402008475d82e51d490586a9491ef2a52058419d952901561f343f59639285e106c6e9931107ba0a1c4088777074a4c246d481a71a7e193433f433baa520cec0b0c6572436106c6e99311245a19fc0b08f06867754a48f795291fae011c0bb8381085e0f144738873064a1abc2c48187285e106c5bd82870f024a441c587391e02385c777833b267211a47188efb02c21c8445d877c830f061c64f895118890d9e09b87cd08f2170c5f888cd05d50cee624849918a502ae0558ec10c5e50da055c0ab2a51018633f9310808f0c94a5e8047077a0182175c28528e9011e1928046857b014413640478ff2011a143c3c108364c44097cd9f1b05011e023812f050e0af43f98827105252f4a1e8da719161eb45974287955a0bec023812f155a0af41388829104e1fcca5e943d11fe369c5978bc9049a2a42023c6af057a011c0978aad050e532ca17841b1ba64c4433f8443034e05842d3827d05161ddc783835d063e04dc13342878836374c988867905ed062627c8758825f29bc55640ab826606246f8922d004a04cc1fa812f0cb207bc055827d034e54ac0e94047808e0bac559835b050e3f82023c5a11fa61f340b287f1063e011c397430986122dc2160c5a10f9a55c41608c7886130eec5fb42eb8cae261a160c14311590af68f78aac828b11e49ff84fd02890ad62128a1c84e700941ad827d2b2d08c60d88aac82e71d8432d83ef28d205ca0d8c3250083376c02040938ec2363c04940fb9d62206440d856d2e0e1c1a063cd8f0cb60fd409992bd1a8a0af204cc6772bc9025632d83f527ee59fc09195a481271d8432d83f52996421421f84451e723cec18c841f01f6024c13980250246087c27c8c3a81271d8479c8faf018e2f52020c93b0392025432d80410f9a28940e483f5087e072402080952a560fd4118865b1b1e1fcc357841d083e0af415a836716f606c427a862318422f5418e809313764fdc4c8811302563534b12970d09ca1db4aa687b10132176c3eb8b06836316846c7841f057a10741fa871b0e7206c417595a502564fda0d8c65b07ea07c45ea853b0a6e4d440d842b5839202540208d8f2a56107c15e83f504620c2416087e703920ad451f43098fe61ad4301860f1aee29c2175c65b0a763e62160c0410392025432d83f5063a26ec4ba8d8f2a56107c15e83ff04620b049c282eb022607bcac2837885d7209c4dc88e11376235c57f85db07c22d144758b68858326e447089bb058229dc5a18b670efe2d22160c8f311ae176c1608b0e856b072404a80411b1e54ac20f82bd07ea35046b982eb0a760c2478a82b486130d143c58eb10ada404c41b8b7a856b072404a80412a56107c6a082eb0e3e0ad2175c65b07ea4fdcb3f812b2b0a074c33b84f726810ad6a9583f504623fec20f8d8f0cb614ec29782b52b0a3e6215ac31d1376264446b83f50fe607bc089809905d61db4413951715fe176c15a42eb8d5e1ce46dd42bd8cb60fd409983e703de14ecac293f48083072476080408377196c3b483f5253228943dc81bb1e723cfc04d92452cfe04041398375088109cead2838d103648320ddc415037652dc19d881e81331ec42ed898d162101061c88415083e10740e480950cb60fd43f986af08ca0d146a08309100e1d8402080990a76) (ReplayFast.packedGroup 6 0x37403a829d040a0cfc80981a70196045c13080412b9a0f9c7cf952b0cee074a020c0dd053a20141029013008212b400640418cb62dec06e829d068a0a3c1028261100a0cfc0b680750522404c0d381170a920a5c0bb81d5085e0e64187805b01520d6c26180411a5a3bc43b2885a86b7196c6948eef10b614eca958095118a0262020cb7b053a08140d3828f04c202a426180408153196c776835b10b654ac29d8677012901065bd828f053a0a44102830f052e0e6432d8261100a0fd419f8325015234b4778802110b6010429d838927ee0684719430f9d423a942618ea680b7016c7708f011e163c5c788802107061b7c3858b951769016e187805b03f6038c7ff889b112e418c4b895fd01023b6a1ccce831d02130c73d4117852e0fd408b81a504c2048c099848f1ee211541cc930d0d9a121a1ccc453100a0fd432d8be903e2003429d92990bee188440940dd840a2dec147888b257a085419e8345067e008406e81a886b75c24692428f97a24af2143c493050e0a7414882970db239dc74e90731dd50a1e6b486d70dbe359c1498d5c84cf206c95e42058ada069e0d38d4081bb360c0ba915d003203720d3c3f5174d05b61fa8569174e3502020cb03008215fc2328b9680832edc0208bb2822f06848c881a1079d03168f7811706a22bb4062811706a21fc41ad827d0bf5045e1438116824b35041f541178ebe045c09240c584e2069c338835102da3aa41a88047018905b60108205012e2d341e240c595da1d7c34e87cb0fe209c40108029003a16ac5eb80c507320a3c1e5826702da276c2c4829b246e0e8e4458b7a851f1d7c34e87cb27765afc4ed40c5803a00a43e580c510d6113c43c40c58ebe1a7406287f10a4a00a420d886b0746115c227828f0ea914960158bf10ef113f65a68e0c89ef03e43168b78895f3564b2286c71db614546f244ad87ea07b2253d3d320e1128e08a821d2bcd120e15595b920e111be34d873308d32c5404b446596720934580445f8c261a12224c2370c350ece01083b2861300845724235846a0c94136417382e613fcaad8308888b3db4b4a954f0a791106126916e887317942f68f6e885b1bbc948428f91620a3c33244258a96144c79044238ada564c7be94348833395c72c83ef89ba2dea12ec01904b90f866a88e4b098e39221e8d5ad13350f2e12f8784878b061c38243c3a79a025a1a8c0210fd650bc20d93111ba62dec1a88903096e07141498291116a1bb21e0c025003209b21ddc07927f2108a010c32500410e96ad796b6812302442c441ed8f9607b2134c7c104d22eb2038c7f100e10ad615a8ced17f90ad61d28ca88043008415a8671286d008615a802109590ad68f782b4872b0a6c368438ba4a2597c25a84590c8d0c5e42080a328e20a9a184c7650d3a199427f84aa856b0c5c18482b514710c5e41483099eba0c2415a8c3086130ad47ae94d6856b0e5415a838b06120e5415a815d071600846498b71008e0ef464b8abb285e4c4453782870eda197c57b8c7f062e182c24c8c6b094624fc6cb43a596ea0eec5fd439590520ad21c9c65309fe23ba1c8c3910d423a2215ac38b1eba327c1c58f5d16fe0e4c1c58f5d072a0bec32582b4872b0e2c7ae8395004232a4644943718ee18449888a6f008e197c8e48fb919590e561c58f5d072a0bec33996af05690e561c58f5d004232a418b943687273d741c58393286e32443e587eb2c72532c5378047101e20445e68afb024a0a1c5638da313521a745768c770f3216841ad8aab1436276a1c9c02119510e4674288cf13a1051634e81450e663a220a2c15702890dfe1fb8096824b4c4420d8061024a0dfa1c5c8270715051634e847f0cae0fdca6f8265175a1aac0a288ce871720b47ae8b73286e0e2c20d8dd32d7a0bda1c5c021192a320418b8d2b18da165c9888a6f008e197c57c8c991fb6046c96a431787161faca658a6f062e0d740a6438bac72106c9888061024a203c1bfc2132b9258c21b3c7330d363a14ae74285850a18743c089fd100e4c7c2b6837e834f0a0c0158ea909061992023d31108361fac0d38733008d0d763bd84371de6528a19dc69d07190c5e2d186510ebe1a74702813f15562fc20f6c65b03d90b8660685428583516c35c41e59f660792158c1ad16c50a063c08b5084e70c5c2c4412f836641ba023c771219217ac4814021808e0e2c0108e030fde106c9888701025e240a038c35d2ba9011e023838b285e106cb5e80708443030c27c873f0eb1011e023838b022f50bc20d83a500e3367c3be404780e200841c5804714de3f5c2f48325028e045c8f7942f299604943c0943d1c320ac438a86fa841351744f240719fae01c2092d3111ba6106ca1782090cfd02f613a88ac80e302f41c58021072a01c409287f11b4504963e680210fd6106c1404071824a1abc110841b05f616841428657064a01c4160801d09020b840259445101e10fa110c7ef04e60a1432b877b06762eb401582eb06cd049670183250d5e0a1420d96392612204445c40bd871600840238395044202f41e083910726106405e832523de1faca179311041a5594109963107860a4c14586fb078a2af464f871502490f164168ac7179a2bec6489515043a10b21c9c41901961d8432b83250fde0a14984955d1256110c24082e1009653142a343918836))) (q (ReplayFast.packedGroup 6 0x41407f825d01ea05ec46940f5807209740728e931d3234ac5bd84c90e6e3a72072c053007233e487a844f091214440728e410266052401280f5020603fc712814f0d3626d4ab187e11a563a620a7c1ff089e022c91b84b50966564c88983c71d2a174406685491d36089c3168875110624940dc84f307920b2c97e4149864a49b2099c03900a643d4227848903da1d94045803b19f204cc09195f11aba05244b486c11d3a558c7be80cb0ac2159c2b784a51d2e54ac1e884df25fa2a7a0a4c03b024657c401c805321ea052435d82a282930414081805321ea113c244876519f2558c36686f3289212d2099c03900a643d4227826b091207b40728e4100fa1444045802b02923a64099848f0dea3a7c18781a1053a395439b84231c4a3a2c0a790f11d360164183832d1d2d0c3e3b28133091e1bd474f8e691d3208ac22785110d5e3574019830f1e86108c56092371d363a5c786868107310c3e6ae8e690a22022c745975f114a21346e3893d0a66428474b4133889e3aa2072c03900a643d40808c3d089e12243b280e50cb6079c7a1971681cb014c87a844f09121d9419283de817717442ea84b10ada3a6a01cc0391d2e3a641878e93017638945bd80590076133c26d84dd1d223a746ae85c30b8a0a6c14e86f5077639a47458e9f026639540728551060e1e6c34581f910c2371c8eb85110a5a20fc0408e9481773a6401c8e97007602ec26784dd1d2235742e185c503420eea05dce9900723a5c1878e9306b63a6c340808b153a04cc0d083311aba02ec7b6435ba34a48e47c243319d2a3a6c43d8c272686509205dce9900723a5c26e830f1d2616d404585d10bd63a6c340862512a639544b280ba861f3a6401c8e9709862dea17ec2271c4900e62c4803b00723d3474940398ef63a6401c8e910dd6168417e40399d3200e418781a11fe1085e26583308073148c74a85530a6637246e3805d1d32144401d8e250bae2dec2648e9d0072132c9fc8d5c8073395471281f901aa022c093813303520a6c14e8e691d1600e46e782d510a6213c454903b16a60c041138e8f042e3a1a198d6f1113d0c3e6ae84cb16f50bf67a38e93097a2dea045c08b1ca904b61bd812c8473357426e8e9883231464313408b811638240c88e988117022c6ae8177007657c211ace9501022d4a10cc54b1d2900ee01d8b7a81cf3904b3d8e9481a3206c74f408f8ba63a6201dc23500763a5c74c84dd1aba03b474584c31d26136c74e84cf1d221bd474f83070aa2030c22784b10ba2395434580e71b8e01ec3cd80d1017e46947128059030a07e441f8219224a1454704808f1d2908d601d8e971d32133c74884c31d26030c26d8e9d1e9e1bcc37a881c8433077480c95aa807700ec74f80ef1aba2dec0cc8e98842f4a5472041d9846a3a1a0ccc4d709c2132c7488e9d0dea3a4a047c1d503b2390408093ec8117066474c403b9d3208e474880f11d160c1c0778d5d00ae03ac6e3802f00f6395406884d72162210c01d8e9b0aba07f44b8403b81a203c407780eb1b8e395411c8e911aba00bc26b90b1042e212444e884510a2211c0cc80571d16030c0608cf9011e39040ec81f700760864046808b0446101c75a8e951d0e144416684351c12156c22e928d23e63a3c0288e9307ae1d4c3a5823508ae3ddc365408f908a214442182391d2203c4745830701de357402b80eb1b8e00bc03d8e5501a20bf45a989711d1e07e47128107011e145c74a86432c1e21dc0ea821907b63a1a047c08f011a0b440ea92951d0d0bf606880f101de03ac6e38e5504723a4410b884510a2030c67c855b0aae3a4c74a845726665d74321851113d215f491b8f7d1c12178c45386e92ac6128210bc84b11a2211442888471d160c1c6ae80571cd23e746e7905b05aa382428b81d503b20cc474a8e41042e040475a89f50aba3a6a11cc0f11d160c1c0778d5d00ae03ac6e3802f00f639540688cf905fa3a4c2ad8e99099642c442188451096408c5a9897110a2234474781fd03ee07e474d8e411c4a08e4734905b05aa4f5211cc10701de08e40d590672b5e1fc41cb8439194508e608382390ba217b42f2849f088e128211cc10701de02fca0f88fd073e328c85582391ede272c3208ad685fb501c061844f1efa03c4745830701de35740758dc7005e01ec72a8e9903320bf48d28e25061e155c74a85230b110c3e0fc80d121a50bf60778d5d1caa3a640cc85d101e23a2c183805701d6371c03d80d1017e3a6c341855d03fa4494a9181d503b218ac2fa8e40856f3a147548be880df097c03796ab0f961d9c15b42f580423b9a15bc2b72d7e1eec4019436856f0fcc19f82fc80df01bc1ad87bb0d3a0c3c17a83b5056e378a1dac6a10d3a0bd4ace965486b7097c1ad8737021e1f2c3b382fd07e650da1d6d1c916fd0bf6409853905f90e6626e90dc86b70cfc187c737286d07b61fd81ec858357ac46a8fbf11e2479437f91f4851f0fcc4ec41e5822a3c9c10e81e484cf0aa437e863684c3036c892420580422cea0d3c11b058105b601083b516d62ea41d68be6822f190cb1b40dd81aa28c2054c01b2d11016e03f916a80830a3c020805b053a02a420c8d5481530cf41a2802100b60a746c1835280b7016c5bd828f0082081472e405b96f60a3c02082051cc239942618e668083099c5bd8345051e) (q (ReplayFast.packedGroup 6 0x1d8c894418381ea00ec0698dc701ce3a6c293855f1d3213940e08e5503fa02b428480b5022f1cec17f80432b9a00ac16682b904560dcc74382b317b208d2056c683000e3824045844708a2115c7488e930b7212f42e980ac81eb00ec0698dc701ce3a6c293855f1d32001c704808b26963d542838e911d26111c72a85b9097a105a073c5270c86083c08b8193004e007435481d301421df48fc40d39d32001c704808b0076020c72a81dd01a6004c74d855f01ce3904321820f1e92333474885b901ea389407b91470a2208ec3f4896a81eb190c13b8e6e81cf39540698e9b000e38240ee80131d3203e40fb821704260364436854104323a4444c8f491106283206cc89b0471034e27280b5000e382401b8e99011600ec06a81fd03ba1a0c8ac8013044a1444113889b1d22413443f8e930ace163205ac06d1d29023674a856b0f2e3a7a036ce9900da3a5c1f78d5c80db3a646ae803b0abe163c0038e090062022c28885270a46371c74884d701ce077472a406b800e3824018808b0abe158474a8e930996174cb78806c805f2dec73482d51d1600bc74e801315823a4c2648e98805f004c0038e09006e022c14e85891aba144406990fa802701ac01782a5005e3a2c0358d5d0322004c02a808b0d8e03d44db82cd05a20762017c06b1aba004c74b802f09be0a6474e402f80d635740c880071c12023407c8e411d2e00dc04580e70a22145474a8451022e3a6c0178e5480d7004c74b829b00d63a72009c0131d3a3a5c035ce9900d3136c5bd4013802639a40038e091d2e036401b808b00760a7474582d520b63a6472a88570d1641d403488d1016a07f474783331d362f4c198401380263574045926e80270b2c6ae80071c12023407b8e2501f23904105801303223a5c06c80370106022c01d818317c201ac42188452046214493c8e9505fa159c2b48e931d36023c510408d9d2e064474c808d065b04cc5bd432788a24f847aa4133898604cc749408d9d32064474b80d9000e382401b808b1d2a1454046885310b221b449e811f064e357419684c309b618447498e9d1ec20a7437a8e8b06631e6c74f432d8322022c0038e09006e3a5c74c8e950a2a0c9c6ae80490b6a03640468859127a152c04185810d0217f474d8ba51d26113cac9848d091250cc3b292eb15c10c9e26e80e683233a5c7488191061f133c74c41919d2e3a4404580071c123a6451d885310da03642dc91230026064217ec03b0266161c36d42cb9aba39a404595551d1500be0038e0903ba1a1c017420789863a62099c451000e3db491b81330c720b2c74c921b1aba0124113848d1d2e1ccc26d8e9c82673db42e8923708a2001c704808b00763a6c0998e41061e0c9c28885230a5614a429680491d2e371c03c803703b6036490d808d091a214c7a1903b02be0bf2099c4511eda00ec1038f550c7a04cc2b9800701ea486c0248488840f3db42e8923708a2001c28885230a5614a42968dc7040e389407a8107243601247a1848c840f001c704808b040e567c43a885113d23952193cd5d05960c3c29180f4861f48dc2288f6d00763d54a07923b22661224243880d1d2e01543988097030d0b2e01d8e9909ba3a5c291858a84ef4d0cb56887681bb07e40038e0903ba022c01d95ab10ea40ec428889b13d214442c580dd1d3509ae003899d1c1108660038e0903ae03e40458e990432448c6ae82271d2108e601d8ccd0abe001c704888521d208e47458be1063219ba11cc0071c1203e40fb8885036e18ac01d8ccd046a3a7c04580e1044a3a647a48e91000e382407c855f0116085c891868310d23a6c811867f1f0a1744749855b26b508d6045831b064e3a2c0ff8e8e844f114402493e28433001c70481f70ab23a5c10b80db1cd6101c74d8e91234a3d24749862b0996147a10bc1f7000e382407c8e25042e357406d8793080e221474881b70c563d2210bc007034a389470480f901163fc4748912310d221ccb4e82271d261744bd041ff81c2433a0f6c87f29f6448a0f3c03b17a63a6c0038e090116159472a885f01c207f472081d70c5a0894b36887c8007001c704808b007601a421a88ed1b8e08a41668003046a225a0dcc5110a2a12240278dc682ab001c704808b0426083c7128e551c82075c2bb414f9712427c2124149806a42c2099c5871d2d0416288852d04321602017c0d30116227c01788491d36227450240f584723a5a01cc1f90aee175c01c889681cf227c069917e81cb0bfc0674039a04621cc24f801302a900be071808b005e227c422884910a22274046927904ee14440734007800e00e47ae8e911d32357426b8b6c80733a6401c8f5d169a00ec0d080e51d2e3d6c74c90f12b1d039674c80071d22133c5bd40078072001c74c8f5d1a55001e2e880e51d263a6407a8d5d020a14440998e971caa15342658ae7126e4134423849f000e42c2099c08b0a66148c6e382171d2904160728e93099600e4045803b2bd2114474a82172c26371c48c91d703ce227472a81d51c8239ac0fb8e9b226e162c74b40f59d32174407a80e51d26014c01c808b007601e40d08e55064a38942fc81f90296075408295e90b16114474b8e95098644dc8159612820b014c01c80f5064a052c0ea81f91d320394749808b0a22041474b8ae72a7244da082c03b1eb503d6072803919f2) (ReplayFast.packedGroup 6 0x3460088e911d323a6c01d80d101ce357404680d281cf00ec26e84cb1d2e3a4c299913281a3003c747831303f63a640058e950102001c70480d11aba015c01880db01b33fbc85840d180223a440078e8f06263a6474d8007007602d4749805d01a2034e74b8563212d03460fd800b1d2a0204045803b01c61a2cb4d9125127a075408291d6816b46940b74011801e3a3c18981fb1d32002c74a8081000e382404584630b72016c6ae801100b2002402e8e251d26027c6e3809b015a14448dd89cf141102b60058e950896001c704803f011611c4484890f120e21bc277811f0c5607540eb93431c81026e2318e99099e135474b809b1d39027e28b91468023002c74a80811d32003c74781fb0626016c6ae8463000e382400884cf097a135474b8e931d3a026c6e380d50a2e5b8c42e409b9d1e3a6474d80070a6a4d4414e85cf034a3a2c22185eb229610d439a863e8023002c74a80811d32003c74781fb0626016c6ae80071c1216e42318e9b0022038c06a80e11d2e371c7458043053a268c74e82970a6a39a436985cf182d00460058e95010207ec189805b1aba112c0038e090b7200fc045905110ba4774436890d20a6225c23885110a2e371c02191bb2b9a075416681ff22463a2c00892971a763a1a02dc05709ae036c7f78148801f3a6474d800b1d2a001c01d82150136158c5ed8e87013e3a44225800f1aba06ac02b84d701b605244218847120e2f4c74f805b138a07dc0fc862b1c82389443b8107084245ea007ce9b0076003c5e98e9e801f027c74d82150076026c2b18bdb17a2002c74a8e870e7a3a4401d8e8b015a0a6c7349259117a249c0cd800e815b3a647488e9d09aa2dea04fce9b042a00ec04d856317b63a1c74c800b1d2a001c04f8d5d1fe206948d28e93089a02b474e84c917a62f4474f92fd1d1a1b6474592570f2a521a056c2150076158c5ed8e8705360a747348e8b01a208bc0058e95000e382401d873d1baa425c6e3409f9d36085401d809b0ac62f6c7438e9900163a5404080071c12022c06d8b7b099606647498e9f280e469418685d129a6389204dce991d36002c74a80071c12022c01d8e970026038c3458dc717a63a7c04d8d5d0062053c26e90b11f0e3a44421884d0f36013c832893d1d16041405092970eae0b347438e69045e34ea04dc0131b8e3a6c74b8b7b011b3a6400384cf098601b69a88e911d2601368d281a48027001c70481dd0025002e00380d31b8e01b4021808d00163a4429683268017026c0ea808d08ae159c0058e41009a3a6c10180071c1203e40698dc71d32022c01f85b9224621a44388881122225640db81b50c560f242838f910a22149c74b84cf0d02189423b86290ba208c4142965e8137034c6e3806d0086013474d800b1c823a640038e09011600ec04f85270a5a5a4474b8e91099e1a042dc809b0c4a18a42e887f3015a117a04dc0071c1203e40458955200a02b4891408d81a6371c0368043009a3a6c74c80071c1200ec74985d3011a027c28885270a5a3a5c74888b32bea5832046c04d1d363a64749806d000e38240058e4101f2022c0ea81ed1d22089c1968e96809b02340698dc7009a026c0038e091d3214b474885b90a4e3a5c26796910016390456f80071c1202b60eb8e54809b001c70480d31b8e02342968e910a4e3a5cb4885110016390407c803b009a02b404e404d800e382474c85b9007e133c0458043009a35747348b89108a242c80284770242093458c408d800e38240468e910ad2002c72080d31b8e3a6405a801d0086141c6ae862b09ae147c72a40b5811a3a440698dc70076027c056c1d51caa001c7048e990016390407c808b224621b40fb84091d2e03641098216811b034c6e3803b19f24ac431c965723ae0fecab0400b81a6371c74c803b01ce3a5c0058e9b0ad2190c10780cf26960bfc74884cf011a07544fa81cf0032009c086809f013a21548fb8511059a2f4c18c8e9f1d1615443cd9620811b039c74b8e9901a6371c0058e9b0ad2190c9a58e91000e38242dc803f011a389472a868b1b2902360058e9b041e190c2b480d31b8e001c01d960f020e21dc04690672b2a0d6421083aa811b034c6e3800b1d36583c72a81e90c8621dc083856926963a44107803b019e039c74b8e9900860234288852f015a215415f81bf17a62ada056c4cf000e38242dc803f088e115c2388e93121a24dc573408d81a6371c021800b1d36190c43b81070ad2083c01d95cd0a161df45c3400b81ce3a5c0698dc71d3213940038e0901161a0405a80f51caa07f405680e3044a226c450903b127a221c712820b020e002c748852d0266283c046803b019e045c284400b81c61a0404581fd044a228449e889b10da225c27280071c1200ec2678541141e0024005808d01ca005207ac0d31b8e13940738e97016a010c74c86810a9e001c704808b007607548dd85110a5a3a4401f85b9099e03d42c08937209a40ec486895710fe221c23884770c523a4c71284470392159c8db85ef17e237f207ac0e71d2e038c72a40e781a6371c272852701ce07548dd80b481cf03d4322803b01a6371c0738e9b0a4e3a640c181bd2376219472a8d5d08163a420c1c0f50c7a001c916803b01a6371c293855f1d3238246668183013e5074432945f00320074748831f039614242dc8aeb07da))))) (q (q (q (ReplayFast.packedGroup 6 0x2474b868701c6002c74a85550b0a24dc81d88871d3100460038e0901ee003c748800900063a5c34380e300163a542aa81fd0102022c2148e9f0022161449b903b004756ac9f385d11bf63a4a008c0071c1203dc0078e910012000c74b868701c607f4045879f06563a7411486f511363a4c81d93e6801f000c0048e970d0e002c74a855503fa001c704808b0896144c1878325007e038c2c089371272243444e8471044a046c5ac4003801e002c74a80031d2200242aa81fd0102001c7048e990b72016c6ae80111c82008c315802f2686273c01b84bd21e23a4a01bc0091d321a0c60a40239d3200dc4a980071c12002c74a800900063a440088e41010215540fe800f00b635742dc86830896022c01d802f007210343128967097a249401140398416197c0058cf90ba2174c9298e930ac23d1c25b845905f251447648232806f002c74a80031d2200242aa844b0076408c483887f004713bc74985112265004607c81d70c5a15049e8887c801f000c74880090cbe002c74a80071c1200ec17f800f0ba200446ae80311d2615847a384b708b2033c74c802f004650cc2dc820b1c82193c3168c1318c900c604780088023000c0338010801f000c00780119aba3a44004800701163a640d5868309ae2a72007c00f1c4a00c474582ff00063a440038e09002203e4720820b13623a4c5bd84bd1d3100460078e25007600dc743830b061a004201bc00f1c4a00c474582ff00063a4400480071c12022c45a8e9f06263a3c10889b11d2600dc0f68e98806f001c70481d503ba5c146e3403180760c14026401180723a3a007c0b305fe002c74a80031d22112c0038e09007e00242aa81fd0102022c07b95ab226a21d4492800f1aba03746e3803100223a2a018c0430456002c74a82971cd208bc74382e3252e0b14288873b09e10046004800b1d2a0c1418083071d1e3a1c74f81e70d063a62007cf79109209aa001c0031c4a002400780dd0021003e2e885dd0061000e00780031aba00dc720820b1d32036c02b800b1d2a00242aa81fd0102022c01d868300d6039413040379aba001c704800b1d2a0e6c0044003801e002c74a80090aaa001c7048e990d0600dc00184f71c81000e7f880490012197c0058cf90416041c0018e930ac2113ca038f511efa00ac0e685e710764e6c247400380123a643418b7b001e002c74a855503fa0204045803b00ba132474e829b053a39a474580e100064494026ce8f060e00e68778e9e806f17442e98031a80e3a4a008cdc70a661622007c0071c1207540ee88651b8d00260058e95000e382474d8e990012154c2a585571d263a5c74f8011001e357401890b1108621cc01b8e91234a113c71280bb2b5500de74d800b1d2a00242a98e930a963a5c2ab8e9f00223a640038e09001e357401890b110922274422890b1086419405b8549007616e422584710a22145c27484e71b8e147c720820f1456033c0888e87046a3a2c0ea925928be39a2007ce9b00163a5400485531d26152c74b85571d3e004474c80071c12003c74885b9005e084c2f5914b1e8e10b47b2802700463a7460e815d02e900be0038e091d3216e40058e95011638940d280f726a2027c6e340119d32001c01d81991aba003c74884d51d3a10b4a0185eb003a069403c400f809a3fc2004ce991d36004474f8009033235740078e97002602346e3400f80223a7c74c800903323574068800f1d1e07ec74d800b1d2a0204003803b005e3a447f881a5042646945158e931d0e0c2c02e84c910c63a74468829b053a39a4a0d8e8a805f004474f8e99001206646ae800f1d3612f426a8e931d3a026c2168dc70ba217ac06e8e248013004474f800f1d1e07ec74c8e9b00163a5404080071c1200ec0048d5d0062036c85880d3108a2124182830b10a222747458a2b005e05541078dc70d1639041718e9703ae101c5928e908013004474f800f1d1e3a6474d800b1d2a001c704803b01a2002401b830506163a2c5158297041e084c7348e41034a03e40eb8039053a3fc474e8e910d62112c2a08475122221c201cc0071c123a6c0088e9f0076003c74780d1001200dc1858a2b041e39040eb80f9042638940fd8e9901163a5c009868b0812371c01c806c80133a6474d800b1d2a001c7048059001201747128e9301aa3a5c0098dc7016a3a442dc85130159035602e8e9300b238942f58e99000e38248d28f471d22008c2dc8a0881a33a6c00380e301aa038474b8dc71d160444109816e806f3a6c0088e9f0ae2003c74781fb1d32002c74a8081000e382401d885d10c625c442888d1112e00bc6e38043006e07540eb809d1c820b3410780cf063622dc745403783f6002c74a808112e2225c04581ff226e3a2c45a8e96805f07ec0038e09011607740098a1f03fe088c1668e8b085e22ba008c00f1d1e07ec74c8e9b00163a5404080071c12022c3b6831300223a440688dc7006e03540ee8013005e034c6ae8ff1034a4694749805d089a13ec8ee8287112e07fc74540d380ae0362017c0071c1203446e381dd01aa0044748800f1d1e0c4c0fd8e991d36002c74a8081005e357402b84cb20a23a4c3c991a51c4900be0688dc7000e38240ee80d500223a440078e8f062607ec74c8e9b00163a54040803b009201e40d291a51d260174264885d1d3a214414d802f143d) (q (ReplayFast.packedGroup 6 0x18d42ca8a270cbe1a0c3f4819b29de208410696771c8d06fe7ae81bb13ae04e44f7896311f628d4a6589fa837706f40d38f5d145e0c944f780a7037e288c0dd821d038106ee0d381bd1eba28bc19289ef037e288c053807d00f606ec513859b0cc24c8c0e0cd8f13c106fe08c8615240506ee192808b037a069c7ae8a2f014e27bc03d87cd1b1e066c4f081e5094627dc1ee89fa834f01f403d8325037a3d744f781bf13f628d447b88f9118624bc44981a713c247f40f180a71446044c51481bb0f9a19447c089ea8377118c040807b00fe279c522946b08fe28620d3c32513de06fc4fd8a3511ee265449788c300f601fc0d38a4513ce47c44f58a4d037628648f68a50834f0fd419287cb034d06fe19283e9082a20cc12d8a27037e27840e1955723d6482c14683e3103e28ac3a887fa837f27bc03e807b014e5ac4511811b289647f20decf5d1481069e0539374815702ac55681b114de369a055c1d5039220a41928087049a00840ae88270fe602ac0d3837111b625e496e9243155a50bc64b81b98f021f520d3c1d5039220a419280870fe6044c08d952d0b9e05264088f0e815705244148325010e09340ea81c902ba008416686af08c65914174827d0156023a0a4c1d5039220a41928087049a00840ae85db137606e441582cd0fe60c7c0a4846305d2069c9d9808f2a5a044c3e68d3507ba26ca0dcc15d00421ff43d487a525d105260ea831f064a021c0e4815d004205240dbc0b316f5052637585a102e1022e04583af076e3d74021408b9eba00840a483bd176e20b404541499eba052402141338266021a090c33f005d02b619280ac822b044c08a8a81024106d60d88890833736440b4407180e2050a0ccd1ef02d1064e01083811d5a392c8368ec482d70dac0434169a56e50da0a9c16b02a501c60388325028e1714192814705d60d5a038c16900e21fc4b14805f1ad506461a2802c8307039c3f48c35000e1e246c1417599b2204a0b9c7ed16ed059e59581b1165104360b3810c82df16844e4921e82cf09d40a384b32b261684121410d821a051a0aac3f51f29053e2ff946c8293209c069408595ee322c51b8084826741c404740bd817a0fe2090d22d15e9047e19f8b32822f1c543a6410d8b421b82083c46d2a0d015602a872e820b1bec01081b1061103deb858bb081eb2c140d88b0a81cf030c3c3800681cb00a49ff94be81c73d745458829011d038621b809681bb126477f40db8e320de206cc7f50cd5035e01094b080731fcc01c40998ca6026206ac71f0d59034ea5e8b7e8013084c00440d18d5e0952067c0db1dc902ee3e5840e816f008413c40b5823616640d98d8b25964842037c25f00de025a059c6172a5902be010838e810f52f47ae8b7280231e043f394310021021627681b32bce484483881fb11b6235446e89951f7e23c44498f2f0c6a47d40f187ab0b3a167c15682af010e02143a0855d203900fe1268697069a0aac83592752a4a236c46a803f1186265447889e705ae1d0c3a3913d01ae076c28b83130aae0804819408b8116010a056d7151721027ea659436813b4b6c97b95b081370b3c4c3408f93a63d745e5408d999234942608d1c811700841d78bb080f3010c19294370f9a20b4644808b18ae02345db80791f5a0ebc0cf84ed129a2bec3ea88d70cb20fd46c794772ac21d7ca8a8ca8811b0d44a1b408b905a322402194370f9a195c5128f5f01160d445db408b9f5a0ebc0cf894d15f6235c256950f195101e66528fac80db045457c406ba426025a02ec56d24f9016eb768f5d14f500e601c802e80b31a7c368405783660b02027c5e91c19013636a873880770aac01d4043864a536a01dc34f0fb61a643b784030dca0e8201bc021157a52c41928a72806300840188037007620145d8403b80420ef41928b3e807300840d88a74806f0c940188805004200dc1de8888806f008440294bd168d00c60108031004220a453f4031900a2a0a017c3250765008e4ae88f507a500463e587810e02296c3f38010802b05cc057401380421ca2008c75f0ffe2d44b5d82e52cfa178c248400f80520074136400b8f3a0692004c5e52cd5001e647910c80073954045803b001207f40018e970026038c3438dc7001e3a44003851123ae0754112889b0062000c74b80131b8e003c748803b000e14448eb804f01420fec0058e95089e06e424586590339001e001800f1d22002474b8687000e015c02e8d5d1d263a6450584db1d3a0a7437a8e8b1d3e1e6c51b40078012000c74b868701c6002c74a855503fa02040458007002a20fc44b90e4800f000c0098dc7001e3a4402780090cbe001c01d8cf905fe00447128023006200bc74f8307006e3a2a018c0031d2e3a4c103800b1d2a113482680031d2e00c4510402f889e444c37a856f294e1fb437c80cf0bce0e743e3911502ce27041b0823706c5008e00180131b8e003c748804f00123a5c34380e303fa197c0058e95000e3824045803b113624dc11282291ec207540eb832b013a0f647208e8b05c60bb4083934307e24d9432340118006002474b868701c607f404580111d1600bc01b8e9f004640ec44d90e48047001c70480f7001e3a44004808b004500de17f80030026371c0078e91009e00ec67c8313061a3a3c743929705c614ec29c885b068d00be0038e090006) (ReplayFast.packedGroup 6 0x13f47388a60806f02ac34e80110e3e091c1928667036a056c02d824f01c5000e07080371ba6106c00192a9088500de05580e1016600dca65800901760c9449d80970d82029419282470fe60724a5e8171243e20a441387d501b2044c03d89d2817704ec05587cb064a025c12b94cb04ca03840598bad0f8e0d8cab18449014a091c05d81c902e2486c0b7881108e5038600480ab012e532c30c813b0f960c943af869d09562a4c06284128167532c1928037001202ac2c48003127602ca001c00929960294055809704ae0c9401b94710276083430c87f3085e00846e9841b285e1ddc001850b032612bc06c40b39052029404b8247064a021ca96816b11ba251c5bd80b315e21d3c5714037801202ac04b94cb0c3204ec3e58325257a107c20d80e1006e1d7c34e84ab08262a4a070c0ab012e09941fa94cb0276002451f8757052e03844068147187a048c17381a2828f28fc14c825704ca06c43e5832515fa1b2a01bc13b299602ac04b825704ca4af420d81b1048e1fcc1928037028d03f670e80fc83631f2c1928d8f0cb22eb436486bf0b9a558cab44147814a0c9470e831d105226ec04392df13a504fea5e83b115a504ee3f487bb015600243f9832502761d7c09f94cb028e107420f8817039e24c4b05928d0586025c0358665004a34ac1ef852d1239051ea65813b0f7602ac0a381b1036e11a414b8442836f0a7422141b58ebe0e5443c41478156002404b86190952051c22141b1827e0c94a6580ab02761d7c3f587e70fd21dac9618443068a0cf4110859112760e8a0a3c75f10f20a64368413fa9da02ac256809707ea04ec3af87bb001212ac30c8a932c164eec40b8299087904ee3f5832512760c9400487e90fce1fac0b880a50fa21ff44dc87f31052209ca5e87d52e1606f447f93dd191503860f8932503e5035ea5d8820815706d48f78829104e22440558b2e809f0c94209850e8013013c33c86771a8200240e281b08083010451f40b99a8228fa016cd410059013e98881b1001322443e5832500120bec12d970d06fa19cc703804f012e1e9c22485f2809f12b40f04015864a05c40fb40098012035c38981470e661f2c07980e1064a380c005c171027500263e5814701e6013c07083250d3a005404b815d0ca6289405c833b131203141908ac3027e0094004814b0015005606b86c7002a1624399829b0ed63c6a06bc0e10fe620e40a380e10f96035c05281b70ca628940e341b781ae209433386c1014a051c070806f299606da0e3c69d2852532c25584ff28521a740dbd23309550536b8594bd1b4e0ec40db41478ebe02940b88765012e1b1406bc2f51dce02ee192893a809f035c537804f0f96035c07986c90caa12b43af814d0cc60c94a95826504ae0d8c05d838b0b12098a06bc0e1064a100407087f3169a013c1238325105252f4a9680d706e246c498988df08c626fc33387fc8063022c018404f81c2025c3f98325095a051c0f0804f064a100209fc2c3058e00941c9404f809e00de0458829006d0386070813f0ca21f2c19281c707d2105499086c9145254ac71b41c7a91e04fc32885a3064a48b491c94a308fa1b0436489cb1b1e386c0a1824504a2071c281881905ed053617d8322827f0dfc0a6813f0d8e48e20f6c2990885053632887cb26421b2491c413f87220dfc0f6814d06fe07b409f837f04ae233c91641f79276072619281c9063907b62d187cb01e61b249aa41e9892e34aa0f3c11b25a1079623e805882cb1694875415d8a62025a031c06304e22ab2031c3671242018c4dd88d70042057404b824720d612520aec9210042018c4dd88d7012e091c835815d1282209c5df8bc329ba2dea0aec9210d361fbc03189bb11ae0084035824702ba07941b583710692044c70281e702ca1a920f3c0631376235c123802106e241ac3f79471104e2b541068dac83cb248401080631376235c34d806b048e1f2c3f7825904d252b43e341658d3601ac3f7875f06863db4140415d80c626ec46b89210d3601ac01082472906196434d8eab0e66573a031caad03ca209c0ae8021063a05c420d96bd00c610c45bd40639ba650bc20d963902ca3f9c8f7956d101e571c7f18ac30eee018c3ad41e5a9962ab202ac7cd1ede015415e85ca83c3096c48b41d98f960e9a042c7b50f965bea03dc07b010900fe03d803e819f01ec06741d7811e20a437341d391e23efc0d9826723e907361928087190254b44828af883970d2caa041c9905226ec46b816a838700841d88baa838354240a34031806232841d8832500b506fe40a875482d7021c5c0816a837b209c6eb41bb8bfa53dc021834d0dcd002619287bd0f8216c42d1882107be00240d241a7856a11ac10241398c1a120a011c1b32b82250c01140a787d20f9203fc6c10f3101ee03d807f142d02060a387cd2d0501fe413807a80fb1984791859b0fb2126430285de80f73d7403d8a03105e294203dc07d010201ec0d38f5d145e01fc51191e512c6225405389fb064a10544f791fd257a2782053c08100fa069c7ae8a2f00fe288c8f2896311f628d419289ee80ff069c7ae81bb13ae28bc03e808100f604e44f780a71b1e278403f81e112b622342cd8fbf11e2289c31a8a350fd2197ca5b89fa80ff06f40d38f5d145e06ec4eb8139014e363c3e6807d010201fc0df86371e46))) (q (ReplayFast.packedGroup 6 0x18e0418b7b007a2024403806300d60dd403684bf00dd01ae3e587c90f9a01aa039ccef05a63402037c06316f6130403782d31a0e0a7465c406fadf233da036ccf305a63412035c015032d018e67882d31a05013e0318cbb19ca202440587cd100e1f3c027818d041605d407f81c080c73394404880b100e32ec027818d14aa05d201bc0cb018603343da8807022200da030c3850bc1016e3e7808b0f961f2401c8ca0809f337465d818119c900f63e494370f66202c3db8d850cf6362201bcccd0ea900c665b8cc10dbe332a011c087227a023a00cc7610f0e062200ac0031559002e00580030029002e3ef87e70fd21f4437d803d0016006401b80230696013c0188f6b0d3220b4640859710ce30c44c28a4a809f1f7c63b800b0032016c3ef804f193d016e01b87df0fce1bec34c8cae809f008c00c800b007a1f7c19287e9009e32241d68597227626aa027c7bd01320a343ef80b9286d008e3ef87eb114500663ef87eb11461f7c3f386fb00321fa4011952d1902313c64f804f022e3252027c7df0046327c62787e9190254b43f386fb0f76013cb5f87131ed230c2027c7df0046313c64f87e9190254b42cb803d0696002c3f386fb00320c943dd87b31662013c64e875f286e03cc57c81cd1536046c0448247000224cc368404f8d325474a1b89930806532c0474023804600f400c804f00621f7c1a587e70df603644168ca90d2a041a027c7df287a0064011804f1f42252444a8945125e002c01e87df0f66016c3af801501e6364406c8f5f0cea5c7c347972280b7008c02787df0fce1bec3e8809f00c606ea027c7df01b2119c5bd40238fd21f7c378400b8fbe1fa400587df0fd6228c01187df0fce1bec02d8061009e2dec06d8c4a809f1f7c3f386fb007a016c027806180b61f7c030882d18ed018602d80230fbe1f9c37d806116f6312c2bc849909c61c74648406180b61f7ca9887df007a016c1a580230fd22d0403086610fbe1f9c37d87d10faa1a648c984ed01b1018e34c87d480c3016c3af87df0fce1bec00c87e90ed601845bd405b807a008c3ef87e916821f9c37d80190fa254b4627805b0d2a1a6464a8c9d0ed630c42c4818701b9016e1a592f108ce30c2011c02316f61f7c3f4803d0fce1bec3f587d100b62d0438e882d19022ec464e8499069626b202dccaf193e2edc6448c910d320d2c21940238fbe1f9c37d80190fd21d84011805b0ed632246488b7b193e018624c87bb0cc201f427281bf1e05016e01187df0fd200f43f386fb0fd6327c5db8c8919523244027c34b0d2a10cc5bd40238fbe50f43ef8023105a3d8a011c7df0fce1bec02786f7105a1f9c3f487610ed61f7c6188023095a20bc5fc40238fbe1f9c37d8499007a1fac5d8834b191a1fa45a080190f761efc1928af90046073408d80af048e053c70786d1127e014c87c81d312be023a027c63116f500f63ef8042806f1eec3de838d102a4832018c7df2879008e57c81e7191900663f487df1a5500563ef943680171bc47b1400980da021a003cca901a62f34a8a8160800702ac03780ab064a000c25680190016001c0108dd3083650bc3bb93092ada528c0528e1d0fe60efa003c0150156000c004813b0f96532c00c80070186013c7d284ad064a02940a64007802a02ac001800b2996002400c84ad064a029409d87cb000e008c7d2814c804715ac02740158016005419b8006802b532c005813b003200240558003095a083405287650f960c9421780eb01de00541ae81d90046099412b80310e66109c15b81092aee03f2018c023001204ec05587cb29960064061804f01de0d1400180c10eca12b49fe8265054a4aec3638090804702ac09d8003095a0064a65801506ba0c943b281d901de03ac1a280c30182002c23d8009041a1f2c237878f103a0a7c1448fe50bca3d040c78e1d11d100560778345015604ec350869b05120a7c09d80ab0d361a8414480ef068a1af4152400ba99600640558003095a002401180a50016091c00a400b864a00c400540238156018c011400b814a0c9400540238032002401140318eca01ac1fb8657078611fc05e40238856018200cc0ab018a532c01880ab00321994231869d00d6000c2568325001252f41d88827027e070c3928ba31706046c011403181561a7400184ad064a04ec3b2801900d607643328009041a10bc018881f103a1d54b05841d083e15a429682e51a8238040928e1d213100c619280ab000612b40088019104a1a7403580310cca118c14183c70eca05742348827297a2dec392823f01560c94a5e87870d3a000c256813b0eca0764004820d0ffa26ec46b894106da126c01e891f00b6318c57481b3006e380202dc2df0b762bca01bc07307c100c63eb87d317422e3c568861717310066055825700060a0c05580191de600640048003050600c42d9810b015604ec34e82650eca12b419281d909561fcc0f481a500b600da018c0ab0006006414185ad1d51006600182830156004434e813b0f960c943e3836308920f1cb1480ab000604ec3e5869d064a1f1c1b1956300321d9425582c92c1600c440d807b03da5c4a03dc0ab001204ec00184ad00b714b410687f303d22472018c13b059202ac00187cb0d3a0c943e383632ac648943b28019089212ac27c84ad0fe630d41a281e91fc600dc363852d0062) (q (ReplayFast.packedGroup 6 0x5b2013c01b001e00f43e587c9004e0a7465d8cb70042016c014833f01ea0e0c59b8cbc8053008400d8b7b0f961f243e687cf00260ad4102846b197e097441386e30042006c01e8389070632cc3ce8cbc804f2dec01e87cb0f6a1ecc3e487cd0f9e1c34a548cff004e113c68e8d1300520cfc0d340299a26008400d8cc901da0074007803d0f96202c3e4911f01ea0e2421f879d19bd0076019801b16f61f34014829305160a4400e8cc9197601b4010848f04a500a6019803d0f66118401987cb0f920034014829d0066003c3e587c90f9e34946978cff1a261b7c1848105023d00a600a8033003600f440487c9100e1bec0148445006100ce00d800f007a20243d987c9100e1b54019829905260a740428ccb196a32dc7b6822d26b2330c45590531a7632e400a802906ea37e4171853d01ca3d1a019c7b50f661c2400e94808053006c3e587c90f9a00a200ec8070f6a00f47b68755003620243e587c90f9a0a441458ccb199232d4052801d06ea00a62438197197d0076052801b007a3db466187cb0f9237e49978cbf19721ac439e8ca680372dec01984d70036202401e880700520dd46fc8f6d0096556c3e7853d1e8e1f3400e80671b62013a019c01b007a201c7b6880900520dd46fc853d1e8e009c3db804b2ab6158419c87b905c62b2c24e82ed00661f3400e87cf0296111c22286d5006a340c66d8ce30e0603e43368cfa8097006c01e88071eda202401483751bf214f40418062806b006c404803d100e00a41ba8df91eda345c3e587b50f921d5468f803505264cbc68e81411a0500d600d8809007a201c01483751bf23db468b8d1f0aae14f42b084450daa020c67d831100c6342419c81f5019e339a014c03d00361f2c3e487cd0f9e121c0148299052610b4516804b1a12022c026803480971f2c3e6848716f6006c51696e509a6349a01acd1919e233ec68f80df2c8d00a63e587cd090e00d45bd401b801e1f2c3e487cf00360a64149802919e6342c67e808b00e61ce4b8486d5022259c42888ce912363c7c0258cd310860b8c81297cd1a0901ce014807b16f500a65bd84c70996349c5bd84c10996131c00d871300ce003c19487cb0f921f343e797090eda0444b3885110052246c025833f00e60ad400982050f4648ac4d340739a1214cc667404f8f9204846874029807a1f3c0bb808b009d006e5bd801b1a4a132c696401b96f613842668d22801f2dec01e87cb0f6a1ecc3e687cf059a006c0078297290a0a6414594a9096a01ca00dc2cd0036018c014407589aa331a037c727016d018e560804a806b00d427084d71a3900d668d84d91a5900ce01a803319e1012e0258b7b00de018c5928073811a01b603693db198101b625f84cd197d018e66b8cd3099a32c2025c29d052201243d987b50e1a1f2c3e4800d16f6335c6928b2500e90126148829d007a1ed43d99695116a1c22014c01b059a00f4404880700520124025829d052257340318d2900d71f2c3da87b30f9201ca025c049003600a41668b7b0096331469084cb1a4d0126166801b00520124025806b01d22dec01e87c90f9e062c44593fb004205541a98ceb015d01ae01e87c90f9a016c2f48d0e809703a45bd803d10121f243e688071eda37e429e80a1009606ac02d85e92525012601e8809100e573402480639eda37e429e404985220a743e587b50f661f243868049001a3492024c29d16f613142618d2c806f1264184402996f600f440487cb0f9a201c66a802919a2121c1ba854319a61144263848d009232c2014cb7b09a2134c66b829d1961006e3e587cd101200f44038083059a018c00d8029006e01ac1ba848716f601b426a84d11a4d01b668c84db1a3501ae3898b7b10121f2c3e688071a42134426f8d1500da330201bc71316f6024401b8d1509aa348a014c08300520244035846300f9024618a803d1012201c1ba9671136101f60788809100e09ca014c01b01062dec01e88090f961f3440380291a5234941ba84871a3a133c696402980362dec14e807d0052331465f84cf198d00a65bd803d0f6a1ecc40393b91eda10b43aa94bf005244fc40e407d81062dec01e88090f961f34403848706ea330403dcd2109ba348a00dcb7b0926006c26684c1098e132c693806b80de00dc68e401b8926020c5bd806b003601bc01b80759a3a12f4696406f916a5c2200dc493062a2dec40487cb0f9a201c037829d198a12ec65f84870a861144246801b058a1d44b84406f96f620243e587cd100e34a466484bb00da3472035c08316f620243e587cd100e1c4c25f84c500d63464662806d890e0974247804905c101ae5bd84c9097e1c4c68d803781e20c543e587b50f661ee440587cd100e121c24785232b660b143aa8037022222bc7368c3480c7020c5bd803d10121f2c3da87b30f921f344038063090e0dd4036806b0e261334037829100e71c34006406f99720b4c65a406b901200f440380830f961f34031848706ea01b43e480731a5600543e4802100b601ac5bd803d0f9a1f3c0378075040a05b42cb80132916301203ac7cb0f9a0974243803d10121ecc3dc880b100e1f3c3db83451a7a05fc21f80990f3a02546b9926d0a86068c2288075091901be5bd803d0f961ed440587c90f9e0ad464183451a7a10fc24c80fb0df501ae3e587cd090e04c44658e3f0919) (ReplayFast.packedGroup 6 0x1940d4810a810300ac0bd879880d704443ea931d0086042446d80fb01b224bc04480950a390196015817b02ee007c03285a100b2379c081814280cb200409e80f30b123f4c085805b005638a476e81851cad00ae015952b00a600ac032813701fe30f402c805300560194035835f0f3101ae8ca847d0fed019607f95a922164424a1180c90152050c242866507aa1f0c368810f101e3eda015c0ff00b2014c2d0802b101e0ee40f2806508fe0fdc09e86652b5244248bd8feb01964d7c2a240658056203c0f2962d00b201948ca83251fa60ee41fe88cf02c606842d080810bda01ac056843b01ae3502040c059232a16843f4898b0be1019607f880100a6042cad4910922f6016c065809714260412015c02b021a121407f8c3d0f3100ae086847f00a60164242847d01fe30f40409109034200ac11e805900ca1b0c15140818f7e168405f820b02c602040cd930a821b465402cc0530b42203432c85c502d2090402c87bb0d421a6c4678da1021905a60b480ff0b8a203402883a910020a6495d94368207040c3cc4169902220342e2817b0da21b2c7f68168831f045407d8043049a05641b7882d069603da0acc11501f2034ca3280b282931adc08bc0fb0222010c0ac81d680a7014c3388053022e50dc0238e02822f50dc062805280130024074c82d01d1006e7658d6300363b3a029c325256e0524029409b849a010a029d2b7286e014c90d8199013e044c3f880fb022a008402181d70136048c28687d500f6036204dc1150042010c07d943703ae4ecc091942f03720032029d21b232a026c02940938f421f52025d43701b6009c02580c10112024c54d80f181e616246f040938126532c05c40938096036c0608027022a093483588db11860b741949467055225e415d96cb003a1434220404b8126012c08a409387ea027c05c834d004e09341b588db11aa25e447096390166023404986b908821adc389801d0d261e943f387810e12207c13794188127042c05d846301e254649aa80790155012e062875f07ea02ec04f80b9069a012c032808d2876045c09f4013864a008402d801301260234085418d8d3200720c5c7e70039062634c91b32601018e3f58bf100c5061e2d08de7140106062cc943c82ff16647dd94e8820b162407981051dad05f606f8175905a038a0b7c50d2765042605b836c820b3b7c3168e4a81030e7404040ef8156042203ac1050b1212045ad817502de164407794c50fda1684389819b00ea0a9a082c1750b2203bc2c484810a4611e4a62981916b604540ad816f280e353c0be8d4f27de195c082931f0fce01cc03a821a82fb03342e480cd0e26053c08087e72a7a00aa0bacdb902dd05c6066809882df52245ad800c82db0cfca1b416b815603342e4414b829a00f410f814f0132009469c41418f0e052c0a0981e82cf01c408f800282cb13445bd416189322dea0aec60516f5056e3918b7a82ab18ac0e741538c560742001c6490005053e3268002829b13fc001414b8a06000a0a3c5050005051633c8002828319dc001413f8caa000a066c651000501c62d4800280a7014c03840378ec200da00cc0cd003104ee23e816482731a740da4093864a024a098c75f028904a61238f290039048e126906b11b623544ca88f1013b0d3404e40b7869a0d2c05b4121903a20843b68b8c823f19cc001411b8226486a04ac51109ca13b40018e1f0129045e969810a802b0054b6e4115802a54ca027c015009d001e00a8006801300540044111802a19d2085c0151941042600a811480f3005403c4043802a010a083c01502a5041600a845a81fb00541d640fb802a3d7a07cc0152a2903d600a91c881e700540c340f1802a04a2076c01513e503ae00a89c681d300540be40e5802a28f2071c0151911038600a8bc481bf005464040dd802a2daa06dc01518ad033e00a8c4e8187005457c40c1802a2bea05ec015166102ee00a8c9e817300545e640b7802a2e12059c015176d02c600a8b2a815b1cac15240ab8b46000a052c63b00050286514800280f70fd432d807a80fb01f400140998c8e000a04bd40f000502563d78a28812329bc046c3f50cd24af402085d90016107c3be881c801f003c0564085801e558203ec00f01e50116007804480f7003c8424075801e1cba039c00f144901be007944880db003c990406b801e3f92033c00f1f01018e00787c6807300e40314065801e204a031c08b1941016e192808a809f223c0f181b30dcd013634b907111b6230c1a6824d02724bea025cd8f286d012656d876a807b194c0014037819a088201ac00f1e7900ce2bd8b7a8007000c7ae928310562fbc001c0331eba01940014033904e000a018c46d13f21c5a001cf5d00063242014c1d90001009e00a8b34803b005437d400f801e1f24a1b401b89822dea007c295007a006c0148b7b001e009c00e856f04f601d465f4029804e012414b8027007a00742b7827b1eda124c007801b16f620243e587c90f9a201c3e7853d00525b6c67a8d0d0d6201bc0cb4029807a0074013856f04f6003c5bd84db09a2346a013c027001e1c4c0354027801e007400d8b7b007a02c414893a0801f003c149800f00360a44664400f803a003c5bd803d0f961f243e7802725225bac6928d13004200a419f816709320414599402996f600f43e487cf006e)))) (q (q (ReplayFast.packedGroup 6 0xfcc02483c9048e59540b6841d05e601148c68f570541008e011802b81b2044404480fa804702ac0668aa900021624079815d1bdd006e24e814e801f010c0078325000203a41928049001e042c02d8009286e0004838811100f220b446e821d033e0334055816b112602cc6f3827503be50bc03181ad0f4e053a007c0d9286e363c32c8001021618240048049008601e441680ab001e171c46d88d508c624bc478858901e6146c29084e5010605c40a783a51abe06b47178eff20de05440b083ff01661dc400e400f8216016c02180ef20e1000605d80011b2250da000d437064a008c02483c90042006c00787d5010e033c05e8b8101ee0aac0158031257a030c044800105b6230445f88d911e2263c36e91f50e8a00540d68094800302243ea82ab0792091c1b484430652557c05182d91b9a000445f8383070a263c6e28da50e8a1d0c14991b701fe1a4c367809524d900ae067800f0faa01241ff95b111ee230c4ca8403003a1f9c01582472c5a203c2ec878b184201749b5402b85560b6c16b8089065228fc06140238036003c3ea8049064a021c05e834d0556008c015801d008e03dc01683f500660ffc25395b111ea239401d810b00823ac201dc1191f9a00eca9640338fce104440f814503221e32016c00f00361f5402480bd064a021c015801d008e03dc01182ab01ca033c1e480c3011200b409984a711b623541ff840511862654478803105b60b648fa87450496092419784eb09d206ba016c0bd019e030c0448325010e005405580cd155203c2015c023001e006c3ea8049017a0c94043834d0ede1a6424192c9022606b4016801501560334755802a805b0fd409f81ee8047003c00d87d5009202f4192808705560d3406783c909da00b44c9899911b223ec838906b23ea008c0898247035a06cc1ff80c307ea29bc07b80310066007434c81892e22060401dc00901bd00cea75962c80631db43b7818b103d00b63ea84ed00920aac1e484031e6200743b687e726d61ccc23d944d0f223ada00dc049064a003c3ea81150036021c07280bd007e013200dc115001e1f5402480210036007461b80f7007602f200dc3250072008400787d5022a1a5c02483c90fce021c0678b81017a0aac32e8121013a01044cc80c3118e519a007c325001e022c085802100920f2404380af019e364405e808d01860224018801b00660454494802d03a600242cd80de8063042c6c8808d018602f40188115003703cc076801a806302f406780c301120c94043875f00222a6c0168141003a002425b805301bd003ea1b8d9100920f24192943700a20d3405e800f022a2a64126801d20d61f9c3c086a3263e235440f88f107fe008c154875d2d9615a44078134801f50dc02880bd019e1d7c008801d001e050403e8a9b0186022401680090062037c25c80538b1203cc0b08de8805b02f406780c301120054014400fa86e1d7c34e805100920f2402980df0012060c073943d017e015c06180c5005a023400783ff0216284c08c875b0552129a029d43700a21d7c0678049069a166c02980c31b1e54b450a80910215014e05e83c90112074c494803280a30c940434049809250da014c00b064a1a743af8a9b00510126a6581d6806700ccb8f851d08c6143427284ed022a1f5482086651dc624c2018c0092b7a051c024813a805f00f4039402b829e53d4001401f849a11b41b7945b11ba251c018401782461f52004c8010012045400f815b0b42005c231850d0dd6036a00bc8010012045400f815b00a602cc0cd80091002007c00687130b4200ac3ea8303002e195c3bd8de706c20d5200bc3250b4200240cd8801003e00343f68055022a056c3898017062e034c06d80f9004e03041a0808900ea37040348dc28057066c4008009022a007c0ad8027064a20040048115003e056c0158d350226072c069402b9002002408a869703360c9400f815b002e03e404f8148802f0024400801f001a014c32c8fd302e6005a00fc801003e00bc01580f2805f20041bb401f803e0c94015c6572436044c0048f5908c62004029819b022a063c02185af01f5007e015819b1002002408a810b00b6007c01780fb008605bc06c402f8cb2046a00fc8010012007c08a402b9002002408a8fd30336007e08880fb00370364286804301b209342804017830e002600d801f0012486c90f880d090a005c366870f1879005e00d8009243e11f4754815f03490026400810b00b6006c9c780f30b12382c0048d63032a3b72004d3511002042c02d801b271e03cc2c480171c16014c72b81791c5256a40f58008803f006c90d801b003e1b1c90f401f803e200400d938f01b1007e015801f1002006c192938f00a2034c017819b004d00be0798589005d0146400801b064a4e3c0798589105a021c0cd80bd005f02240008dc106d203c2015c8010cb2044200fc01f0036487a00fc01b0cb24e3c0cd92fe8037055c086801b0256017c015401b80b200ac7c9807f00560194a3880591f262004085805b00a2044c029858901e600bc00f80a9028609d4080806b06060f1c09c801a80d7029c035406584be00aa02cc0590056049c8ca805f88fa3aa2015c801005650da017c02f020e395a015c05910020194085919508fa00ac2d080810f7e58d448995d70ada025c02f867d0e02049204bc02b1002) (q (ReplayFast.packedGroup 5 0xc408a802701a60d3449f894911e2252c01488df2b6200f4af583ff0026008441080e3079a02cc32f859700c10046000943b017602e401580c1064a002ca1b80fd006204543b2802701a61a7400881d9003a005c49f8029003e00f407183cd088a008a00bc325005603f400580c1017202ec000943b2482038c00f801703663f3c3468dfe8063009c06980f90dba236c46a88dd132a3efc4788893128e027492086890faa007c071402b81720004a1b865b00560454192800b00e6034c013807b069a003c3ea8697005b0aac0208120805700042569436805323c42cc81b303a6024a001c071000602648db82f0804705847074017a36e054c0aa85ad2da5003e085805b00160004007952b03ae50dc01a84ad00f603ec00b8114801f027c085943d001e002c0eb811900b6000483888d511e205f4011811900b641c446e894725b202d40614023807a004e08f801302cd007e08f80a4801f042c02d943d26e60122000c001105a003a009c2b11041003ea1b8d910046003c024832501a60d34a1d801f00562854085801300521f52015c02300261f54024832501a60d34a1b808b02163b04014c027055600b2011c0130faa007c007943b0b2e012419280d3069a00042e883cd286e030407a890524825824123893f128e008447880b313561a5c34c8115003a3644b168027101e2764ad84013803e003ca1d8001064a034ca1b8049002603d492096091292008446f8d91031e00ac0144013864a50dc0698d910025007ea1b8d910046010c000882d00660754024834d001e036c07a80272876022401887d50052007c08a403181b600cc0138089001e50ec0ea80f500920d34192800b286e0aac01890710dba008412380b3007e056401d801c807f1f6c34c81210cbe047c0d9817e807713d4566962c8063003c00580490792235446c88f1009e00c4ad84033800220b4088801300661f52009c013009500ce000882d286e044453780b301f6003ca1e8049069a002c155802d021604b402d81191246129c018c11f298d00b6a1b83f50092003c00580411d620634090402382ea0002007c001001205d4011800f286e29bc7608668804700040248043069a008c330859b005a0364416811101f600ac83e81b313c63634991895d0faa1a344a7804b00420184059402d8086008ca1b80010cc201241a68111051e278a011c04900860d34a1b80cd0156008c1f9819d010a019c08a87d50d2e03cc06c81110a1a00c4290892d12ee524c3598247005a1c4c8dd82ef054d00c6a1b83f3033a045404287d50d2e01241a68083005a0344a49897d11ea237cb2a86dd07fe076c837402da86e) (ReplayFast.packedGroup 4 0x51401283c10f76350414482a0802703ec0018009049a400c2cd817c801705340054011819a006a007c0030ef60002005c0ab02e1000e021809f003e005c009836500460054005800100420d341e48011286e364405e80030032035c3ea83ff2b6223d447b88d9132a063c1b784030251000e009800f286e008c0058021079200a44108c3507fe0d1403b92bb057600ac0018b368057005c01180152a5a04440008181036604bc47a88f91286224c4b085bf03c6479423189828053005c0098365286e364401080f700460054a9681110016197c0148181036625b431983ff070a0e1c4ae843f05ee3ef446c880f1782083c349818f03b237da014c013001e50dc010811f028a0bdc610807706a5004ea1e80170792008c1b280010016044400a8133016a235446e803d11e2251c00980df0b2e34ac2de4023802250dc007952b14de02dc011882d286e0004256811500f61f5434b8035001600b405e4023aa56007e0478017905a0046a1b94cb0056030405c80bb000250eca1b832501a600441f9802f0366187c4ec906e802302e419280d3069a00ac07e800b018202ec000943b004e00443ea82ab002e4904071801f0366187c3d0401f807a047c0b380710242208419a869300dd005e00887d52876000405d80b900560304192800b01fa))) (q (ReplayFast.packedGroup 3 0x1600080030cae01cc003800911920012003c0030012001c085805b000204740074007a996000c00080c706ba002c00080030cae01cc192801d022a0034701801308c60044089800701f60074021809b016e0822009c7d5022e4c5a008c0030012002c0008e0301aa003408a865700e600740508043016e004a005c00b0ec20002005c00300020024005810b023a016c007c35d1a95002e00080030012003c25a801d064a04c408a800d0e72002c01082711da6058406e80e301c20d3454c91ef0161002e001800102621ce400681150cae002400e832501aa363c0368073008602dc01b80130156053400580110296) (q (ReplayFast.packedGroup 2 0xc9400387e70012045434b800d01d6056c021834d0176009c07180f902ba002c09182ab12e622fc46a896f007204844f392870dba031c32f816501820774348400d822a003404d80030002195c03980fa801b0004001865700e603ec00287d5022a4b744b981d70017263c47880050faa001c3f3809d0085) (ReplayFast.packedGroup 0 0x1eba50dc0018007000209fc04f80010006195c03980050faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39992 : (runProg 6 (evenMask 217) (s39992,get4 s39992 0) p39992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h80 h84 h92 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s39992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3120 u92 92) u108 108) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),(R Z4459 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5645,Z1554,Z1554⟩,⟨Z2245,(R Z7058 u92 92),Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3441,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z4807,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,(R Z5800 u112 112),Z1756,Z1756⟩,⟨Z2459,Z7559,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z418 65),Z3610,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5210 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z6454 u92 92),Z1909,Z1909⟩,⟨Z2657,Z7825,Z2657,Z2657⟩⟩,⟨⟨Z551,Z3786,Z551,Z551⟩,⟨Z1341,(R Z5424 u112 112),Z1341,Z1341⟩,⟨Z2052,Z6881,Z2052,Z2052⟩,(R u127 Z2862 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z4582,Z777,Z777⟩,⟨Z1590,(R (R Z5673 u100 100) u112 112),Z1590,Z1590⟩,⟨Z2261,(R Z7199 u80 80),Z2261,Z2261⟩⟩,⟨⟨(R Z296 u69 69),Z3475,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4846 u100 100) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1788,(R Z5854 u120 120),Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z7616,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z464,Z3658,Z464,Z464⟩,⟨(R u71 Z1171 71),(R Z5270 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6634,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2677⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,⟨Z1387,Z5468,Z1387,Z1387⟩,⟨(R u121 Z2112 121),Z6899,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z2898 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z4667 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5702 u100 100) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2334,(R Z7322 u92 92),Z2334,Z2334⟩⟩,⟨⟨(R u71 Z321 71),Z3530,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,Z4896,Z1067,Z1067⟩,⟨Z1822,Z6002,Z1822,Z1822⟩,⟨Z2596,(R (R Z7693 u92 92) u108 108),Z2596,Z2596⟩⟩,⟨⟨Z486,Z3708,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5321,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1973,Z6743,Z1973,Z1973⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z632,Z3866,Z632,Z632⟩,⟨(R Z1415 u20 20),(R Z5552 u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6954,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z4768,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,Z5759,Z1706,Z1706⟩,⟨Z2402,(R Z7472 u80 80),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z342 7),Z3572,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1104,(R Z5000 u100 100),Z1104,Z1104⟩,⟨Z1838,(R Z6254 u92 92),Z1838,Z1838⟩,⟨Z2633,(R Z7761 u92 92),Z2633,Z2633⟩⟩,⟨⟨Z525,Z3739,Z525,Z525⟩,⟨(R u121 Z1280 121),(R Z5379 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2010 71),(R Z6841 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2806 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4115,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),Z5615,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2212,(R Z6996 u92 92),Z2212,Z2212⟩,(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3205 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z725 7),(R Z4473 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1575 u63 63),(R Z5655 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2249,(R Z7097 u92 92),Z2249,Z2249⟩⟩,⟨⟨Z267,Z3447,Z267,Z267⟩,⟨Z969,(R Z4819 u112 112),Z969,Z969⟩,⟨(R Z1760 u100 100),(R Z5814 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 Z2464 64),(R Z7574 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3632,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5219 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1920 u69 69),(R Z6538 u92 92),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2661,(R Z7833 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z555,Z3795,Z555,Z555⟩,⟨Z1349,Z5433,Z1349,Z1349⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6887,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u127 Z2866 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u62 Z3276 62) 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z783,(R Z4623 u112 112),Z783,Z783⟩,⟨(R u127 Z1597 127),(R (R Z5687 u100 100) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2268,(R Z7252 u92 92),Z2268,Z2268⟩⟩,⟨⟨(R u7 Z304 7),Z3498,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z4859,Z1023,Z1023⟩,⟨Z1802,(R Z5860 u120 120),Z1802,Z1802⟩,⟨(R u121 Z2550 121),Z7637,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z472,Z3671,Z472,Z472⟩,⟨Z1182,Z5279,Z1182,Z1182⟩,⟨Z1955,Z6682,Z1955,Z1955⟩,(R Z2689 u20 20)⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z3830,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨(R Z1391 u92 92),Z5479,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2121 121),Z6919,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,Z4702,Z869,Z869⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2344 u125 125),(R Z7355 u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3545,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1074 u69 69),Z4921,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1826,Z6022,Z1826,Z1826⟩,⟨Z2605,(R Z7742 u92 92),Z2605,Z2605⟩⟩,⟨⟨Z490,Z3715,Z490,Z490⟩,⟨Z1235,Z5335,Z1235,Z1235⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,Z2749⟩,⟨⟨Z644,Z3990,Z644,Z644⟩,⟨Z1447,(R (R Z5569 u112 112) u120 120),Z1447,Z1447⟩,⟨(R Z2185 u108 108),Z6965,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨Z156,Z3412,Z156,Z156⟩,⟨Z909,Z4782,Z909,Z909⟩,⟨Z1724,(R Z5770 u112 112),Z1724,Z1724⟩,⟨(R Z2424 u63 63),(R Z7491 u92 92),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z3582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z5018 u120 120),Z1108,Z1108⟩,⟨Z1874,(R Z6322 u80 80),Z1874,Z1874⟩,⟨Z2642,(R (R Z7765 u92 92) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z535,Z3754,Z535,Z535⟩,⟨Z1302,(R Z5387 u120 120),Z1302,Z1302⟩,⟨(R u71 Z2018 71),(R Z6847 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2818 126)⟩,⟨⟨Z686,(R Z4243 u120 120),Z686,Z686⟩,⟨(R u126 Z1530 126),(R Z5625 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2232,Z7017,Z2232,Z2232⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3209 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R (R Z4503 u100 100) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u63 63),(R Z5663 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2253,Z7156,Z2253,Z2253⟩⟩,⟨⟨Z287,Z3455,Z287,Z287⟩,⟨(R u84 Z1002 84),Z4833,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1764 u100 100),(R Z5835 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2476 u46 46),(R Z7589 u92 92),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨Z436,Z3641,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5231,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,(R Z6558 u92 92),Z1924,Z1924⟩,⟨Z2665,(R Z7844 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z559,Z3803,Z559,Z559⟩,⟨Z1363,(R Z5440 u120 120),Z1363,Z1363⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6891 u92 92),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u64 Z2883 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u62 Z3280 62) 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z4651 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1611,(R (R Z5691 u100 100) u112 112),Z1611,Z1611⟩,⟨(R (R Z2316 u46 46) u61 61),Z7285,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z3505,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1044,Z4866,Z1044,Z1044⟩,⟨(R Z1813 u100 100),Z5954,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2576,(R Z7650 u92 92),Z2576,Z2576⟩⟩,⟨⟨Z478,Z3677,Z478,Z478⟩,⟨(R Z1203 u20 20),(R Z5296 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1962,Z6713,Z1962,Z1962⟩,Z2694⟩,⟨⟨Z605,Z3839,Z605,Z605⟩,⟨Z1398,(R Z5492 u112 112),Z1398,Z1398⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z4723 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2380 126),Z7390,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z334,Z3550,Z334,Z334⟩,⟨Z1079,Z4961,Z1079,Z1079⟩,⟨Z1830,Z6070,Z1830,Z1830⟩,⟨Z2611,(R (R Z7750 u92 92) u108 108),Z2611,Z2611⟩⟩,⟨⟨Z503,Z3722,Z503,Z503⟩,⟨(R u121 Z1265 121),(R Z5345 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1987 7),(R Z6769 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2761⟩,⟨⟨(R Z650 u69 69),(R Z4021 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5589 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,(R Z6978 u108 108),Z2189,Z2189⟩,Z3018⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3420,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,Z4790,Z935,Z935⟩,⟨Z1734,(R Z5780 u120 120),Z1734,Z1734⟩,⟨Z2438,(R Z7518 u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z370 71),Z3589,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,(R Z5029 u112 112),Z1121,Z1121⟩,⟨Z1894,Z6370,Z1894,Z1894⟩,⟨Z2646,(R Z7792 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z543,Z3763,Z543,Z543⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5400 u112 112) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),Z6861,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2828⟩,⟨⟨(R Z702 u80 80),Z4319,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1539 126),Z5630,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2236 u108 108),Z7028,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3256 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,Z4547,Z768,Z768⟩,⟨Z1585,(R Z5668 u100 100),Z1585,Z1585⟩,⟨Z2257,(R Z7168 u108 108),Z2257,Z2257⟩⟩,⟨⟨Z291,Z3470,Z291,Z291⟩,⟨(R u84 Z1009 84),(R Z4839 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1773,(R Z5845 u112 112),Z1773,Z1773⟩,⟨(R u57 Z2518 57),(R (R Z7593 u92 92) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z456,Z3647,Z456,Z456⟩,⟨(R u71 Z1163 71),(R Z5248 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1937,Z6610,Z1937,Z1937⟩,⟨Z2669,(R Z7849 u108 108),Z2669,Z2669⟩⟩,⟨⟨Z564,Z3809,Z564,Z564⟩,⟨Z1381,(R Z5449 u100 100),Z1381,Z1381⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z2887 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4662 u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1623,(R Z5696 u100 100),Z1623,Z1623⟩,⟨Z2323,(R (R Z7303 u80 80) u108 108),Z2323,Z2323⟩⟩,⟨⟨(R u7 Z316 7),Z3522,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R Z4885 u112 112),Z1053,Z1053⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7678 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨(R u84 Z1209 84),(R Z5315 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,Z6731,Z1968,Z1968⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,⟨Z1406,(R Z5518 u120 120),Z1406,Z1406⟩,⟨Z2151,(R (R Z6936 u80 80) u92 92),Z2151,Z2151⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4741,Z897,Z897⟩,⟨(R u65 Z1700 65),Z5753,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2393 126),(R (R (R Z7449 u80 80) u92 92) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3566,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4984 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1834,(R Z6130 u92 92),Z1834,Z1834⟩,⟨Z2620,(R (R Z7755 u92 92) u108 108),Z2620,Z2620⟩⟩,⟨⟨Z518,Z3732,Z518,Z518⟩,⟨(R u121 Z1274 121),(R (R Z5356 u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1995 7),(R Z6791 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2769 u125 125)⟩,⟨⟨Z654,Z4061,Z654,Z654⟩,⟨Z1485,Z5608,Z1485,Z1485⟩,⟨Z2200,(R Z6988 u108 108),Z2200,Z2200⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3427,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z942 u20 20),(R Z4796 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,Z5794,Z1743,Z1743⟩,⟨(R u127 Z2443 127),(R Z7548 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3595,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1126,(R Z5040 u112 112),Z1126,Z1126⟩,⟨Z1900,(R Z6410 u92 92),Z1900,Z1900⟩,⟨Z2651,(R Z7808 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z547,Z3780,Z547,Z547⟩,⟨(R Z1337 u92 92),Z5410,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2041,Z6872,Z2041,Z2041⟩,Z2848⟩,⟨⟨(R u7 Z710 7),(R Z4411 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R Z5636 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2240 u108 108),(R Z7038 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 Z3090 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3121 u92 92) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4463,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,(R Z5647 u120 120),Z1556,Z1556⟩,⟨Z2246,(R Z7064 u108 108),Z2246,Z2246⟩⟩,⟨⟨Z247,Z3443,Z247,Z247⟩,⟨(R u84 Z950 84),Z4811,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,Z5805,Z1757,Z1757⟩,⟨Z2461,(R Z7562 u108 108),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z421 65),Z3611,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5215 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z6462,Z1911,Z1911⟩,⟨Z2658,(R Z7827 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z552,Z3787,Z552,Z552⟩,⟨Z1346,(R Z5428 u120 120),Z1346,Z1346⟩,⟨Z2053,Z6884,Z2053,Z2053⟩,Z2863⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,Z4583,Z779,Z779⟩,⟨Z1591,(R Z5676 u100 100),Z1591,Z1591⟩,⟨Z2262,(R Z7200 u80 80),Z2262,Z2262⟩⟩,⟨⟨(R Z297 u69 69),Z3489,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4847 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨(R u121 Z2544 121),(R Z7623 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z467,Z3661,Z467,Z467⟩,⟨(R u71 Z1172 71),(R Z5274 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1951,(R Z6638 u108 108),Z1951,Z1951⟩,Z2678⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z3824,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5470 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2901 u54 54)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4683 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5703 u100 100),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨Z2336,(R Z7333 u92 92),Z2336,Z2336⟩⟩,⟨⟨(R u71 Z322 71),Z3531,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R Z4898 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨Z2598,(R Z7728 u108 108),Z2598,Z2598⟩⟩,⟨⟨Z487,Z3710,Z487,Z487⟩,⟨Z1222,Z5322,Z1222,Z1222⟩,⟨Z1974,Z6746,Z1974,Z1974⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z635,Z3868,Z635,Z635⟩,⟨(R Z1418 u20 20),(R Z5556 u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2171,(R Z6955 u108 108),Z2171,Z2171⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z4774,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R Z5765 u120 120),Z1712,Z1712⟩,⟨Z2408,(R (R Z7479 u80 80) u108 108),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z343 7),Z3574,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,(R Z5005 u112 112),Z1105,Z1105⟩,⟨Z1839,Z6262,Z1839,Z1839⟩,⟨Z2634,(R Z7762 u92 92),Z2634,Z2634⟩⟩,⟨⟨Z526,Z3741,Z526,Z526⟩,⟨Z1282,Z5380,Z1282,Z1282⟩,⟨(R u71 Z2012 71),(R Z6843 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4201,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R Z5618 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2226,(R (R Z6997 u92 92) u108 108),Z2226,Z2226⟩,(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3206 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R Z4485 u100 100) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1576 u63 63),(R (R Z5656 u100 100) u112 112),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2250,(R Z7132 u92 92),Z2250,Z2250⟩⟩,⟨⟨Z268,Z3449,Z268,Z268⟩,⟨(R u84 Z997 84),Z4824,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1761 u100 100),(R (R Z5820 u112 112) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2472,(R Z7578 u92 92),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z428 65),Z3633,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1921 u69 69),(R Z6542 u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2662,Z7835,Z2662,Z2662⟩⟩,⟨⟨Z556,Z3799,Z556,Z556⟩,⟨Z1352,Z5434,Z1352,Z1352⟩,⟨(R (R Z2078 u100 100) u112 112),Z6888,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u127 Z2868 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 (R u62 Z3277 62) 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z4635,Z811,Z811⟩,⟨(R u127 Z1598 127),(R (R Z5688 u100 100) u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2295,(R (R Z7253 u92 92) u108 108),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z305 7),Z3500,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z4861 u112 112),Z1032,Z1032⟩,⟨Z1803,Z5864,Z1803,Z1803⟩,⟨(R u121 Z2551 121),(R Z7639 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z473,Z3672,Z473,Z473⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨Z1956,(R Z6690 u108 108),Z1956,Z1956⟩,(R Z2690 u20 20)⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z3833,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨(R Z1392 u92 92),(R Z5485 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2123 121),Z6920,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,(R Z4711 u120 120),Z881,Z881⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2345 u125 125),(R Z7357 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z3546,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1075 u69 69),Z4927,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1827,Z6026,Z1827,Z1827⟩,⟨Z2607,(R Z7743 u92 92),Z2607,Z2607⟩⟩,⟨⟨Z491,Z3716,Z491,Z491⟩,⟨(R u57 Z1239 57),(R Z5337 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1981 7),(R Z6760 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2755⟩,⟨⟨(R Z646 u69 69),Z3997,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1458,(R Z5570 u112 112),Z1458,Z1458⟩,⟨(R Z2186 u108 108),(R Z6972 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3413,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,Z4784,Z910,Z910⟩,⟨Z1726,(R (R Z5771 u112 112) u120 120),Z1726,Z1726⟩,⟨(R Z2425 u63 63),Z7506,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),Z3583,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨Z1877,(R (R Z6334 u80 80) u108 108),Z1877,Z1877⟩,⟨Z2643,(R Z7768 u92 92),Z2643,Z2643⟩⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,⟨(R (R Z1310 u30 30) u58 58),Z5388,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z6856,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2821 u120 120)⟩,⟨⟨(R Z699 u80 80),Z4247,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1533 126),Z5626,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2233,(R Z7023 u108 108),Z2233,Z2233⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4515,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,(R Z5664 u100 100),Z1580,Z1580⟩,⟨Z2254,Z7158,Z2254,Z2254⟩⟩,⟨⟨Z288,Z3456,Z288,Z288⟩,⟨(R u84 Z1003 84),(R Z4835 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1765,(R (R Z5840 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2507,(R Z7590 u92 92),Z2507,Z2507⟩⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5232 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,(R Z6562 u92 92),Z1925,Z1925⟩,⟨Z2666,(R Z7845 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z560,Z3805,Z560,Z560⟩,⟨Z1364,Z5441,Z1364,Z1364⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6892,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z2884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4655 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1612,(R Z5693 u100 100),Z1612,Z1612⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7288 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z3506,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R Z4869 u112 112),Z1046,Z1046⟩,⟨(R Z1814 u100 100),Z5962,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7674 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z479,Z3689,Z479,Z479⟩,⟨(R Z1205 u20 20),Z5298,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1963,Z6715,Z1963,Z1963⟩,(R u84 Z2696 84)⟩,⟨⟨Z609,Z3840,Z609,Z609⟩,⟨Z1400,(R Z5496 u120 120),Z1400,Z1400⟩,⟨Z2131,(R Z6928 u108 108),Z2131,Z2131⟩,(R u121 Z2949 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),Z4734,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2382 126),(R Z7393 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z335 7),Z3551,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z4963 u120 120),Z1082,Z1082⟩,⟨Z1831,Z6074,Z1831,Z1831⟩,⟨Z2612,(R Z7752 u92 92),Z2612,Z2612⟩⟩,⟨⟨Z514,Z3725,Z514,Z514⟩,⟨(R u121 Z1268 121),Z5347,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1990 7),Z6777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2764⟩,⟨⟨(R Z651 u69 69),(R Z4023 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2194,Z6979,Z2194,Z2194⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3422,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),(R Z4792 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨(R u127 Z2439 127),(R Z7526 u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R Z386 u80 80),Z3591,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1123,(R Z5033 u120 120),Z1123,Z1123⟩,⟨Z1895,Z6374,Z1895,Z1895⟩,⟨Z2647,Z7798,Z2647,Z2647⟩⟩,⟨⟨Z544,Z3775,Z544,Z544⟩,⟨Z1319,(R Z5401 u112 112),Z1319,Z1319⟩,⟨Z2030,Z6864,Z2030,Z2030⟩,Z2837⟩,⟨⟨(R Z704 u80 80),Z4350,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1541 126),(R Z5632 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2237 u108 108),(R Z7032 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3257 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z770,(R Z4563 u112 112),Z770,Z770⟩,⟨(R u127 Z1586 127),(R (R Z5669 u100 100) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2258,(R (R Z7192 u80 80) u92 92),Z2258,Z2258⟩⟩,⟨⟨Z293,Z3471,Z293,Z293⟩,⟨(R u84 Z1012 84),(R Z4840 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1779,(R (R Z5847 u112 112) u120 120),Z1779,Z1779⟩,⟨(R u121 Z2535 121),(R Z7594 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,⟨(R u71 Z1165 71),(R (R Z5251 u100 100) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6614 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2671⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨Z1384,(R (R Z5451 u100 100) u120 120),Z1384,Z1384⟩,⟨(R u57 Z2095 57),Z6896,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2888⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z4663 u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z5698 u100 100),Z1634,Z1634⟩,⟨Z2325,(R Z7305 u80 80),Z2325,Z2325⟩⟩,⟨⟨(R u7 Z317 7),Z3524,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R (R Z4886 u112 112) u120 120),Z1056,Z1056⟩,⟨Z1819,(R Z5990 u92 92),Z1819,Z1819⟩,⟨Z2589,Z7680,Z2589,Z2589⟩⟩,⟨⟨Z483,Z3694,Z483,Z483⟩,⟨Z1210,Z5317,Z1210,Z1210⟩,⟨Z1969,Z6732,Z1969,Z1969⟩,Z2719⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨Z1407,(R Z5530 u100 100),Z1407,Z1407⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6942 u80 80) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4745,Z899,Z899⟩,⟨(R u65 Z1701 65),(R Z5754 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),(R (R Z7451 u80 80) u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3568,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4988 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1835,Z6138,Z1835,Z1835⟩,⟨Z2623,(R Z7757 u92 92),Z2623,Z2623⟩⟩,⟨⟨Z519,Z3733,Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z5358 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1996 7),(R Z6802 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2770 u125 125)⟩,⟨⟨Z657,Z4065,Z657,Z657⟩,⟨Z1487,Z5609,Z1487,Z1487⟩,⟨Z2206,(R Z6993 u92 92),Z2206,Z2206⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3428,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4797,Z943,Z943⟩,⟨Z1744,(R Z5797 u112 112),Z1744,Z1744⟩,⟨(R u127 Z2444 127),Z7550,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u1 Z398 1),Z3596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1127,(R Z5054 u120 120),Z1127,Z1127⟩,⟨Z1902,Z6418,Z1902,Z1902⟩,⟨Z2652,Z7810,Z2652,Z2652⟩⟩,⟨⟨Z548,Z3782,Z548,Z548⟩,⟨(R Z1338 u92 92),(R Z5412 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2042,(R Z6874 u108 108),Z2042,Z2042⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z713 7),Z4415,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z5640 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2241,(R Z7043 u92 92),Z2241,Z2241⟩,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3123 u92 92) u108 108) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),(R Z4469 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5648,Z1564,Z1564⟩,⟨Z2247,(R (R Z7072 u80 80) u92 92),Z2247,Z2247⟩⟩,⟨⟨Z262,Z3445,Z262,Z262⟩,⟨(R u84 Z952 84),Z4813,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,Z5809,Z1758,Z1758⟩,⟨(R u64 Z2462 64),(R Z7563 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3613,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z6466,Z1914,Z1914⟩,⟨Z2659,(R Z7828 u108 108),Z2659,Z2659⟩⟩,⟨⟨Z553,Z3789,Z553,Z553⟩,⟨Z1347,Z5429,Z1347,Z1347⟩,⟨Z2054,Z6885,Z2054,Z2054⟩,Z2864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,Z4614,Z780,Z780⟩,⟨(R u127 Z1592 127),(R Z5678 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2264,(R Z7217 u92 92),Z2264,Z2264⟩⟩,⟨⟨(R Z298 u69 69),Z3491,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4852 u112 112),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1790,(R Z5857 u120 120),Z1790,Z1790⟩,⟨(R u121 Z2547 121),Z7625,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1953,Z6646,Z1953,Z1953⟩,Z2680⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z3825,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R Z1389 u92 92),Z5471,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z4687,Z859,Z859⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R Z5705 u100 100) u120 120),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2339,Z7337,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z327 71),Z3533,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u69 69),Z4899,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1824,Z6010,Z1824,Z1824⟩,⟨Z2599,(R Z7736 u92 92),Z2599,Z2599⟩⟩,⟨⟨Z488,Z3712,Z488,Z488⟩,⟨(R u84 Z1225 84),(R Z5324 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1975,(R Z6749 u80 80),Z1975,Z1975⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z637,Z3875,Z637,Z637⟩,⟨(R Z1419 u20 20),Z5557,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2180,Z6959,Z2180,Z2180⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),Z4775,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1718,Z5766,Z1718,Z1718⟩,⟨(R Z2422 u63 63),(R Z7481 u80 80),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z3575,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1106,Z5012,Z1106,Z1106⟩,⟨Z1871,(R (R Z6310 u80 80) u92 92),Z1871,Z1871⟩,⟨Z2635,(R (R Z7763 u92 92) u108 108),Z2635,Z2635⟩⟩,⟨⟨Z529,Z3750,Z529,Z529⟩,⟨Z1288,(R Z5383 u112 112),Z1288,Z1288⟩,⟨(R u71 Z2013 71),(R (R Z6844 u92 92) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4207 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R Z5622 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2228,(R Z6999 u92 92),Z2228,Z2228⟩,(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3207 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z4487 u100 100) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u63 63),(R (R Z5660 u100 100) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2251,(R (R Z7133 u92 92) u108 108),Z2251,Z2251⟩⟩,⟨⟨Z269,Z3451,Z269,Z269⟩,⟨(R u84 Z999 84),(R Z4826 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1762 u100 100),(R Z5821 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u64 Z2473 64),Z7587,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3635,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z5228 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1922 u69 69),(R Z6550 u92 92),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2663,Z7836,Z2663,Z2663⟩⟩,⟨⟨Z557,Z3800,Z557,Z557⟩,⟨Z1358,(R Z5436 u112 112),Z1358,Z1358⟩,⟨(R (R Z2079 u100 100) u120 120),Z6889,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u127 Z2869 127)⟩⟩,⟨⟨⟨Z35,(R u64 (R u62 Z3278 62) 64),Z35,Z35⟩,⟨(R u1 Z814 1),(R Z4639 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,(R (R Z5689 u100 100) u112 112),Z1600,Z1600⟩,⟨Z2310,(R Z7255 u92 92),Z2310,Z2310⟩⟩,⟨⟨(R u7 Z306 7),Z3501,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,Z4864,Z1038,Z1038⟩,⟨Z1805,(R Z5866 u120 120),Z1805,Z1805⟩,⟨Z2556,(R Z7647 u92 92),Z2556,Z2556⟩⟩,⟨⟨Z476,Z3674,Z476,Z476⟩,⟨Z1197,(R Z5293 u112 112),Z1197,Z1197⟩,⟨Z1957,(R Z6694 u108 108),Z1957,Z1957⟩,(R Z2691 u20 20)⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,⟨Z1395,(R Z5488 u112 112),Z1395,Z1395⟩,⟨(R u121 Z2125 121),(R Z6922 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4715,Z882,Z882⟩,⟨(R u1 Z1672 1),(R (R Z5735 u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2346 u125 125),(R (R Z7358 u92 92) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z3547,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z4949 u120 120),Z1076,Z1076⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2608,(R (R Z7744 u92 92) u108 108),Z2608,Z2608⟩⟩,⟨⟨Z492,Z3718,Z492,Z492⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1984 7),Z6762,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2757⟩,⟨⟨(R Z647 u69 69),Z3999,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,(R Z5584 u120 120),Z1461,Z1461⟩,⟨Z2187,Z6973,Z2187,Z2187⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨Z915,Z4785,Z915,Z915⟩,⟨Z1729,(R Z5772 u112 112),Z1729,Z1729⟩,⟨(R Z2426 u63 63),(R Z7508 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z3585,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R Z5022 u112 112),Z1114,Z1114⟩,⟨Z1879,(R Z6338 u80 80),Z1879,Z1879⟩,⟨Z2644,Z7780,Z2644,Z2644⟩⟩,⟨⟨Z540,Z3757,Z540,Z540⟩,⟨(R (R Z1311 u30 30) u58 58),Z5393,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2021 71),Z6858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2825⟩,⟨⟨(R Z700 u80 80),(R Z4303 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1535 126),Z5627,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2234,Z7024,Z2234,Z2234⟩,(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 Z3254 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4523,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1583 127),(R (R Z5665 u100 100) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2255,(R Z7163 u108 108),Z2255,Z2255⟩⟩,⟨⟨Z289,Z3458,Z289,Z289⟩,⟨(R u84 Z1006 84),Z4836,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1770,(R Z5841 u112 112),Z1770,Z1770⟩,⟨(R u57 Z2509 57),(R Z7591 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z452,Z3644,Z452,Z452⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,Z6602,Z1928,Z1928⟩,⟨Z2667,Z7846,Z2667,Z2667⟩⟩,⟨⟨Z561,Z3806,Z561,Z561⟩,⟨Z1378,(R (R Z5447 u100 100) u112 112),Z1378,Z1378⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,Z2885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4659 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5694 u100 100),Z1614,Z1614⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7293 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z3517,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z4872,Z1049,Z1049⟩,⟨(R Z1815 u100 100),Z5974,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7675,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨(R Z1207 u20 20),(R Z5310 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1965,(R Z6716 u80 80),Z1965,Z1965⟩,(R u84 Z2701 84)⟩,⟨⟨Z620,Z3841,Z620,Z620⟩,⟨Z1401,Z5501,Z1401,Z1401⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,(R u121 Z2951 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z4738,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z5748,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),(R (R Z7413 u80 80) u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z336 7),Z3563,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R Z4976 u120 120),Z1088,Z1088⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨Z2613,(R Z7753 u92 92),Z2613,Z2613⟩⟩,⟨⟨Z515,Z3726,Z515,Z515⟩,⟨(R u121 Z1270 121),(R Z5349 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1992 7),(R (R Z6783 u80 80) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2766 u125 125)⟩,⟨⟨Z652,Z4042,Z652,Z652⟩,⟨Z1475,(R (R Z5591 u100 100) u112 112),Z1475,Z1475⟩,⟨Z2196,Z6986,Z2196,Z2196⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3424,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z4793,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1736,Z5784,Z1736,Z1736⟩,⟨Z2440,(R (R Z7527 u92 92) u108 108),Z2440,Z2440⟩⟩,⟨⟨Z387,Z3593,Z387,Z387⟩,⟨Z1124,Z5034,Z1124,Z1124⟩,⟨Z1897,Z6382,Z1897,Z1897⟩,⟨Z2648,(R Z7799 u108 108),Z2648,Z2648⟩⟩,⟨⟨Z545,Z3776,Z545,Z545⟩,⟨Z1322,(R Z5405 u120 120),Z1322,Z1322⟩,⟨Z2035,(R Z6865 u108 108),Z2035,Z2035⟩,(R Z2846 u63 63)⟩,⟨⟨Z705,(R Z4359 u120 120),Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5633 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2238 u108 108),(R Z7033 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,Z4575,Z771,Z771⟩,⟨(R u127 Z1588 127),(R Z5670 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2259,(R Z7197 u80 80),Z2259,Z2259⟩⟩,⟨⟨(R Z294 u69 69),Z3472,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1015 84),(R (R Z4842 u100 100) u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1782,(R Z5848 u112 112),Z1782,Z1782⟩,⟨(R u121 Z2538 121),(R Z7595 u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z461,Z3651,Z461,Z461⟩,⟨(R u71 Z1167 71),(R (R Z5255 u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6622,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2672⟩,⟨⟨Z566,Z3821,Z566,Z566⟩,⟨Z1385,(R Z5452 u100 100),Z1385,Z1385⟩,⟨(R u57 Z2100 57),(R Z6897 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z2895 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4665 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5699 u100 100) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2330,Z7308,Z2330,Z2330⟩⟩,⟨⟨(R u71 Z319 71),Z3525,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R Z4887 u112 112),Z1058,Z1058⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨Z2590,(R Z7683 u108 108),Z2590,Z2590⟩⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,⟨(R u84 Z1213 84),Z5318,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1971,(R Z6733 u80 80),Z1971,Z1971⟩,Z2735⟩,⟨⟨Z629,Z3861,Z629,Z629⟩,⟨Z1410,(R Z5539 u120 120),Z1410,Z1410⟩,⟨(R (R Z2159 u46 46) u58 58),Z6951,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4748 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z5757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2396 u112 112),(R Z7469 u80 80),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z340 7),Z3569,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4989,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1836,(R Z6194 u92 92),Z1836,Z1836⟩,⟨Z2629,(R (R Z7759 u92 92) u108 108),Z2629,Z2629⟩⟩,⟨⟨Z522,Z3737,Z522,Z522⟩,⟨(R u121 Z1277 121),(R (R Z5360 u100 100) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1997 7),(R Z6808 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2771 u125 125)⟩,⟨⟨Z663,Z4069,Z663,Z663⟩,⟨Z1490,(R Z5610 u112 112),Z1490,Z1490⟩,⟨Z2207,(R Z6994 u92 92),Z2207,Z2207⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3430,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),Z4800,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,(R Z5798 u112 112),Z1746,Z1746⟩,⟨(R u127 Z2446 127),(R Z7553 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z410,Z3606,Z410,Z410⟩,⟨Z1128,Z5198,Z1128,Z1128⟩,⟨Z1903,Z6422,Z1903,Z1903⟩,⟨Z2655,(R Z7813 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z549,Z3783,Z549,Z549⟩,⟨Z1339,Z5413,Z1339,Z1339⟩,⟨Z2044,Z6876,Z2044,Z2044⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z714 7),(R Z4441 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1547,Z5641,Z1547,Z1547⟩,⟨Z2243,Z7048,Z2243,Z2243⟩,(R Z3095 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3204 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),(R Z4471 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z5650 u120 120),Z1574,Z1574⟩,⟨Z2248,(R (R Z7078 u80 80) u108 108),Z2248,Z2248⟩⟩,⟨⟨Z265,Z3446,Z265,Z265⟩,⟨Z958,Z4817,Z958,Z958⟩,⟨(R Z1759 u100 100),Z5812,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2463,(R Z7568 u92 92),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z424 65),Z3620,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u69 69),Z6486,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2660,Z7830,Z2660,Z2660⟩⟩,⟨⟨Z554,Z3793,Z554,Z554⟩,⟨Z1348,(R Z5431 u100 100),Z1348,Z1348⟩,⟨Z2055,(R Z6886 u80 80),Z2055,Z2055⟩,(R u127 Z2865 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u62 Z3275 62) 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,Z4615,Z782,Z782⟩,⟨(R u127 Z1595 127),(R (R Z5680 u100 100) u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2267,(R Z7228 u92 92),Z2267,Z2267⟩⟩,⟨⟨(R u7 Z302 7),Z3495,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4856 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1791,Z5858,Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z7628 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z470,Z3670,Z470,Z470⟩,⟨(R u71 Z1175 71),(R Z5278 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,(R Z6674 u108 108),Z1954,Z1954⟩,Z2683⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3827,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1390 u92 92),Z5476,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z4699 u120 120),Z864,Z864⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R Z2342 u125 125),(R Z7339 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z3534,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),(R Z4901 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1825,(R Z6014 u108 108),Z1825,Z1825⟩,⟨Z2602,(R Z7741 u92 92),Z2602,Z2602⟩⟩,⟨⟨Z489,Z3713,Z489,Z489⟩,⟨(R Z1232 u120 120),Z5325,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1976,(R Z6754 u92 92),Z1976,Z1976⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z638,Z3881,Z638,Z638⟩,⟨(R Z1420 u20 20),(R Z5563 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2183 u108 108),(R Z6961 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨Z141,Z3410,Z141,Z141⟩,⟨Z908,(R Z4777 u112 112),Z908,Z908⟩,⟨Z1723,(R Z5769 u112 112),Z1723,Z1723⟩,⟨Z2423,(R (R Z7484 u80 80) u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z361 71),Z3581,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1107,(R Z5014 u112 112),Z1107,Z1107⟩,⟨Z1873,(R Z6318 u80 80),Z1873,Z1873⟩,⟨Z2640,(R (R Z7764 u92 92) u108 108),Z2640,Z2640⟩⟩,⟨⟨Z532,Z3752,Z532,Z532⟩,⟨Z1290,Z5385,Z1290,Z1290⟩,⟨(R u71 Z2016 71),(R Z6846 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2816 126)⟩,⟨⟨Z683,(R Z4227 u112 112),Z683,Z683⟩,⟨(R Z1499 u125 125),Z5623,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2230,Z7003,Z2230,Z2230⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3208 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z4499 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1578 u63 63),(R Z5661 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2252,(R Z7154 u108 108),Z2252,Z2252⟩⟩,⟨⟨Z270,Z3454,Z270,Z270⟩,⟨(R u84 Z1000 84),Z4829,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1763,Z5833,Z1763,Z1763⟩,⟨(R u64 Z2474 64),(R Z7588 u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3637,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5230,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1923 u69 69),(R (R Z6554 u92 92) u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2664,(R Z7843 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z558,Z3801,Z558,Z558⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨(R (R Z2080 u112 112) u120 120),Z6890,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R Z2874 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u62 Z3279 62) 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1606,Z1606⟩,⟨Z2313,(R Z7283 u108 108),Z2313,Z2313⟩⟩,⟨⟨(R u7 Z309 7),Z3503,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1041,(R Z4865 u120 120),Z1041,Z1041⟩,⟨Z1808,(R Z5869 u120 120),Z1808,Z1808⟩,⟨Z2560,(R (R Z7648 u92 92) u108 108),Z2560,Z2560⟩⟩,⟨⟨Z477,Z3675,Z477,Z477⟩,⟨Z1198,(R (R Z5295 u112 112) u120 120),Z1198,Z1198⟩,⟨Z1960,Z6710,Z1960,Z1960⟩,(R Z2692 u20 20)⟩,⟨⟨Z602,Z3837,Z602,Z602⟩,⟨Z1397,(R (R Z5491 u112 112) u120 120),Z1397,Z1397⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z4722 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5736 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2347 u125 125),(R Z7388 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3548,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z4950,Z1077,Z1077⟩,⟨Z1829,(R Z6062 u92 92),Z1829,Z1829⟩,⟨Z2610,(R Z7749 u92 92),Z2610,Z2610⟩⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨(R u57 Z1248 57),Z5343,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1986 7),(R Z6764 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2758⟩,⟨⟨(R Z649 u69 69),(R Z4002 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2188 u108 108),Z6976,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3417,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,Z4786,Z917,Z917⟩,⟨Z1731,Z5777,Z1731,Z1731⟩,⟨(R Z2427 u63 63),Z7509,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),Z3586,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1118,Z5027,Z1118,Z1118⟩,⟨Z1893,(R Z6362 u92 92),Z1893,Z1893⟩,⟨Z2645,Z7789,Z2645,Z2645⟩⟩,⟨⟨Z541,Z3758,Z541,Z541⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5398 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R Z6859 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2826⟩,⟨⟨(R Z701 u80 80),Z4307,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1536 126),(R Z5629 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2235,(R Z7027 u108 108),Z2235,Z2235⟩,(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z761,(R Z4543 u120 120),Z761,Z761⟩,⟨Z1584,(R Z5666 u100 100),Z1584,Z1584⟩,⟨Z2256,Z7165,Z2256,Z2256⟩⟩,⟨⟨Z290,Z3469,Z290,Z290⟩,⟨(R u84 Z1008 84),(R Z4838 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1771,(R (R Z5844 u112 112) u120 120),Z1771,Z1771⟩,⟨(R u57 Z2512 57),(R Z7592 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,⟨(R u71 Z1161 71),(R Z5244 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z6606,Z1931,Z1931⟩,⟨Z2668,Z7848,Z2668,Z2668⟩⟩,⟨⟨Z563,Z3808,Z563,Z563⟩,⟨Z1379,(R Z5448 u100 100),Z1379,Z1379⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z2886 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4661 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1616 64),(R (R Z5695 u100 100) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7297 u80 80) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z3519,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z4874,Z1051,Z1051⟩,⟨(R Z1816 u100 100),Z5978,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7676,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z481,Z3691,Z481,Z481⟩,⟨(R Z1208 u20 20),Z5314,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1966,Z6729,Z1966,Z1966⟩,(R u84 Z2707 84)⟩,⟨⟨Z621,Z3854,Z621,Z621⟩,⟨Z1404,(R Z5506 u120 120),Z1404,Z1404⟩,⟨Z2138,Z6931,Z2138,Z2138⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R Z4739 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),(R Z5750 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),(R (R Z7448 u80 80) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z337 7),Z3564,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4983,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1833,Z6094,Z1833,Z1833⟩,⟨Z2619,(R Z7754 u92 92),Z2619,Z2619⟩⟩,⟨⟨Z517,Z3727,Z517,Z517⟩,⟨(R u121 Z1271 121),Z5350,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1993 7),(R (R Z6789 u80 80) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2767 u125 125)⟩,⟨⟨Z653,Z4043,Z653,Z653⟩,⟨Z1484,(R Z5596 u100 100),Z1484,Z1484⟩,⟨Z2198,Z6987,Z2198,Z2198⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3425,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z4794,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1738,(R Z5786 u120 120),Z1738,Z1738⟩,⟨(R u127 Z2441 127),(R Z7529 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3594,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1125,(R (R Z5039 u112 112) u120 120),Z1125,Z1125⟩,⟨Z1899,Z6394,Z1899,Z1899⟩,⟨Z2649,Z7801,Z2649,Z2649⟩⟩,⟨⟨Z546,Z3778,Z546,Z546⟩,⟨(R Z1336 u92 92),(R Z5409 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2038,Z6867,Z2038,Z2038⟩,(R Z2847 u63 63)⟩,⟨⟨(R u7 Z707 7),Z4363,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z5635 u112 112) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2239 u108 108),Z7037,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R Z4579 u120 120),Z774,Z774⟩,⟨(R u127 Z1589 127),(R Z5672 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2260,(R (R Z7198 u80 80) u108 108),Z2260,Z2260⟩⟩,⟨⟨(R Z295 u69 69),Z3473,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4845 u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1787,(R (R Z5850 u112 112) u120 120),Z1787,Z1787⟩,⟨(R u121 Z2541 121),(R Z7596 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z462,Z3653,Z462,Z462⟩,⟨(R u71 Z1169 71),(R Z5256 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6626,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2674⟩,⟨⟨Z569,Z3822,Z569,Z569⟩,⟨Z1386,(R Z5461 u120 120),Z1386,Z1386⟩,⟨(R u57 Z2102 57),Z6898,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4666 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5700 u100 100),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨Z2332,Z7314,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z320 71),Z3527,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨Z1821,Z5998,Z1821,Z1821⟩,⟨Z2593,(R Z7692 u92 92),Z2593,Z2593⟩⟩,⟨⟨Z485,Z3707,Z485,Z485⟩,⟨(R u84 Z1219 84),(R Z5320 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1972,(R Z6738 u92 92),Z1972,Z1972⟩,Z2738⟩,⟨⟨Z631,Z3864,Z631,Z631⟩,⟨Z1413,(R Z5548 u120 120),Z1413,Z1413⟩,⟨(R (R Z2161 u46 46) u58 58),Z6953,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z4749,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R Z5758 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,(R (R Z7470 u80 80) u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z341 7),Z3570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,(R Z4992 u100 100),Z1103,Z1103⟩,⟨Z1837,Z6226,Z1837,Z1837⟩,⟨Z2632,(R Z7760 u92 92),Z2632,Z2632⟩⟩,⟨⟨Z523,Z3738,Z523,Z523⟩,⟨(R u121 Z1279 121),(R Z5375 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2007 71),(R Z6840 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2803 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4111 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),(R Z5614 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2210,(R Z6995 u92 92),Z2210,Z2210⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3433,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z4806 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,(R (R Z5799 u112 112) u120 120),Z1755,Z1755⟩,⟨(R Z2449 u112 112),(R Z7557 u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3609,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5205 u120 120),Z1129,Z1129⟩,⟨Z1905,Z6442,Z1905,Z1905⟩,⟨Z2656,(R Z7823 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z550,Z3784,Z550,Z550⟩,⟨(R Z1340 u92 92),(R Z5415 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2047,(R Z6879 u108 108),Z2047,Z2047⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z716 7),(R Z4457 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5644 u120 120),Z1553,Z1553⟩,⟨Z2244,(R Z7053 u80 80),Z2244,Z2244⟩,(R (R Z3118 u108 108) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39992 ok39992)
