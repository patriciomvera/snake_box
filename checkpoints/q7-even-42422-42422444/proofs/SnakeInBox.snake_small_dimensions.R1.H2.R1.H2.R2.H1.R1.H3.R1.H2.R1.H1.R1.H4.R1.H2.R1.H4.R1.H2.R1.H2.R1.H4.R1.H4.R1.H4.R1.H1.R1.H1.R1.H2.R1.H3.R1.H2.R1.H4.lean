import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s39949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 7305793435686459179020) (lf 57349)) (node (lf 10773348923200854310916) (lf 125354526933016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132727140421) (lf 139653412798566) (lf 51132727140421) (lf 51132727140421)) (node (lf 59930565173291) (lf 1144046255204073544) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 9740205143287027277830) (lf 3424633) (lf 8191237155624174780436) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 16643981340) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1026940568519524396) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 9150666044325327929434) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 12214255627) (lf 7674737332057157451802) (lf 14026940553)) (node (lf 135801968320663) (lf 981901273039798300) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 9372026953419035902006) (lf 122060489244826) (lf 122060489244826)) (node (lf 16712016057) (lf 828744803935240200) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738724379) (lf 131948912050187) (lf 7453376415266868084784) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 14630469690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 1144026463994478656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 8191237149027105013768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3473749) (lf 6272586620770541846548) (lf 1597573)) (node (lf 127005338427555) (lf 819738699897421848) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 4295442476) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 9371927886321861476428) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42334217805837) (lf 3408255) (lf 8781695095570539806740) (lf 42334217805837)) (node (lf 131953275027600) (lf 100059853537308) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308434414017740820) (lf 1080992560946429996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367650955440) (lf 666609718516678668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 15033171979) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1053965465221333020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 128649974579258) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388927) (lf 6493992579054663139336) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946329101) (lf 981896878281670732) (lf 999907981276201030) (lf 1946329101)) (node (lf 56629748359235) (lf 16107044928) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777123) (lf 1053967664244621376) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 95668988559498) (lf 1116976278525247512) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 125351036977196) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 8412697198885266473044) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 10201653272) (lf 828755799991205910) (lf 647215)) (node (lf 12013838485) (lf 128649974464540) (lf 12013838485) (lf 12013838485)) (node (lf 2023575) (lf 100060390490166) (lf 2023575) (lf 2023575)) (node (lf 2023635) (lf 5682227753418909384712) (lf 2023635) (lf 2023635))) (node (node (lf 14295441557) (lf 3892674567) (lf 8560145025396877279270) (lf 14295441557)) (node (lf 139650796011694) (lf 1144050653250650140) (lf 139650796011694) (lf 139650796011694)) (node (lf 17114587295) (lf 1053962166686400570) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 828755799051681800) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 8560181067388035842110) (lf 14966579355)) (node (lf 57729796874309) (lf 125358016593996) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 981901273039798344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 6493929530858903093260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3244399) (lf 7674638249566820237332) (lf 1105927)) (node (lf 3288719403) (lf 9150620972045170425880) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 981896874993221676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735783) (lf 8855491114249139077204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581133446) (lf 3892543495) (lf 8560181045397803286550) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 119852807815196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711852185) (lf 1080963973643829302) (lf 16711852185) (lf 16711852185)) (node (lf 17114800375) (lf 6124985639985762959368) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 139646432804875) (lf 1044936280029069354) (lf 12282224791)) (node (lf 15235326147) (lf 12214337590) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1144046255204073530) (lf 15369789635) (lf 15369789635)) (node (lf 3162383) (lf 891813890416492552) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 954846689523630104) (lf 8191264204709729747014) (lf 1335331)) (node (lf 129206375243971) (lf 131956025983066) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642313) (lf 1053965465221333064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 828753600296828940) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3391821) (lf 6051207677487115059220) (lf 548869)) (node (lf 125355399856260) (lf 136349643374616) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 136355548954736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261609002) (lf 8412670172889455689804) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 83572078723204) (lf 3539321) (lf 7674737328758622568468) (lf 83572078723204)) (node (lf 8781505959783715651750) (lf 4295327772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1117012562409111596) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 8855491123045232099428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1105984) (lf 828755800930730020) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1053958868151468060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 116553870213178) (lf 6510321755) (lf 6510321755)) (node (lf 1007707) (lf 7674521149379438624776) (lf 1007707) (lf 1007707))) (node (node (lf 85232590831888008332066826) (lf 116553870278663) (lf 882809992917844030) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 15704342586) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 1053958868151468096) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293467) (lf 7674737322161552801800) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3440987) (lf 7305604288900155785236) (lf 1204363)) (node (lf 1035923583015338118) (lf 981868287690752024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 119852807700524) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 8634103159368411021388) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017453136398098442) (lf 83571943604235) (lf 6272631657866327261206) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 981884780365135900) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1144046255204073516) (lf 14295916693) (lf 14295916693)) (node (lf 958563) (lf 101166210785318) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 15435874315) (lf 828755801064947750) (lf 1220629)) (node (lf 35738356244535) (lf 1080989262411497500) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 981896874993221690) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 140204243140798) (lf 8560027915313891016712) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 253979) (lf 1117004867103031372) (lf 1044946176573243466) (lf 253979)) (node (lf 12027736542807803314182) (lf 14227767368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777095) (lf 1053968763756265536) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 8191102047635353419796) (lf 4630683653)) (node (lf 1053937981793255562) (lf 8043735262827291246616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 136347495432236) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 9150566961834990714964) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 918817895927611416) (lf 7674638250666331865110) (lf 1302673)) (node (lf 1351829) (lf 112155286831132) (lf 1351829) (lf 1351829)) (node (lf 14966907031) (lf 1026920777310011446) (lf 14966907031) (lf 14966907031)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 30238247673875) (lf 116557292929068) (lf 7453376409769309945894) (lf 30238247673875)) (node (lf 1144019320927797406) (lf 589868) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338129) (lf 1053965465221333050) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 8781415865796572561416) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 1080990363735162982) (lf 7453376426261984362564) (lf 999903581552459926)) (node (lf 12101532530700077023300) (lf 139651667968076) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 1053958868151468104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 8559964867118130970636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3342703) (lf 882806691967041556) (lf 581639)) (node (lf 3154468903) (lf 12214255644) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 1053954470104891436) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735727) (lf 9372026969911710318676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 112159246352412) (lf 7305658335394219212826) (lf 3288473613)) (node (lf 105015777091751) (lf 128649974579228) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398212635) (lf 8043699250522946633782) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114783975) (lf 7231790284410349322248) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 125351036928011) (lf 8781541985277836836906) (lf 13745439023113)) (node (lf 14161633475) (lf 119858981978166) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 119852807815232) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 1044936277747367944) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1053925882802176024) (lf 8560289158177139441734) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 128657893703776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 1035953265466703944) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342661) (lf 7453250294686092181516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 828744804740546580) (lf 286739)) (node (lf 56628540137507) (lf 918817891967926296) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 100059853537324) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 9150539935839179931724) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 3391869) (lf 7674755343157132083220) (lf 221195)) (node (lf 35737416605713) (lf 119852807585820) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 1080987063388209196) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 9150639029324633423974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570224147) (lf 589835) (lf 7010555471708161441828) (lf 5570224147)) (node (lf 16711622839) (lf 1008926169741606940) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 126450682822714) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595868) (lf 6125012661583527231496) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 981871590588432522) (lf 125353386082376) (lf 891820490707484740) (lf 981871590588432522)) (node (lf 125908377182341) (lf 589888) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 1053962166686400576) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244321) (lf 7674755336560062316552) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3178845) (lf 6493992585651732906004) (lf 1597587)) (node (lf 1400875) (lf 1026904284635594776) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 131948912001068) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 8855473095452583051340) (lf 7315693645) (lf 7315693645))) (node (node (lf 112159649513604) (lf 116557292929035) (lf 7305649325995941199894) (lf 112159649513604)) (node (lf 1466515) (lf 4295442460) (lf 1466515) (lf 1466515)) (node (lf 1827027) (lf 918834384642457654) (lf 1827027) (lf 1827027)) (node (lf 974899) (lf 114361558327376) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 16107044875) (lf 882806693175001126) (lf 10182981044251920580612)) (node (lf 69823350956063) (lf 1080990361923141660) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862875) (lf 981901273039798330) (lf 140202833862875) (lf 140202833862875)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1080980467862077524) (lf 1044957171689521246) (lf 2080595991)) (node (lf 15503843527) (lf 15435874376) (lf 15503843527) (lf 15503843527)) (node (lf 128108608413863) (lf 954875276826345544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 7453151215494289850380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 828755799856988180) (lf 13221568645)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 119852807815212) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 9150593983432754987092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 1026904286984699928) (lf 999900282413105174) (lf 1433739)) (node (lf 30239992635415) (lf 125351036977180) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843413) (lf 1144014369366474806) (lf 1843413) (lf 1843413)) (node (lf 958549) (lf 7453115184498247565320) (lf 958549) (lf 958549))) (node (node (lf 10256632915856673923078) (lf 125353654517804) (lf 828759099868315690) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 15033172012) (lf 4765294659) (lf 4765294659)) (node (lf 15101313232) (lf 1117018059967332410) (lf 15101313232) (lf 15101313232)) (node (lf 3293449) (lf 7305703361494888349704) (lf 3293449) (lf 3293449))) (node (node (lf 4362313745) (lf 1117021359777448042) (lf 8781541999571487998020) (lf 4362313745)) (node (lf 58829979623499) (lf 128657088397396) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 1008926169741606984) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162431) (lf 7010456379322219577356) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1044936278552674324) (lf 1630343)) (node (lf 7449468967) (lf 13690830876) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670284) (lf 981901273039798316) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773485231) (lf 9371954915616207143002) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957257) (lf 119856096296988) (lf 8560054946807259938842) (lf 5435957257)) (node (lf 135802102669479) (lf 954875276826345500) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 8855419040162426601526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 8191020976244990836744) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 131948912001035) (lf 855785096081817648) (lf 101715094462601)) (node (lf 55530505150531) (lf 128655075131446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 131948912115776) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 7453340364479616499720) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 100065759117336) (lf 8781695128555888640080) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 126459138850916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1144039658134208584) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260743) (lf 8560081960708442816524) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 7674521155976508391444) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1080947480969183256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362968260748) (lf 1035927976698888236) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139978) (lf 8486484170782192386124) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1269899) (lf 3506557) (lf 8191291198819703324692) (lf 1269899)) (node (lf 11216124826914795126800) (lf 131948911886364) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 1117018059967332396) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 9372063010803357253738) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 14630838362) (lf 891813892295540772) (lf 12013707411)) (node (lf 34638576115739) (lf 1117012562409111580) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 119852807815226) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529086) (lf 7674539163777948139528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946378261) (lf 136347495497739) (lf 1044942878038360132) (lf 1946378261)) (node (lf 1026937276495052932) (lf 15033172032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1035951066443415616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162407) (lf 8560289124092278980616) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3277151) (lf 8191093040436098662420) (lf 872488965)) (node (lf 58827831861283) (lf 981868287690866712) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 112155286831148) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 9371999943915899535436) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 131950455947275) (lf 7231871356900223533078) (lf 385035)) (node (lf 12416606373) (lf 119852807700508) (lf 12416606373) (lf 12416606373)) (node (lf 2023647) (lf 1035927976698921014) (lf 2023647) (lf 2023647)) (node (lf 811059) (lf 936856482887630916) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 16643981323) (lf 999900283486847014) (lf 117108257235091)) (node (lf 96114251522628260181950494) (lf 1117021358502264860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 1080980466318344250) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260675) (lf 8191102041038283653128) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 1080983766396960858) (lf 8560172060188781084734) (lf 6375596055)) (node (lf 40136939708425) (lf 17046683720) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1035940071326974024) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260721) (lf 8781316788803793485836) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 828759098391920660) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 9371954879332323426328) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843385361) (lf 128649974579244) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090855) (lf 8634112170965712289876) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 1105948) (lf 8191237156723686408214) (lf 1695879)) (node (lf 11437260579116744491030) (lf 136347495432220) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843353) (lf 1008906378532159542) (lf 1843353) (lf 1843353)) (node (lf 8121147447) (lf 8781280757807751200776) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 128652189450284) (lf 855785095679164458) (lf 10671562903)) (node (lf 6644359235) (lf 16107044908) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1080992560946430010) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 8560081958509419560968) (lf 3244301) (lf 3244301))) (node (node (lf 10625612833327407104016) (lf 1144046255204073483) (lf 8781587035567761784900) (lf 10625612833327407104016)) (node (lf 99740291233317385855918090) (lf 123159932829786) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 1080983764853276744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 8559982881516640485388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 8560145015501272629268) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 15301640220) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 1053958868151468076) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 9150621008329054142554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 131950455947292) (lf 936849887898239002) (lf 9731940489)) (node (lf 100617327796375) (lf 1053954470104891420) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 8855473083357955145782) (lf 122610245066907) (lf 122610245066907)) (node (lf 1693419988264583272) (lf 6051207670890045292552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416393365) (lf 116557561364544) (lf 1044936280431722544) (lf 12416393365)) (node (lf 55531042086981) (lf 524346) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 981896874993221696) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227927) (lf 8781505937789120135176) (lf 3227927) (lf 3227927))) (node (node (lf 15235113123) (lf 112160387203096) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710789) (lf 139653278580836) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549880548) (lf 1144040757645852744) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457353) (lf 909828289194442764) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7453367388276404027404) (lf 90117)) (node (lf 1315106069256880132) (lf 126454038577176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 131957099724906) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 1144050653250650184) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 684626317392527492) (lf 3449251) (lf 8560172037099036901396) (lf 684626317392527492)) (node (lf 12819226791) (lf 17046683676) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1035947767908483116) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 9372026973210245202010) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202705) (lf 12214951990) (lf 8560199061995336056858) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 1008922871206674460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 9372062982216054931510) (lf 122060489179290) (lf 122060489179290)) (node (lf 136905708339384) (lf 7231799291609604079624) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 50031738740763) (lf 139646432968715) (lf 8191246178216592326704) (lf 50031738740763)) (node (lf 97926681115943860034904068) (lf 15033172026) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127558718603460) (lf 981901273039798336) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195163) (lf 8560172030501967134728) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3490133) (lf 828747003763834900) (lf 1204359)) (node (lf 127005875298467) (lf 9371765728147973521432) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 4832313388) (lf 5436465223) (lf 5436465223)) (node (lf 7584194667) (lf 8412724216084984234060) (lf 7584194667) (lf 7584194667))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 828747003898052630) (lf 80999653353768227677749252)) (node (lf 131953275027600) (lf 100060390408220) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726246480931749908) (lf 1117021358502264876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507124760752) (lf 666609718919331852) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 15301927012) (lf 7453376408669798318116) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1117015860944044060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701855) (lf 131948912115770) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 828752500516749320) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6241361941) (lf 1026932874287022156) (lf 1044943977549987910) (lf 6241361941)) (node (lf 56630151028807) (lf 16643981376) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 1080989262411497536) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7305658332095684329492) (lf 2483134469)) (node (lf 1053937981793255562) (lf 1143997876692123672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972615) (lf 126450682822700) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 8486484175180238897236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 10200743947) (lf 7231889371298733047830) (lf 81605370723245044590002182)) (node (lf 1515685) (lf 131948912001052) (lf 1515685) (lf 1515685)) (node (lf 14967005383) (lf 918834384642506806) (lf 14967005383) (lf 14967005383)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 3892674571) (lf 7305793449980110340134) (lf 14295408773)) (node (lf 139650796011678) (lf 12214255660) (lf 139650796011678) (lf 139650796011678)) (node (lf 9371954918371161129118) (lf 1080983764853276730) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 1035953267681312868) (lf 8781541996272953114686) (lf 12819095703)) (node (lf 44535120437257) (lf 126457528238156) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 1008922871206674504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 828744804203675660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3260783) (lf 8560081965106489327636) (lf 73735)) (node (lf 3288719399) (lf 9150638986443679940632) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1008918473160097836) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 9150639019429028773972) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 4295196679) (lf 8560226081394077073430) (lf 1187857)) (node (lf 105015777091763) (lf 123151745351708) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950489) (lf 1116992771199664182) (lf 16711950489) (lf 16711950489)) (node (lf 16712130791) (lf 6493920521460625080328) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 1080963973643681803) (lf 7453340383171314171946) (lf 6715326495144419672198)) (node (lf 13624729795) (lf 12214403126) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1144050653250650170) (lf 15369789603) (lf 15369789603)) (node (lf 3211535) (lf 909828288926007304) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 981868287690506264) (lf 8781560015069509140550) (lf 2617548835)) (node (lf 129207314784459) (lf 136354072559706) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282160193960349040712) (lf 1080987063388209224) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 6124994653782087483412) (lf 155659)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 139654083887216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 8486457149184428113996) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83572548509830) (lf 3187075) (lf 8191246162823429537812) (lf 83572548509830)) (node (lf 1450033) (lf 4832198684) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1144034160575987756) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 9150639028225121796196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 524299) (lf 7010528450110397169700) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1080980466318344220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 119852807749690) (lf 6241869909) (lf 6241869909)) (node (lf 1007675) (lf 8191029983444245594120) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 116553870278667) (lf 891817192172601406) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 16107044922) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718357668) (lf 1144030862041055296) (lf 127558718357668) (lf 127558718357668)) (node (lf 3490077) (lf 8191246156226359771144) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3473755) (lf 7674539170375017906196) (lf 1335435)) (node (lf 1035927981061849222) (lf 1053925882802421784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 125351036928044) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 8855464088253328293964) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174300680324) (lf 1105931) (lf 6493992586751244533782) (lf 79174300680324)) (node (lf 3959873587) (lf 1008906378532012060) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1144050653250650156) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007735) (lf 101166210834470) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 15436177510) (lf 828759099599880230) (lf 46731190542357)) (node (lf 35738356244511) (lf 1117018059967332380) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382577569822) (lf 1053954470104891450) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 140203706269886) (lf 6494001586253917896712) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 253975) (lf 1008922874092453972) (lf 999913478834339920) (lf 253975)) (node (lf 12027736546106405347334) (lf 14630469704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777063) (lf 1144040757645852736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8560036929110215540756) (lf 9463472261)) (node (lf 26941055131685) (lf 9150539907251877609496) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 139646432968748) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 9371927890719907987540) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 954846692946640920) (lf 882806692101259286) (lf 1433745)) (node (lf 101167016476820) (lf 116553870213148) (lf 101167016476820) (lf 101167016476820)) (node (lf 16577716375) (lf 1035927976698970166) (lf 16577716375) (lf 16577716375)) (node (lf 135255098540210) (lf 828739306377019400) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 30238650343447) (lf 119852807585803) (lf 8191246172719034187814) (lf 30238650343447)) (node (lf 4362592305) (lf 13690830892) (lf 4362592305) (lf 4362592305)) (node (lf 6510321745) (lf 1144037459110920250) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 828759097586614280) (lf 3211529) (lf 3211529))) (node (node (lf 4362330141) (lf 1117019160485757030) (lf 7674737355146901635140) (lf 4362330141)) (node (lf 12101532530700077006856) (lf 119860995244116) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9076870067985174806694) (lf 1080980466318344264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 8781325796003048243212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3408241) (lf 891813891221798932) (lf 1122439)) (node (lf 4228243499) (lf 475164) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1080976068271767596) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485287) (lf 8486511200076538052698) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957261) (lf 112159514787868) (lf 6494019610548032061466) (lf 5435957261)) (node (lf 105015777091735) (lf 131948912115740) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 9371864823832450269238) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089207) (lf 7305577260705321746440) (lf 2089207) (lf 2089207))) (node (node (lf 1677910025) (lf 128649974464523) (lf 8560199070791429079082) (lf 1677910025)) (node (lf 15235375299) (lf 123157516910646) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 123151745351744) (lf 15772442819) (lf 15772442819)) (node (lf 3326223) (lf 1071957875511640072) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1116976278524887064) (lf 8781650087062056714310) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 131956428636256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1053967664244621384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 8560054939110678544396) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7231799298206673846292) (lf 548883)) (node (lf 56628540203047) (lf 1008889885857513496) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 100060390408236) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962027) (lf 9371900864724097204300) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 3416479) (lf 8191264177221939052564) (lf 352267)) (node (lf 62126769446957) (lf 123151745122332) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1117015860944044076) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 9150666050922397696102) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5570256915) (lf 1138760) (lf 7305703376888051138596) (lf 5570256915)) (node (lf 136901614297241) (lf 1035947767908483100) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321741) (lf 136347495432250) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 828747002958528520) (lf 2089087) (lf 2089087))) (node (node (lf 119857371897994) (lf 128652189450312) (lf 909834889216999492) (lf 119857371897994)) (node (lf 1026937276964839618) (lf 13690830912) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273252903) (lf 1080983764853276736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 8560199052099731406856) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3162463) (lf 828752501322055700) (lf 1597603)) (node (lf 32438747504683) (lf 1053925882802470936) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 136347495383084) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 9371981929517390020684) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 119855827861515) (lf 7674584207470803320854) (lf 253969)) (node (lf 12282388643) (lf 4832313372) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 981884780365168694) (lf 1728711) (lf 1728711)) (node (lf 1007715) (lf 891817187676307518) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046450943836164) (lf 16107266160) (lf 891813892429758502) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 1117019159478976540) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321423) (lf 1008922871206674490) (lf 15101321423) (lf 15101321423)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 1071984267011932264) (lf 4228112411)) (node (lf 1035941177349128326) (lf 15704342600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 981896874993221704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 7674512144379207122956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 7231889370199221420052) (lf 10000375941)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 123151745351724) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567638062) (lf 8634103163766457532500) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 1044936278686892054) (lf 1695883)) (node (lf 34638307581975) (lf 126450682822684) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040021) (lf 918834384642572342) (lf 2040021) (lf 2040021)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 126450682658823) (lf 7010555475006696325162) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 15301640236) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1144039658134208570) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 7453277314084833198088) (lf 3326217) (lf 3326217))) (node (node (lf 6509797393) (lf 1144042956669141003) (lf 8560199085085080240196) (lf 6509797393)) (node (lf 58829979639883) (lf 131955623329876) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273498697) (lf 1026940568519524424) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244351) (lf 7231817308207136849932) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1071957876316946452) (lf 1122313)) (node (lf 7449600047) (lf 14227767324) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1008922871206674476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773452495) (lf 9150612001129799385178) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 401425) (lf 123154362794012) (lf 8560081968405024210970) (lf 401425)) (node (lf 135802102669463) (lf 981896874993221660) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 9371927874227233570870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023607) (lf 8559955857719852957704) (lf 2023607) (lf 2023607))) (node (node (lf 10268893321) (lf 131950724382778) (lf 882806693846089776) (lf 10268893321)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 136347495497792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 7674701293364533772296) (lf 3277077) (lf 3277077))) (node (node (lf 12013854883) (lf 10201022488) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 128658162139236) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 1053968763756265544) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293511) (lf 855785093665898508) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8191029990041315360788) (lf 1138821)) (node (lf 10847144912193109417990) (lf 1116976278525018136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713499443340) (lf 1080963973643681836) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139946) (lf 8634058123372137234508) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1400971) (lf 3539325) (lf 8560226080294565445652) (lf 1400971)) (node (lf 11216124835161333678096) (lf 136347495268380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51132995625029) (lf 1144039658134208556) (lf 51132995625029) (lf 51132995625029)) (node (lf 132506789224625) (lf 9372063014101892137072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 14630871130) (lf 936849888569327652) (lf 14161191059)) (node (lf 34638576050203) (lf 1144034160575987740) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 123151745351738) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 8559982879317617229832) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1946378253) (lf 136348770959432) (lf 1071964475802632260) (lf 1946378253)) (node (lf 8412670172895966150788) (lf 15301640256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65427854647335) (lf 1053965465221333056) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211559) (lf 8781695088973470040072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 6272640663966070390804) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1008889885857742872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 116553870213164) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 9150666036628746534988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647179) (lf 83564762955783) (lf 7305658333195195957270) (lf 647179)) (node (lf 12416606357) (lf 123151745237020) (lf 12416606357) (lf 12416606357)) (node (lf 1826967) (lf 1080963973643714614) (lf 1826967) (lf 1826967)) (node (lf 679987) (lf 1044942873944719428) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 16644137080) (lf 1044936279760633894) (lf 14295408787)) (node (lf 140200551833775) (lf 1144042956669141020) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 1008926169741606970) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 1117012563415990362) (lf 7453376422963449479230) (lf 6375858207)) (node (lf 57729796874311) (lf 116561923440716) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 1053954470104891464) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309873) (lf 6051207673089068548108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 7231916391796985692180) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 8855464059666025971736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 131948912115756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203907735787) (lf 8855473099850629562452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433759) (lf 229387) (lf 8560172038198548529174) (lf 1433759)) (node (lf 11437512784544503578662) (lf 139646432968732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2039961) (lf 1026920777310076982) (lf 2039961) (lf 2039961)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 131950455947308) (lf 882806693443436586) (lf 12282175639)) (node (lf 13356277955) (lf 16643981356) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 1117021358502264890) (lf 7181459523) (lf 7181459523)) (node (lf 3260685) (lf 8781442887394336833544) (lf 3260685) (lf 3260685))) (node (node (lf 10625756948515482959888) (lf 10200776728) (lf 8560289157077627813956) (lf 10625756948515482959888)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 1117012562409111624) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 828752500785184780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7305793440084505690132) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 15435874332) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898653840) (lf 1117009263874179116) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372026984762365821102) (lf 8855491117547673960538) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879456909) (lf 136348770959388) (lf 999900282681540634) (lf 11879456909)) (node (lf 105015642742935) (lf 1080976068271767580) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 9371981917422762115126) (lf 122610245001371) (lf 122610245001371)) (node (lf 206716307161204) (lf 6124994647185017716744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416393353) (lf 119856096297024) (lf 8560145030894435418160) (lf 12416393353)) (node (lf 55530505150469) (lf 589882) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108474425541) (lf 1026932871938015296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 116558433779736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 128658296356966) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1080992560946430024) (lf 1925227) (lf 1925227)) (node (lf 3490121) (lf 936849886958714892) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 7453376395475658784780) (lf 155653)) (node (lf 15369281699) (lf 128653061865496) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 136355146301546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076604459) (lf 8043735291414593568844) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 684626317392527492) (lf 3473785) (lf 8781532965983954173972) (lf 684626317392527492)) (node (lf 16040452263) (lf 100059182366748) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1053962166686400556) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913489) (lf 8855464099248444571744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845489248239752) (lf 475147) (lf 8560226083593100328986) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1026937269984591900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 4832362554) (lf 120410617757850) (lf 120410617757850)) (node (lf 1040507) (lf 7305586267904576503816) (lf 1040507) (lf 1040507))) (node (node (lf 50031738707987) (lf 112159246352456) (lf 8781541988576371720240) (lf 50031738707987)) (node (lf 117111747289283) (lf 15301640250) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718603428) (lf 1008922871206674496) (lf 127558718603428) (lf 127558718603428)) (node (lf 3244315) (lf 8781532959386884407304) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3359067) (lf 7010456383720266088468) (lf 1335431)) (node (lf 127005875364007) (lf 83567179153432) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 112155286781996) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 8634085144969901506636) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 7305604289999667413014) (lf 81000833945388945089052676)) (node (lf 131953275027600) (lf 918834384642424860) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308438262509764628) (lf 1144042956669141036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132506722107568) (lf 936830094205911060) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14161240211) (lf 15301959780) (lf 8560181053094384680996) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1144037459110920220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756454942) (lf 136347495497786) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 140204243271902) (lf 7010501413119470108680) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10478164980977407000588) (lf 1026932874555457612) (lf 1071965575314260038) (lf 10478164980977407000588)) (node (lf 12027628456416746422278) (lf 17046683712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643239) (lf 1117018059967332416) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7453232284685629177876) (lf 4630618117)) (node (lf 128654538793098) (lf 9150503878454858579992) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040714439) (lf 128649974513708) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 8634058127770183745620) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 10201686040) (lf 7231916392896497319958) (lf 1187979)) (node (lf 1515669) (lf 139646432919580) (lf 1515669) (lf 1515669)) (node (lf 14161600663) (lf 981884780365217846) (lf 14161600663) (lf 14161600663)) (node (lf 1859795) (lf 6124949611188743929864) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 9328656428) (lf 7674728331454972461094) (lf 954846693886673028)) (node (lf 139650795946142) (lf 475180) (lf 139650795946142) (lf 139650795946142)) (node (lf 1843297) (lf 1117012562409111610) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7674611221371986198536) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 1144039658134208523) (lf 8560226103384309628990) (lf 14966579351)) (node (lf 57729259970569) (lf 128656551526476) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 1026937269984591944) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 7305586270103599759372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3285391) (lf 8781442893991406600212) (lf 188423)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 1026932871938015276) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 9371999948313946046548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 9328656412) (lf 828752501724708890) (lf 1140957193)) (node (lf 101717107957927) (lf 125351037042716) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966616) (lf 1144014369366540342) (lf 136354475966616) (lf 136354475966616)) (node (lf 2040055) (lf 828743704423596040) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 9328656442) (lf 8560172049193664806954) (lf 1253401)) (node (lf 14161600707) (lf 112162400469046) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 112155286896704) (lf 15772475619) (lf 15772475619)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1026904284635299864) (lf 8191291226307494019142) (lf 2885984291)) (node (lf 129207314800843) (lf 139652607492186) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044872) (lf 1117015860944044104) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195205) (lf 828755799320117260) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 6272568606372032331796) (lf 286731)) (node (lf 30239724199971) (lf 83566776385560) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082885) (lf 139654620758136) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288167125515646877738) (lf 8634031101774372962380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1138699) (lf 3219847) (lf 8560181044298291658772) (lf 1138699)) (node (lf 35737416622125) (lf 112155286667292) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1026943867054456876) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992464) (lf 9150666049822886068324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 1138752) (lf 8560054952304818077732) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1117009263874179100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 123151745286202) (lf 6241869901) (lf 6241869901)) (node (lf 1007725) (lf 8559964864919107715080) (lf 1007725) (lf 1007725))) (node (node (lf 120407194820755) (lf 119856096297032) (lf 936853188446388286) (lf 120407194820755)) (node (lf 117111747289221) (lf 16643981370) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1008926169741606976) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 8560181037701221892104) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3490139) (lf 8191048004439824875540) (lf 1597579)) (node (lf 1035927981531652230) (lf 1143997876692008984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 126450682773548) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 9150611993433217990732) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 100064618266635) (lf 828752501456273430) (lf 918813498284261508)) (node (lf 1499315) (lf 1080963973643681820) (lf 1499315) (lf 1499315)) (node (lf 14295802005) (lf 100059853570102) (lf 14295802005) (lf 14295802005)) (node (lf 974947) (lf 855775196517744678) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 15704612970) (lf 7305703377987562766374) (lf 10182728842672787832836)) (node (lf 69823350956091) (lf 1144039658134208540) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 1080976068271767610) (lf 15101321435) (lf 15101321435)) (node (lf 1148553160883421374) (lf 828753600028393480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 516127) (lf 1026937272333533268) (lf 1044949475108126800) (lf 516127)) (node (lf 12027736546106338197510) (lf 15033172040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288199) (lf 1117024657037197376) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 8781397857995132813332) (lf 10000343173)) (node (lf 26941055131661) (lf 8634058094784834912280) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 112155286896684) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 8486511196778003169364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 981868290710913048) (lf 891813891356016662) (lf 1695889)) (node (lf 1499191) (lf 119852807749660) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 1080963973643763766) (lf 16577519767) (lf 16577519767)) (node (lf 991349) (lf 7231754255613330292744) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 125353386082348) (lf 8781541983078813581350) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 14227767340) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 1053967664244621370) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 7010555456314998652936) (lf 3227913) (lf 3227913))) (node (node (lf 4362313753) (lf 1080992562489983082) (lf 8191246189211708604484) (lf 4362313753)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1117009263874179144) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 6272586616372495335436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3457393) (lf 909828289731313684) (lf 1237127)) (node (lf 7449468971) (lf 524316) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 1117004865827602476) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411994799) (lf 8634085152666482901082) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 139273) (lf 116557292929052) (lf 7010528444612839030810) (lf 139273)) (node (lf 135802505339063) (lf 136347495497756) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 8265123229802647207990) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783927) (lf 7453151213295266594824) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677893641) (lf 128652189450298) (lf 8560226092389193351210) (lf 1677893641)) (node (lf 1613893) (lf 125356540198966) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 125351037042752) (lf 15772442787) (lf 15772442787)) (node (lf 3178773) (lf 7231979435594699227144) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 1143997876691763224) (lf 8191291228506517274698) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 136354475212896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803301) (lf 1080989262411497544) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 828759097855049740) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 7305586274501646270484) (lf 548899)) (node (lf 10846928735012479320070) (lf 1026904284635430936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968260804) (lf 981884780365135916) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411765419) (lf 8265123241897275113548) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 3441021) (lf 8560199058696801173524) (lf 614411)) (node (lf 62126769446929) (lf 125351036813340) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 1053967664244621356) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 9372063008604333998182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 13691314252) (lf 8560081973902582349860) (lf 10134659219)) (node (lf 16711622809) (lf 1053962166686400540) (lf 16711622809) (lf 16711622809)) (node (lf 6510321693) (lf 112155286896698) (lf 6510321693) (lf 6510321693)) (node (lf 69826438225983) (lf 7231817306008113594376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857170497674) (lf 131950724382792) (lf 936856486981271620) (lf 119857170497674)) (node (lf 954875284410613892) (lf 14227767360) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 56631493189671) (lf 1144034160575987776) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195173) (lf 8781559980984648679432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1116976278525181976) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 139646432919596) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 8855491109851092566092) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 123154362793995) (lf 8560027923010472411158) (lf 385041)) (node (lf 12282388627) (lf 112155286781980) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 1008906378532044854) (lf 1728663) (lf 1728663)) (node (lf 1007699) (lf 1044939575007182910) (lf 1007699) (lf 1007699))) (node (node (lf 10182981046451145187332) (lf 16643981319) (lf 909828290939273254) (lf 10182981046451145187332)) (node (lf 96111964126363120197550110) (lf 1144040757645852700) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114603743) (lf 1035944469373550650) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 7453232278088559411208) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1026940570868416602) (lf 7305793463174249873470) (lf 6375596059)) (node (lf 44535120453701) (lf 16107044936) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 1008918473160097864) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 7305676346494193844244) (lf 11074117765)) (node (lf 59926672416781) (lf 8634085116382599184408) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 125351037042732) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332299202606) (lf 9150611997831264501844) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 1116976279532273688) (lf 7305793441184017317910) (lf 1302663)) (node (lf 65425170161703) (lf 128649974513692) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745049) (lf 954863182198407222) (lf 1745049) (lf 1745049)) (node (lf 8523817079) (lf 8190984947447971807240) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 126453166161964) (lf 7305703380186586021930) (lf 10268893331)) (node (lf 5033746499) (lf 15435874348) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1080990361923141690) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 7674638242969750470664) (lf 3178765) (lf 3178765))) (node (node (lf 6510092317) (lf 1117024658043895920) (lf 8191291225207982391364) (lf 6510092317)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 1035947767908483144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 7305766418486741418004) (lf 40133852209157)) (node (lf 11879702699) (lf 14630469660) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360118928) (lf 1026937269984591916) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762366017742) (lf 8634112174264247173210) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 663569) (lf 123154631229468) (lf 882806692369694746) (lf 663569)) (node (lf 105015642841255) (lf 1008918473160097820) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 9371954895824997842998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2039929) (lf 8781316786604770230280) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 136348770959418) (lf 891813893100847152) (lf 12416393367)) (node (lf 55530505183301) (lf 136351656640566) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 139646433034304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 8191210127429340741640) (lf 3162391) (lf 3162391))) (node (node (lf 15235080355) (lf 10201071640) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 131956697071716) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 1080990361923141704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342663) (lf 882806691430170636) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8559964871516177481748) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 819738698957897752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 1116992771199516716) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857655943338) (lf 8855419052257054507084) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 3359103) (lf 8781587009179482718228) (lf 1663115)) (node (lf 11879694480) (lf 139646432804892) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509879364) (lf 1053968763756265516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124957392) (lf 101164197519368) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403111059) (lf 15033171975) (lf 1044936279626416164) (lf 10403111059)) (node (lf 32439015923739) (lf 1026943867054456860) (lf 32439015923739) (lf 32439015923739)) (node (lf 105180088500219139439820828) (lf 125351037042746) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14093884496544365527102) (lf 6125057697579801018376) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6241361947) (lf 954875280248963148) (lf 909835988728627270) (lf 6241361947)) (node (lf 1026937276964839556) (lf 15435874368) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798918) (lf 1117015860944044096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 5534689831825006821388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 6494001592850987663380) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1026904284635660312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 119852807749676) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 9372026965513663807564) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385055) (lf 83571943637016) (lf 8560036930209727168534) (lf 385055)) (node (lf 1466533) (lf 125351036928028) (lf 1466533) (lf 1466533)) (node (lf 2023623) (lf 1116992771199549494) (lf 2023623) (lf 2023623)) (node (lf 111830139851395718072385586) (lf 5460866824533992112136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876933) (lf 17046683659) (lf 1071957877524906022) (lf 10268876933)) (node (lf 140200551833759) (lf 1117024657037197340) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 1026940568519524410) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 7674737351848366751806) (lf 10671579287)) (node (lf 44535120453641) (lf 119860458373196) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1080976068271767624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326257) (lf 6124994649384040972300) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 7305703368091958116372) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 9150611964845915668504) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553901283135817486237712) (lf 136347495497772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 9150621005030519259220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 1138716) (lf 8781532967083465801750) (lf 1695903)) (node (lf 11437512784544503578646) (lf 112155286896668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950549) (lf 1035927976699035702) (lf 16711950549) (lf 16711950549)) (node (lf 8523800631) (lf 5682263782215928414216) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 131950724382764) (lf 891813892698193962) (lf 100615985488019)) (node (lf 13624713411) (lf 17046683692) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1144042956669141050) (lf 15504023779) (lf 15504023779)) (node (lf 3293453) (lf 855785093397463048) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207314882576) (lf 83565836730392) (lf 8781695121958818873412) (lf 10625756967207314882576)) (node (lf 113813212455107) (lf 126458467762266) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454227529) (lf 1026943867054456904) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 7010501415318493364236) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 7453367392674450538516) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 15704342556) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1144030862041055276) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 9150639022727563657306) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940557) (lf 1138732) (lf 1044936278955327514) (lf 14026940557)) (node (lf 135802505322663) (lf 1117004865827602460) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 8855491097756464660534) (lf 120410684874907) (lf 120410684874907)) (node (lf 206716307144808) (lf 6272568599774962565128) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 828746454143238280) (lf 126452897726528) (lf 7305793455477668479024) (lf 828746454143238280)) (node (lf 97926090784102505085681668) (lf 13690830906) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425509) (lf 1053954470104891456) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 131956831289446) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030211084363) (lf 1117021358502264904) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162443) (lf 999900281742016524) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 8560199054298754662412) (lf 286725)) (node (lf 15369281669) (lf 131951596797976) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 139653681234026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609034) (lf 8265096220299510841420) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 79174032212100) (lf 3506553) (lf 7453376399873705295892) (lf 79174032212100)) (node (lf 16040583343) (lf 3892674588) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 1080983764853276716) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 9150666047623862812768) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1138746) (lf 828753601907441700) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1035944469373550620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 112155286831162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007723) (lf 7453160220494521352200) (lf 1007723) (lf 1007723))) (node (node (lf 85231410240267290920763402) (lf 112159514787912) (lf 8781695110963702595632) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 15435874362) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044961022799544484) (lf 1035944469373550656) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3391835) (lf 7231817312605183361044) (lf 1597575)) (node (lf 819750800901554310) (lf 83567716024344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 116553870164012) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 9150593979034708475980) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 6125057705276382412822) (lf 81000834017446539126980612)) (node (lf 16107577488) (lf 954863182198259740) (lf 16107577488) (lf 16107577488)) (node (lf 14295916741) (lf 1117024657037197356) (lf 14295916741) (lf 14295916741)) (node (lf 974965) (lf 936830094608564244) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 8781695104366632828964) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1053967664244621340) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 139646433034298) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204243271870) (lf 7674584199774221926408) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 1053954472319729740) (lf 936859785516154954) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 13690830920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 1144039658134208576) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 7674593213570546450452) (lf 2483200005)) (node (lf 128654337392778) (lf 9371864807339775852568) (lf 128654337392778) (lf 128654337392778)) (node (lf 16040845519) (lf 131948912050220) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 8855419056655101018196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 83572212203544) (lf 7305703369191469744150) (lf 1187975)) (node (lf 12416491669) (lf 4832362524) (lf 12416491669) (lf 12416491669)) (node (lf 16577716423) (lf 1008906378532094006) (lf 16577716423) (lf 16577716423)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 9328721964) (lf 8560172046994641551398) (lf 1237015)) (node (lf 1144019320927797406) (lf 524332) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338141) (lf 1144034160575987770) (lf 6510338141) (lf 6510338141)) (node (lf 3383707) (lf 8560054936911655288840) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1080990363466727526) (lf 8781695118660283990078) (lf 14966841503)) (node (lf 57729796874249) (lf 136353133035596) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076843046387410583718) (lf 1035944469373550664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 7674521151578461880332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3309935) (lf 855785094202769428) (lf 319495)) (node (lf 7449485359) (lf 360476) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 1035940071326973996) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 9150666041026793046100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 139277) (lf 9328721948) (lf 828753601236353050) (lf 139277)) (node (lf 101717107957911) (lf 126450682888220) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 7822338321638029361206) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 7010429355525432049672) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910037) (lf 9328721978) (lf 7453376411968333201450) (lf 1677910037)) (node (lf 15235342531) (lf 116560447045686) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 116553870278720) (lf 15504007363) (lf 15504007363)) (node (lf 3260687) (lf 999900281473581064) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1035911484024258584) (lf 8560226107782356140102) (lf 2886000675)) (node (lf 129207314768067) (lf 126458870415456) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404901) (lf 1144037459110920264) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 7010528436916257636364) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 6493929535256949604372) (lf 548875)) (node (lf 56628003266595) (lf 83567179038744) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 100059450884140) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176132714901618730) (lf 8855392030659290234956) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 106507) (lf 3375485) (lf 8781541973183208931348) (lf 106507)) (node (lf 62126769446959) (lf 116553870049308) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794259) (lf 1053965465221333036) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992432) (lf 8855491124144743727206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422740499) (lf 1105992) (lf 828759099465662500) (lf 3422740499)) (node (lf 12416639129) (lf 1144030862041055260) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 125351036977210) (lf 6241869853) (lf 6241869853)) (node (lf 893021) (lf 8781325793804024987656) (lf 893021) (lf 893021))) (node (node (lf 86871821664394) (lf 123154631229512) (lf 1044939579503476798) (lf 86871821664394)) (node (lf 125907840311429) (lf 17046683706) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 1026940568519524416) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3539291) (lf 6272631656766815633428) (lf 1335443)) (node (lf 8486322024707295297670) (lf 83567716073496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 128649974464556) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 9371972922318135263308) (lf 7584194605) (lf 7584194605))) (node (node (lf 112159850864778) (lf 112159246352395) (lf 7231862349700968775702) (lf 112159850864778)) (node (lf 1466531) (lf 1144014369366392860) (lf 1466531) (lf 1466531)) (node (lf 117112082825364) (lf 100060390441014) (lf 117112082825364) (lf 117112082825364)) (node (lf 974931) (lf 114361558278224) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 16107044871) (lf 855785095410728998) (lf 83418980732527781374738436)) (node (lf 69823350956087) (lf 1053968763756265500) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 1144026463994478650) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162371) (lf 7010510420318724866056) (lf 3162371) (lf 3162371))) (node (node (lf 778271) (lf 1035944471588290644) (lf 1071971072872398928) (lf 778271)) (node (lf 15503777987) (lf 15301640264) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288167) (lf 1144050653250650176) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 6494019607249497178132) (lf 11074084997)) (node (lf 59926672416811) (lf 9150566928849641881624) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418185) (lf 116553870278700) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834670) (lf 8634085149367948017748) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302667) (lf 1008889888475185176) (lf 936849887629803542) (lf 1302667)) (node (lf 34638307680295) (lf 123151745286172) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568218308758) (lf 1116992771199598646) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 958565) (lf 7305541231908302716936) (lf 958565) (lf 958565))) (node (node (lf 10256524826167014998022) (lf 125351036813323) (lf 8560226090190170095654) (lf 10256524826167014998022)) (node (lf 1597507) (lf 14630469676) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 1080989262411497530) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 7231916385199915925512) (lf 3260681) (lf 3260681))) (node (node (lf 6509797401) (lf 1080992562758418538) (lf 8560181070686570725444) (lf 6509797401)) (node (lf 50033081294923) (lf 125358553464916) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243941) (lf 1144030862041055304) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 828747003226963980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3482023) (lf 936849887495585812) (lf 1368199)) (node (lf 4228243495) (lf 589852) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 1144026463994478636) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485263) (lf 8855446081551400173658) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473609) (lf 116557561364508) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 101717107859607) (lf 139646433034268) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 8412697182392592056374) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023655) (lf 7674512142180183867400) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 131950455947322) (lf 8781695107665167712298) (lf 10268893333)) (node (lf 46734412128323) (lf 126456051843126) (lf 46734412128323) (lf 46734412128323)) (node (lf 8634112179769926238370) (lf 126450682888256) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195157) (lf 7305766411889671651336) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 10200907800) (lf 8560289163674697580624) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 139653010145376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 1117018059967332424) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227975) (lf 7010555458514021908492) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 7453160227091591118868) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1053925882802307096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 1008906378532012076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207851638955) (lf 8412697194487219961932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 3473789) (lf 8781559987581718446100) (lf 1155211)) (node (lf 11215908654132681342992) (lf 128649974349852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1080989262411497516) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 9150666053121420951658) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 14228185172) (lf 882806693040783396) (lf 10403094675)) (node (lf 136351858475160) (lf 1080983764853276700) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241820749) (lf 116553870278714) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 7305604282303086018568) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 136347495497735) (lf 999906881764573252) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 14630469696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65428391780423) (lf 1026943867054456896) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227941) (lf 8560226073697495678984) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3244383) (lf 7674584206371291693076) (lf 1089541)) (node (lf 58827831894059) (lf 1143997876692058136) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 4832362540) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 9150639015030982262860) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 126452897726475) (lf 828753600967917590) (lf 647185)) (node (lf 1515699) (lf 116553870163996) (lf 1515699) (lf 1515699)) (node (lf 1827015) (lf 1026920777309962294) (lf 1827015) (lf 1827015)) (node (lf 811091) (lf 936856482484977732) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 16644104312) (lf 936849888703545382) (lf 10268876947)) (node (lf 96114251527134608588390430) (lf 1080992560946429980) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321375) (lf 1053958868151468090) (lf 15101321375) (lf 15101321375)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1035947770123173978) (lf 7674728344649111994430) (lf 4228112407)) (node (lf 57729259987013) (lf 16643981384) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 1026932871938015304) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244337) (lf 8559955859918876213260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 8560054943508725055508) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 9150593950447406153752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750363153) (lf 126450682888236) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361574202983892762670) (lf 9371972926716181774420) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 1143997877296545816) (lf 7674728322658879438870) (lf 1433735)) (node (lf 65424633159703) (lf 131948912050204) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040033) (lf 981884780365283382) (lf 2040033) (lf 2040033)) (node (lf 8121147495) (lf 8559919828922833928200) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 128651921014828) (lf 8560081977201117233194) (lf 100615985504407)) (node (lf 5570617411) (lf 15704342572) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 1144040757645852730) (lf 7181475939) (lf 7181475939)) (node (lf 3195149) (lf 8191147077034557440008) (lf 3195149) (lf 3195149))) (node (node (lf 6510092313) (lf 1144046255808168048) (lf 8560226106682844512324) (lf 6510092313)) (node (lf 99740291179273090748661770) (lf 139652204838996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243913) (lf 1053962166686400584) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309887) (lf 7674539165976971395084) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40133852274697) (lf 3473779) (lf 7674701299961603538964) (lf 40133852274697)) (node (lf 11879702695) (lf 15033171996) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906966672) (lf 1035944469373550636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017710) (lf 8855473103149164445786) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436219409) (lf 126452897726492) (lf 891813891624452122) (lf 5436219409)) (node (lf 105015642841239) (lf 1026932871938015260) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 9371972910223507357750) (lf 122610245066955) (lf 122610245066955)) (node (lf 1693419988264583272) (lf 5682272789415183171592) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268876937) (lf 112159514787904) (lf 936849889374634032) (lf 10268876937)) (node (lf 55531042054213) (lf 139650191573046) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 954875276826345536) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 8560145008904202862600) (lf 3211543) (lf 3211543))) (node (node (lf 12013887651) (lf 10201137176) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 136354743648356) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549880550) (lf 1117019159478976584) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408201) (lf 891813890684928012) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8781325800401094754324) (lf 1335429)) (node (lf 100617059360931) (lf 819738699360550936) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 1144014369366392876) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 9150566957436944203852) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 3383707) (lf 8560289130689348747284) (lf 1155085)) (node (lf 16107577518) (lf 100059450884124) (lf 16107577518) (lf 16107577518)) (node (lf 12544308438262509879316) (lf 1080990361923141676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124957360) (lf 101164197568520) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013723795) (lf 15033491552) (lf 8560145024297365651492) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1035951066443415580) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 126450682888250) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 6272631650169745866760) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 954875280517398604) (lf 936857586492899398) (lf 15944730714125)) (node (lf 1630279) (lf 15704342592) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1144037459110920256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 828753600833699860) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 1035911484024619032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 123151745286188) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 8265123246295321624660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647199) (lf 10200743943) (lf 6494019608349008805910) (lf 647199)) (node (lf 1466517) (lf 126450682773532) (lf 1466517) (lf 1466517)) (node (lf 1630359) (lf 1144014369366425654) (lf 1630359) (lf 1630359)) (node (lf 2023651) (lf 5534653800828964536328) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 17046790270) (lf 7305766428382346068006) (lf 117108257235077)) (node (lf 105015575691422) (lf 1144046255204073500) (lf 105015575691422) (lf 105015575691422)) (node (lf 17114587343) (lf 1035947767908483130) (lf 17114587343) (lf 17114587343)) (node (lf 3449251) (lf 6494019600652427411464) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 8191246185913173721150) (lf 12819095707)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 1117004865827602504) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359031) (lf 6272568601973985820684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7453277320681902964756) (lf 7231862348606289805445)) (node (lf 1433647) (lf 9371972893730832941080) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 954875276826345516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 9371981933915436531796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 100059182235655) (lf 8191246163922941165590) (lf 1695919)) (node (lf 11437512780695877238806) (lf 116553870278684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239449) (lf 1053942375476953142) (lf 15101239449) (lf 15101239449)) (node (lf 7986798647) (lf 6051198663690790535176) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 136348770959404) (lf 936849888971980842) (lf 12282159251)) (node (lf 14161584323) (lf 12214288438) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 1117024657037197370) (lf 15772459235) (lf 15772459235)) (node (lf 3326221) (lf 882806691161735176) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207314849808) (lf 83567715778584) (lf 7674755370644922777670) (lf 10625756967207314849808)) (node (lf 120410282221763) (lf 128657491050586) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738633) (lf 1035951066443415624) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440961) (lf 8560027917512914272268) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 7674728321559367811092) (lf 9740205143286557491204)) (node (lf 12819226795) (lf 16107044892) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1008926169741606956) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 9371999951612480929882) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456905) (lf 12214919222) (lf 8560172040397571784730) (lf 11879456905)) (node (lf 135802505322647) (lf 1144026463994478620) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 9150666024534118629430) (lf 122060489244874) (lf 122060489244874)) (node (lf 16712130745) (lf 6493929528659879837704) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 128652189450304) (lf 8560172052492199690288) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 14227767354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1080976068271767616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 1315075282931302404) (lf 123155503644696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 59928551710733) (lf 136354877866086) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030211084331) (lf 1117024657037197384) (lf 61030211084331) (lf 61030211084331)) (node (lf 3195211) (lf 1044936278015803404) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff431d8c00a6b701bc13b80e0a6b30f0c22d5355836602449aa535785a64a9a9aac10d26a70b4c96253518072029a9a7c0ef08524cd29a5c42100c60d549a5534d80c64d2e1de83a6a69303bc217859326694d1e06187650e9a01f23b5c76b01854d1638a8338a6870b1c1835341895a05bc272533f80c605ac0a7533d8c0a0f6a99dc32903b14ce61668226a45f152491753378e9a204a99ac3bf0e6f018c39b52978ec2030a439d297042d1e8644988730d791d763ae87a096bf0cb45af533380c600f403c53318e9a1eda997c16b01da098c953532d861e0c1a995c063007e0f1403d532986960a6a993c54908c14c9606480db0e2a1954968c68105494a9e03192c310761e8410a8011000e4a9a961c0630ea21df4968421ba586086a991c32d19651f5643287d4a6431a6c150531fa58e1e12958c01701864ac439947ad90761eb2124c09b04914c7613d867e8fcf21ec3f347f58fb21fd298dc69705494b7696e80c28ec71d8c061522f818611849178760a63309ec34e52bb83d24aea98bc74d0eb108ee18d823aa50f01bc9435315837e09e41a25313812608ea927c6cd249d4c46196834ca61f22843e3c8930f8d1eae43287aaa61b20643ec875ea6171eb43aec83b0eb94c2607d829ca5cb025c07d92e48e771cec40c530784ee089a37cc6f9260b1c4443f889311211bee366847f0a161bea3a1c74310454a1e13b9286a49f1b5437c48279126209a440d2c70f51207644188808ed31da406147c5912620723d2c7a5249e0a5a3a3c34d0e8e1f12981c4690d454c062e89210a5ff0aac1998320913b227c44e92668edf1dbc446874aa5fb10ec07052fb888e150a95fc0f9257d4be603681c305d6058a97bc23d0f4f030c95887a6a5eb222c3d252f3809e02223cec87b0f394bc63c8874d90f61d32975c06725d54b1603280c3258a054a977c89f0f894bb606e8348a59b1e9c9668298a5d700ec03c4757911a1d5a974d28f0531485e35e8711242e21c238dd29b0e354b9e366926725371c4490b889c908f1af494d8846a5cb015405552d58126019c0f392d5047a1e6c971c88d0f4d4b0e961879ca5c3019c96a52df8352066c06180a525bb1d844458754a57f025c02580aa8f3318ec64f473d8fea1cee061873d0ed51cc63cc87a10e621cec3a487f3257d4b6e3b280c28e6f030c3b087650e621cdc3a487ef257f4afc03e52d986a2030c1d3876525af21ec3f752d583ce085a969c35507594b4603c800502994b3e0279234a59b22343da52cb813a10d407052c9a58a030a960d2c101854b1e43d8778a58b1de4961c87b0ec94b063b3924902991eee39d87baa57f00241d3528b812e4a2a3bac88b0ee94aae03292aaa57b019401e80ed02d64a3603c80c3251a1d2295dc28300de0ba411352b990ca1e1a951d2a30f314ade0d8814ca56b222c3cc408380d6020a3c1c88d0f0509260f582488fd7222c3f552b381861e0c958c88d0ec54abe3c681da832702640c952ad81920a72955c10d2553030c3b287370ef2053a3bdc77b10ca1e7a953c14d00f24a963ba92a391161d22950c1d9025a4a7e3c7929d911a1dba94dc89f10e14a5604d9294a47f027491f52998e761e8242bc89310ad4a5e3d080c30e761da294ac27f0489065e04c8196a527079c10a4197823a065a948c297251f030c3d9928d91161d82945c05301554a2606480cb06914a1e0f48226a50b0c44381528380de0a0c0f4822890db1a3c3a0c74110d94a0636a871924ff481437b527d80a2489293dc4490829481e04c819686871b5490343418686036c1a0527981ba0d123e1c6610e4d1d163a287c2a4ef07cc0fa86ca8df7127c41186fb0e871d0c443527582b60c22933c6d524dd1f7e93387c48e7f220439f87df069949ce145834c8fb707b401a47478e8e1f6a938c6dd0e351efe44f87bea4df1c1438d526d8d9a1bea43ac8750d79207e441881ea4d71b843935269905a21143e64825913e2092933c89f10f920a635e8829110621d2932c02f006215ba931c1f90502090a930c27f0481497e13e8242a4bb0f8c20a447b8a9a2204441884088e311c4066847aa4b700740188394a4b307ac12052578992130c093525580d603fc041408980d60222916c3632459494e04e843d06c60fc2928c799249f222c3d947d191161f42926c0710dde0eca925c7f1249321943bd524780e210f4922c3b30b5b168c2d686caa487034c06c8034a4831c444258883112907b60f681ef0d9548fe21f83f0a47b1a74352827b2477111c07052398842117a419c88b106548de03580ff010d48d60358086a467116c918c7eb245f222c407522d813a10f41f45221813a0d74910522b886e48a6038835b0765489e21b8478a44b01ac0808086a44701ac21b83b2810b01ac0808084a443103421a83e8a43f1c441a6889111261f7290ec207040a00d290dc50d0e120f44313921989de1c444129217913e223a90ac2810489484e0f88240a4231b3437c8577241f21fc424c8931091483638887b110de225a905c7090a1a0f4427a52098b7a47da903c6f90e32481643e9203913e22720c8c1250321480636686d90df547fe245848d006947f65ac8629180547ee31782930d2547e638582ab06520c7a8fbc1f104fa08ba8fac62d0a26101212bc2930c5e095a37bc6cd0ded47ce22784551c4d) (ReplayFast.packedGroup 6 0x76c05293f58eae1e3a9f9d37707314fc610b8015074d4fbe17f82f70d954fb613185910d0e194291dc28724754fae2af861ea5e34bc40ed53e98afa1b2a9e6d3cd02594dfe07981a100824dfa9f3c6810be54f960268088a7c7100c052537f849a4dfa9f0c2b90d954f7e0a79249002d4f7621b8472a7b74bbc43c53d980aa4cf29ebc7490eea223a9eac35b07294f4e0198396a79f21143b587490fea4f3a9e8c1ed04114f3e03e800907494f363ba876ca7972114957531f829e4c7c0c453bba7760cfa9e4c72306814f1e9d382148f0f061c3c3823ea78b1d3403e53c3888a48a29e0c04f01054efe3918344a77b0d0419f86eb27770a1c39253b986a20e9a9dbc6eb0e494ed608a8162a76706c4086814ea763111407052cd84c24b3411e53af901e116a9d6c723050e0d1a9d5c58107314ea63ba92b6a74f0b3419f53a581464e8e3ac877102594e8607e841301594e261ad8398a6ff028c985823c8f4b024c12581e50f494dde1b0835f0d954dae0da8844a6d301e495292b6a6b31bac9aac5350e494d460268082a69f2244421854ca69b203444853498f3e49240a9533f82d64ada99ec0fd01554cbe38085f686171bcc182430386061b0c1855329821a054a3b2c06f0ec9030e07b80c2a64b10cc9925327836a4aaa3d2c2610f494bfe047937690e7019c439421b80ce086a38dc7050e354b7e07392dea48b01c492252e7812a4d3a96ac26326914b4e214936a8e6301a439852bd83564af2923c363248d08ee049823aa52f03c49ac5281884a4c9a938c265265147d604a933c913f02549b4489b84de4d5244cc42b25a5225e38292e686871c141a1489583564e22043c071010d224e038937e911f06ac99f488d83564cba445c4232699220e047935090f709a496a48758e164bfa437c705250121a6382927080fb018c03e407980c601e203fc06300fd01ee031807a8103018c040460f8e0e183a305c7070c151836383860c8c131c1c30446078e0e181a279c70909e513be38484ee830f02440c3421580ce0852053c08f014d08f6049823c831302440c4418b8122062a1d4c06907510e9e03483a68147023c05143d7812a0f5a1d2c06907490eb603483ac875701a41d5421980ce086210ec0670439085e033821682a701940a9414f80ca053a0a8c06502a10536032814c87ab02541ea43d9812a0f62052c08f014902a604780a890cf11448fa44a18da21282252c6d10949128e36884a2893f1b4424f423f812608fa1edc09507b51c5e3828716863f1c2c18f44f58e1213d2278c70909e10c96385832486471c2c19143218e160c8237ec6cd0df91276368849c8e331c1438c471d8e0a1c722bcc6cf0af115d636785748aef1b3c2bb4865910621d2425c8831095217e449888e9013224c40447af91261eba39ac87b0e691e5e43d87968ee321ec3b8484591164a5a397c88b0e5d1ff6445885e8fc7222c3fe47e18fc61f823e7c7e30f9d210e4228842905b21144164823908a208a406c84510191fee42287fa8f1721143c5485b90de216a428c86f10a1202e437880a8ff321bc3fc484d90de213239cc89f0e71215644f88548fb31f64434483d8fb220f240cc7d910311fa63ec87e8907720ec43348539076214a41cc86510711e4e43287928e67223439947e5911a1f923cac88d0f291c4644d871091232264388488f91221c4243cc88f0e2121de44b871090e3225438846bd90f21af2418c8770d791ce643886bc8a3b20c428e40178e72005a39ac735002d1cce39980168e5f1cbc00b539f863606cc1358334a527019c94952b7821a019495b539583524e529cec0f90096020a983c06f260d498e04d9262a4bf026c92f52618136498292cc09b24b10fa604e83e88163025c058520980de4822113c06f044d0fae04e83ea87df02741f7422f80de08ba115c06f045508a60378228845b01bc116424181360902121c09b0485091604d8244a427026c90942478136091a1d9c0710765058e0368162811701ac04540ad812e02b2057c097015d064604c8190831f02640c741958132065291bc04f246d4e6e08092cea3ef01bc8fb5399850e4bf23d2c7a504794e5e3808316a72b02440858199030d4e4e2b580348f6321bc3d852eb81de4baa055c09701554e460b880888ef30994079834b052d1d8604881b306360434033826f03ce0b4c3bc40c3818610942a4876111161e3440781df0526117a3bcc23f0f5221ec3bc8152a71f094c0ff47ab891e14123c3c7ab0f0d4e3696187d790761f5a403c7d9100d495602792548f03222c3c0538b811e03a4129804301454e26084816702994e1e04c81c126f54e160f482088f4f1e9c11f538384964dc290ac09b242902160288084a7030a0433f44ed89da13a490b40c381ee109406147678ece030a9bfc10326fb10dc070537b82064de621c80e0a6ef4b740535339953e0cbc558477390ca1dca3b2c0630186018c3b2887b0ef24ce40a653758d1211729b9c34b03b14dc65a38b45065a2d729b7c09325894db63f58748a6d7018c04a873d26954da61aa933c8437086c061529384d24a4a9b3c10326c54d963f687ff911a1ffa9b1c09b04ea03821f6c09d07d94d8603180c30ec2222c3a4807d000e21ca3f7c0c30ec21d94445887b0e921fbc03d800907494d7e17d834887e302741f8535d97f6)) (q (ReplayFast.packedGroup 6 0x3ea2ad0c3990835254604e809b0c62189c4a893eb12b1268628d850f1341567e32a911190761da21a1c6cd06660d0a7f7c25104963fba7eecfdd049a4442acec09d012e11a420c5021846a4082acdc09d013214c42815021a042066c8108097013606647d249a5813a026c31486331349566623f849eab2f027404c84890a0956562d086caab271124ac8c8770e821a32ac7c85b0f9521b64368876ab1b21dc4268574a043025c04d80991f9a0684810548988525222a50d4a10c11562e94d8718934f21dc3a08690934b269c9f589a4ab13027404d941cab0f561c4e7862f12b1561e311862912b955de385956a9fa3025c04c95771fa1561636c95848e8b1d1416e558585ba49b43a2c74511114f6e0c093db0641560e23c8418ab03148427847ab813a02643d5557f8e86127a7ebc1a103323f5aa5cd4b910e155f6a71849caaf71b3437b887f2af3212442f86b30aed40960ba81629fa340940d08fd0aaef06640cd8faaaaeb09f40f88228aae74cacab8d2a5029955be13b9564979f2f3c5dd8375175155b638286290c8a217c4509552aad718a411a887925de0c7aab4c1f703f21b2aab3c09304c21da2ab2c1e90451558e2148355075a4d941ed556180ce078c397555f885a0d542cc83acaabb16641d5555ba9e60fc2aacc09508562112aabc26f03764b6aaaac5fb0485554e36d8718aaa31a6c14f554f84ea4962aa6cfff008241c2aa5c62b29f155262ea85d90ba237b244ec89d10f9551e2ed85791347483c37b499180ba4fca4c2c991130a0ddc4d1499186f20dcc4c8554587ee0fd47d655438d9a4c1490055418526487aa9fc68f2a7b1d04442553b903e2162a38d47107491dbe096876f00f554e62228724a90b108c1de82e1a90a0eaa16cc2d90d620b82a9bc26304ce4132a9ac4b706ce1c942d983b2aa671814966553180720fdc052552f877a0eaaa96c4eb07a94c2e126930aa8eb0934a3a530b81464c2c989552b8b7a08baa94d2b90eb60292a93c283067d549698b80a2aa4718143295521813609fc070551f8c36494aa8ec283044d546e084810d1f3d546613c833eaa2f048c90352a980ca4aa2a8ac05d00694d5619f8341050e4d52a89c535068154462b3950f8de21b2aa86c26103ca092c11e550b81be0334a84c2292a0f007c91a55058d120a6a1cec43d0739540e80d84b7202954060d594ffa5920542420c1bf04fe0cfa41fc5110a9a20fc42087c5103a129424f83b70d5e1bdaa7ec4d107290a9e07d80ac853f0a9c065829ea9f70ccc900920524dd53e62aa8576a9ef1b9c2f68702a9eb1b5437d54f3891e1402a78c63b0e3153be1409258873b0d8c1d94393872600841ce54ed90ee1d0434954eb81fa02b2a74c0570822539e1ae8394a9cb0b0c2c254e390462242a70c3e328bd5276312949ca9bf1f1442485750d6e1272a62c6232989537624484aea9b70cb419154d18daa157c1f184ff29a21862a6cc38b095d535e0ad94d58de6133aa69c6f3060d534631b851f0e2d533e43b885b0c19533636285850b0601741af8394a9970ab416554c987161622a63c117031d531631d860aa987207c3e454c18abe1862a5fc3e309fd52f62b08582a977158c01a54b9903e127aa5bc6d524d952d613f8344880f11443168406a967158c2b08034a963122427f54af837e063aa4bc50b292d52b633480e0a9570a4c12c54a9850e19e2a53d30524d952961b68414a94706fca2e54a190b621daa4fc55f0b09527604a80932931526e40e8858a933155c306549788fe13d2a4ac6eb0e59524e03387f325ae4a6496d800d042d524604a842d108920c62cf885110614fd60ec93f50145523e02b80aca91b0c6c19c548b87da0fc41ae841ca9130d541df9487874e52169b6807ca907019444c924b02a55206020806501ce51f444a947f8eea1d52a3ec1a101450cd6132834b066951ee01f80ef078a01f2a3cc5650c3151de07483fb008a029aa3ac0e907f6011497f5473807e0ee41d39471a6da01eaa21c0ed2885012e02580aca8df008c903546d891e13fa27cc1bd023a063a0c8c4f9032151ae342858f0ca151a605193f503b5519e091818ea8cb03fca31c051246951860db82d30299517e247852d09fd51760c78193024a13fa966c24b03ca4b32a2dc0ff0115516601c819b0149515e34c8478a72715b49c9545584f6513a8f6d1ed084a10bc8ef51eda3da108c8f054538b6616e436554518ade1b2aa27c699054951361b383650d95512e3fa83a48f4f024c135831b0f4d4a8e9518216a89320e42945447a6ee0e52a22c4370765510e0738ed0a883220411f543f8cce1c92a1ec47f09dd50ee0cc812ca55b036c956543983c64ccc9518214a86f03fc14e543582e2022a990c103264150ce2128844a86301b40e180e0a85f00e403c542d8dd614d4394542b80720f0c201807b28534c5c05254278ea620642305425838a058aa11c66f0e49508600c80aaa55f1dd4957541f8abe160aa0ec65b0c39506e13481e70126019c96d879d278d50660269234a82f09ec14e541584f64c6aa09c26d25b5504614e940f81be11caa06c69b08f1502e0e3833ea8130c6c0d98186a80f09e40e3937aa477071c91d54058aca187aa01c3510749500632e80e0a7ff09e414e53fd8fb21e8a9fdc05d07294e660e1806d27314fe62c683b2a7ef) (q (ReplayFast.packedGroup 6 0x59415b81311e5a3d9c78088af2c3214ec4598f13041f06c49554131ac4657b422b844d08960ef415b86eb09ca059401380190732179c2bd806f00da01ac0bc8f39096214ec36582a9116604c47708edb1dba20a40d5889b25563b9c13887231de904c6154802700320e642c085e7076a0ef41dd844b08ae01bc036806b0a9604c477d8ef91052011c0f188b11dee042c107827104c63c3c34b8efe91670354a3748b181aa01b403580230352481c77b420f80c21d8c3b587330fea0e84458413180de01ac08481ab029e1dfc3fa88b1041e3c7402381ab0212053c3bb929d01aa01bc0358023026222cc3e592071e2104c60238130916711fc24e881b104a50ec278420f8212053c92482a91052083c95448b1935e272c1d686fd06aa21f4412943d136d083e137806b00c20e84109820f002e23fc02382e31e4920a604a8091116e22c445994970b2a166c368870908fe20a279cc06f00da01ac03087251e723c2c7788697035604247ab814f04c622ac96442b7abda13940b2807100de01b403582b71e723c2ca7f8f75115a1bcc18686c9099d53fe06b80d506890adeaf6802700320e642bd80d701aa12c425c86cb068a13940b282b700de01b403580611e5a3c044578f5d2c3206dc16994feac4b035c06a8346915b0184169826f115a5402b11c3bd11b212b406a80c700d6008c00c80ab031e5886b0f8ebd03363b72b0fc1a103323b02457c06b011e02544578ecb08223d8ab0ed2a909aa22a2b0dc06b00da06ac780561984e2098c7b586971e95585eb028f60ac2b01c40358ef307763baab09c015000e521ab08c07100da01ac78683bb1e09583e3708702ac1b00fc03d837f0fca1d2ab05c0712c160ef41e1907aac1701c40358eeb076a3ba2afec06d00d657f2b04c14b02924ac2b02c3bd078646428f4c07100d658148f483c71f15581e3728702ac0b0ef41dd8f98919f233c22a88d2ac074ccc3a48213108951ce1a89472ac034cc414c55ff81b2031c2f68478abfb57dc772806d00d657ee0b38f00abf3008c00c8144abef05ac0b69010a6934d2410e55f5869a1f8445355f380e201bc036816b02da402c80a8593203957c60b5816d203157be038806f0cc21722af6c4db121157ae193926a9213230448f81d7121157a606b80c7289d579e038806d00d643340b58f60abcb01b403590cf02d63d92af1c07100de15742e355dd8032009410455ad81b2031cad655d9803e089aad5c74f0fe20ef41d2800900f555ae30a86170b810cd60d68334a78b098ca49535f84c621ca398c731042d4d560f1934584e2085a994c45b278a204a985c05101111f9e3f38800a223490c1d94e7b888a0eca73bc5650c4138c6141935e9ab3033406587230cfd35562088d2d86ba0fa267ec10b033e062267cc6ed0e4d321e13380e925b5272693b8226900b0f5c328883b10091e2618d824d0f12061c002801113911e263c492b90f5a1d6c11d80070145273e275818a939b06ec13993449393098498549c783624ca24b9c06503721da24b7c49106d61b2a4aec4fb2459256e134821c8f9b06dc0a947cb836204340cc8167263d0fe6888865085ef1b5c36c86cd285a4d6429a828705ee13446aa897312de32ec69c86730cd60cf40708d591a460fe44ae8d2c87f31abc35585170c4e56aa17bc6d7139a2cc4a169359050e1b5c4e689c90db2256c67c833d138e3a3c33780e105ee39dc3e583270a6a1ac435786ab0d9a060419087c90f9a1f3c40f882d0e2213d42688e5b07f2257471849cda85a1b6436b935912b633e419e82f70f960c9c35886af0d561b34339866b1cf62cdc0c083210f921f343e7881f105a1c4427a942d26b20a1c4e689cf01c214d435784d11cc20fe471a895d88d615421fcc3f90939256e3e5942d064e1b6435886ab0d9a55ac60d942d0d621b3435583270f9655ac9ac86d712b619cc64f495ba85a1ac436686ab064e1f2cab5895d285a14d49ac828705ee0cf435886cd0d560c9c3e5956b0c6e256c64395dd18d5256e2a8846b12b6038267cccf90cd633f217bd42d0a6a53cc0df86d305ee4d523e5d42d064e14d436b86d90d621ab438784d11c8e139ca79817f06421f2c42d95d905ef1544369959b091e14d4a79935928be1104a1681bf050e0bdc26795c500e20d8c33580e108d60faa17bd359088250b414386d305ee50c423586cb2bc31104308836b07d5391e723850b0a1e2c2a723ce470a322c5aaefc48f2b1f1ac4356850109fe05fc1e683212b1e181aaeec6ab0d5a0f4431395db90ee216c303482b90b620aaaecd3590c6e33e4678866b28be33f41e68606abaf01bc114802b01c1575643f88490ae9574e33095d18dd21c92ae7c6d70ded573624395cb8de61b2aae4c3772b8f155c2ba55c5891e13fc1ce84cea9df157c9f594ef0c31570e1f1841aab8316142c1805d29cd56fe31a80a1269b21dc405840a90cf144c9a68866ab7b18e42ac8606ab77015c0585405813a026ca0255b9a3363dac1dc91a4ab6f3cb489883b9226556d689491350c0a44f2951d2a300f956ce8b08fff049a45e23e1c6e90f8556c619387269fcb094c7f255af8dc61c0aad6c69508f156ae1b9957ca1cb3f3c12890e4ab43027404d93eb012e00b400d95a08d7b1af4ad4c8230939569e28b94a6934b18d44d255a58cb21a7aad1d0230336) (ReplayFast.packedGroup 6 0x11ec2e6891492af103c7d74915926e1bf444288870ff2210c1e4854d06da1444284891729ba246223dc13107721d7483f90e908f62454aee9036922b01bc823806d203257b448a9061115617e434b909d086209c495e4915a13201bc823826301de078c036901901aa57c40d5888d26664d5c166874920ee4ad49d682170b32427223dc5cd2bda0e2c49b89150dfa144c23d475d81b2031c23984792b5a255c0379041210a1664138843107e61a0406b80250eba41f41aa88050bf6181412190528ebb01bc820869b20b603bc842827107e6035c012840f1f5a0904829824d25c21d74441495787e61a6c340840d082640344ab501783563e724abc06f207a3e8c037904d208a035c01282410c3a40ec126860512ad40360368061201a407c83290971f7203bc131816b03560254214803925194036036806b00c210c48069443202e417c7d8816b0356023c01c9050a01b1664138843101ae01b40308025012a0d5440285fb0c0a090c8068fa5209e00e4072816b0356414603c874d190d115e09880d901ae031c038806f004a115c837906b207e11e423983b9077e1a041f9906920e21034ad6906d20e610a41aa82710b3220142fd86050486414222bd5ed00da115c0b295e70772139425688c982d6432a22bc1312bda01c422b84e511aa12b494e85cd0dfa221c42188c90a994a7694e83c50772468a94ed191077e46628f4c3f300e201bc0368061077200fc89990cd22ea09c407681ab00f21d243a5875129221d5c3dd919d0536103c0ea80a51fed44968cf91138772465222bc13109aa444c22b5121804e00649d55113826243a6af68937107e245a85dd3c5001e0eb222bc0d9018e01c4036919f219a11cc076844b21ee043444792490e9e01e401c803f1fee104c8c8444b81aa531a098d5ed00e201bc03580270032115c098844b1ec244cc1e39605234642ec83584ad09ca0e640b285710b02438688c89b9807a26e285dc44b00e204c40358f612c0a0f1c226845721761d2c3ab90e11e2e3fda870c06b00e23d8401d81a1014943568ae824d22e942ee03580711ec201b4866816923464ccc88c90b18b02577282ac58104113f5601c80a50eb23ce63a680789e2f031ca1049d7831e1f2e0d081991fa9152e3ba814c88971f2c1e181312bda01c4036844b0a963c744d8c16b21a9152e22587cb026201b40b6816b2a05112e3e583c30262112c22b807100da009c00c80250a96230426a89b10732582c86a8109111e49243a79333041244824d8c9b107860f1c038806d239a582c86a91cf097212c4084888f24921d3c99991210afa4f824d8c3c700e201b44d891e921c2423425c84b10212223c924874f266644942bf93e0936301c4037806d136242ec821803b0212223c3bb929d00da01c403790bb02120354011812d0332063c87449b18b0215c4038806d1362540c858803b1373078c999874b0f2a080a4d8c1ab01ae031c03889b10e924ccc81a92eb053a444a4d8c07100c200943ba814f02a2002c08482d3108a41d4134926120a923e624394d891a7179c37795e2919f0f8c30c454b8f960f0c1e381310896115c22a95ed02f2235446986fd10fe21f43e292030a95232628a88bc8a9722a4094844901ae031c038806f00da01842a584a5119612b48e690d5228622e48da926711ae1c8c14e86a291730b4c13795008f9704c403580711f1622e422584570f9605940bc8eeb00d601c40368f05035604240378f3301ae0354954827104de3e3c9df8f6e917301ac038809501223e1c78b84fb11651f2eaf68071026201ac272806d1e0a11343e58f8d07823dec78e8eeb02ce235446485df071623423e5c06b026201c40368f05035657b4272806f1e66112c22b87cb058a3bac08481672c3a09c41318f8f0d2e3d423e5c455119d04c6225845708aa57b41dd83bd076a04c44ea86fd10fe21f43e292030f9623e44d88511094a12743578483090211fc4dc88b902ce3ce446948b9917201bc036806b00c23c2c77d853b13ae49bc38b81ad04de166439e83ac9e7305940d5814f0efe1fd41d6858d0bed23e626a84550262233e46781cf11f13c960f1935e8f9757b422a813113aa0eec37e887f0f8a0ed41de806b1ed258447c18f1d1de61f2c26a8167119d1f2e1da844b089a1154af684e513620594288849d0f9611fc4dc4131877a0eec225844d08ae1124af680d901aa01bc035813123d23da4b088f3b1e4a13940b287cb0a861a7445987231e36226c7bb4f25abda47a403583bb077a0ed47c196111e3a3bcc084806f1e76112406c80d50d3a06ac0b3961d0f9609bc2a187231eed1f2e1dd83bd00d657b41da8f831e3a3bccb0887cb23d13c760bc89b7895a13923e5c1ab09ce04243e5814f1e361ddc27d87ff10523e4a45bc6e92bdd0ade9b283d485530cb49334131876a0ef4225844d08ae1154af680d901aa01ac01181311ebe3e0415488b70a860adc389806b00da3c0c0378f3100c202440d8889b1eda1c8c7c282710b32567a45bc48911630b1425742a980d60ed403683bd1e0613940b281792c1606ac084814f0eee1ffc15484e70f963c5427d8f7d10530d541ea42a980d601b478181ab00de3cc406c80d50046150c15482b7a40e3c52154c09111364aac7b682710e463e12098c3bd0896113422b95ed00de01b4035962309ca)))) (q (q (ReplayFast.packedGroup 6 0x12b4772906b20220efc21781b920e201bc81f806d202201ac77280d9018e01840b5817d11524194268940d20b10b46038806b05a212b4772906b077a41ba168c06b056e01bc0368061209210bc1688f65219e44dc1df81b9235a448488d95e5007a03b403c87490fd61dd40a8888f0016004cb0183ac85a30adc824806b0a3e0ef41dd8ee501ea15242a8806b00da3c040dc802700320e541f988af1d3e3a740378f2d085e0184afc844b02ca136c78988b913820434168814f10de1dfc41e8528a09301c48cf806b00e23d84af39048a0ef1b2436184cea0e70b14821506581de098c82fc84525521d240028078a0a70b4443750518b324d52826c1e710e540f613492e0a073035c06a833ea06f227492747b58f2a1ed24d6c01929d5234613181e304a64bfc05383a30eb21e7410b483f867e3dba1abc0d700d6009412083571d86092c7634357849a094c78f42b786ae0adc035883f11a2153c1628f669213035c06382a491a30adc1ab883f1212035c063806f00da01ac46883b5135a05940bc84df1e5a3c042258f13021a40dc131829d1e9540de1da806b1ebe009c00c839507e622bc07a806d1e0206ac21192a8935b01ac162902d1ebd234615b883f00d623424cecf9107f63b4a4c2c985133a0dd44d6500d8a1656627fec4d12bf126c630a8242921320fc035807112123d8241fc357056e20fc26883b907860db403889b10a9e40dc8d049b180e2008c00c900d224920fe1ab82b700e201b44d88ffd0a9e03b481e817909be40e42259049233e433c87c83bf021a46b4890883f223541260138019073215c4076807100de0ef41e391a322664484870503d86ae0adc7fe854f00e224248169039ac0a4652816c4ad2bf1406e25690369ffb01c401180191ffa473480d91a09ffb26c41de902d09a23ff48cb903782f257e27fec0ed004e00641ca83f3082657e40bc844b21f6272c7fe502d804600648ea91ab203712b4806c179028926c6011801902ca26c44dcc4ad028926c6038806d13720ef44d849b9937205ac86b49b98a9e05ac86c4909858a0ada22bcf69076e3d7a15bc457123e0adc038806b1dd6242484483c7211a0f0c078960b00da40540379043004e00640b5900d09be44841cc89b92069403603580711dd601b480a908b02d64234835870111aa134446585350a5a235c466924f0a163f5643f87c509493e16b05802700320e5426f88c0921301c415b908b0a9e0d5a1acc07120520d647d7435788ae247a15bc45701b2031c037806d06ae0ef41dc83bf1212426c841904b203a427c2a788b508f211cc1f9840d082642547db8429056e00e407289bf0b323bc6850869920c6098c469490988ae242448f4ee7a0aa40da484c35707720ef448449b98ae226e24e5c19b1fa92426037806d00c2009c00c84d112124264824901b21021364a7e912102d6103481c80ed266622a4a2f9093007a078c3a588b306aa40b4086873292131344036852d0a9e406483f9121206e22cc81580ed2be2043441fd3d726650d660cd88bc86af115c0358ef100d601bc770806d1db6247c29a852d0a9e3bbc0d580f52c2a108c16b88b31dba0244086889b258a3b9c166962485af01ac0378ee101ae031c13882631dea4c6c77142d18b3209c496d92d7075a004c1ac8357258a0b5c168873d8dee1ce443e445780d6151409884572bda24247778ef10e7a0594035806f1dc23bc40388eeb1dde1514af680270032135425c89c31de60edc2c98ee90732578c41f49c380da01ac76d81ab01b2031c23c806f1dc201c477580610d3656b47718ef52a6e03cc218859911f20eb40078013255123e63f892d724924b6c005814e8e7b0364063847307e611e4035806f1dc201b476d80711dd6018427288f9090e12bc206841303563bb475e80950852039c4e1869b2b5a3b8c77a95370e7a557a4e1c06b00de3b840388eeb1de60adc2c989c3139524262a2845700e201ac48482c51ec1172631b807100de17342c785c89e3b0edc7bf49af9f360edc7c24909858a115c484806b05923c8a491c5570c4a15da41fc9cb107e26ba484c4572bda01ac80689231ed205e4484492383fa0edc78e903d126e177c49190458aba161278ec06f00d63cb478e8f30a07b164c49349c38bb2177c4e1501f81ae031c14e500d81b2031c22b900d08f256b434d901ea07701bc036806b1e5a3c047b58f4b03c606ac218859901e622ac9af501f80de01ac1628f2d2c323dac7a5961b03c610c42cc80f3115621ca3fdc7fb110d4036035813111a30b147b2459b8bf217dc2ae85888b2b098c03087630ed24d7c39992990b3616540878111042a1ce4b04887d0dee2352402c4fb240d180e04892de8bfb15542ba447b84de4d5a22bc457058a04c4af680d9018e01bc23d88d107720efc84d904b213e420c23c8473081a104c34083f3212a3edc04a842906aa00e407282b7201a42841388599100a272c2fe8603107e1bf44d7887f071621242ba89c2a01b01b480e806f20961a648318263124e234e03095f303564a3215bc3550852036406a858d116e150c27382b70759234623d81312bda0364063807100da009c00c9089202a423423c83c520f6403449388d3073213540b588d50bbe2342806c5d9126d2456038908d00de410c31b85910b93249c2e2c5c90d7e171223dc1312bda) (q (ReplayFast.packedGroup 6 0x21fc3e284a1090611fc0a782d18a4a20f43bf4211889601c4037806d0dde133c2e384a90e02084427088d4857701b486582c5202508460bc88cb0576112c37784a108fa1b2a061c211077a0ee403a82b701b2031c03882d1018605e426c847322490b4621780d9018e01bc036806120fe404c820847503721a6c4d6905b1f5a05ac047906481870adc28f8211077e0ef41dc842f00ea01c4037806d0186465486b8eb91d6e451438081b91ffa139425484cf0de61bac03080ed02d622a446a88ad20a6235a061c0d9018e030a108c3bf077a0ee403a80d9018e01c494e908323ae05e4061cffd08e501d606c80c7004e00640618075072a12b410882d7077a0efc168909a85af01ac0138019072a12b406c80c72c2a3bbc168d4fd08e50846013801900ea0e5426a82b70a3e01c40368027003201d41ca84a7099e1bcc9cb82d080eb0b4480d8074840701bc03580f51e6d01d615b80c3085e035c063806f00c2080c03a821103720b5c18983bf2136412c2068469212a02540b590650546418a189c1b90a8a0fcc21780d901ae01bc03580611dde3b843a18ef3081a104c23485931dda3af444c835501ce1fb43f892d70ffe20e496d83d70a5209c42fd87130cf63bd216bc2b701860b4410180750a8a10bc1b6806b0b9a1c0416b8eef0e860f2c20984690ff23af444280e70dfa275418984d122423b7a16bc2b70186080c03a821102d61364460421180d60fcc06b806d1db640641df8413203a3e740d782112642403a108c06d00d63b6c0728039077e4074037900b00c2006401288d120aa402203ac203056e030c21782d106da01bc03682d7077e1164380875d2032411c7538ea503721e5c7d9841121220d5480f9061012a098c07783bf00c2419496d816500ea4b5c2ca83ad00220844962479786da1d741f98797203e41823cbc0e5007201bc8238061003200944688ee688b30b5c1f9842f01b2031c037806d2136412c80e840d082611e40dc90951f6e02541aa803901ca11641d6955f1de11166072809500de412c06b8061004a1fb496b87ff25b60f5c13485fb0486415a16bc06b07e610bc037806d00c23bbc76d8ee10e86103420981b91dda3af41aa82d71de6164c44c87ed0ffe0f5427384eb11663b7216bc0d9018e11e4035806f1dc20184ad6869b1dea3b8caaf92d7190d080e15b80c3085e01ac1de83bb1de6080c2a4806b0e86160476f82d700da3b6c0dc83f301ae031c03084590e7603dc14e8ee28e771cec22f445988b20c4a3a1c08f012a3af42088eec862701ac0378ee103c60b5c0368edb037201843b5883d0a5221cc389868101b2035c035858d0c7e19f477a420381860ef416883bb00d63bcc38082b707e610bc10188cd00d63bcc16b806d1db606e406c806101ea117c40788332ab221142928eed011e139c6aa8ebc8407152415b40c385a20adc03883130e8642242a4807100d63bac1e3908d115e1c04036901503721094078806f20860184013801901861fec96d876b0f2e2064101839707e6117c466c6810bf1080e2b88581206a00f40f18202818701c40358eeb078e4234457842500da4054013801902d6030c1cb8f850b0222d495e9034818701c4036901500d63bac0b588af037203c428f806107e6030c7d78411210e13fcaac84890e9244849999034818701c4036901500d63bac0b588af037210940788061011e00e43b592ff1032030c22f905d0d022422457c06f00e2410c131827120ba423c34b89088ff70364038808f012a3ebc6aa90868e87406c16846ff846a47e22cec63f0b3913863a186fc889701c403686c50d7e133a1acc63f065e554a189c2d1056e0c4c80d807100d60354036802700460064775901502d6112ca75839509be063c1ac444b80d601c4775806d202a147c06a83f3081a104c7d7844b28ba40a2225c16b01da272a189c2b70a3e0b44038806d01b2031c239901b202a06e4206908708560c4c25384ff0826112c1c5844906da13844da89bb0bbe1bf43fd83c889c301c427588b32051112e038806d202a01ac77584e1115d0c4e035807101b2031c239901b1dd6104c7d780e50072023c0369015004e00641cc844b0e021bfcaf183132b8a22be459816b06b10c4e03580711dd601bc821870100da4054189892711fe084c469444b80d601c4775808f00da4054037904301b2031c23c806109ca0594832905d0d361a6448a908e85a30adc038802700320b444578395081a2334835844b00e2467428f891921ed233616888af00d60adc4668ee51d3a01ac0138019072a10347b183f301b2031c23c89371ed24484ad6869b20763c8a49bc35500d601bc796842f00c2164c44c87ed0ffe0f54275844b1e25233615b842f05a2009c00c88af072a104c20680d9018e01bc0368061077e233449b91a921a644ec7ff80950372039474e84791d3e45e4832816520593a7e037913b00da434c0138019072a10348d480610d3246ccafc82712abe059447c4937919a0efc1688027003222bc1cc836d1d3a24da48cc50309d6246249bd5ff122e24dc48f86fd0a223f5274ec4d92bf123361df82d1004e00644578395082610341f9806b056e0364063806f00da0184808903f20da3ea483881b900720394890903311a2416434d847902fa57f4a2f88b3119a13ac81148af85a201ac15b807100da) (ReplayFast.packedGroup 6 0x63c239840f1d81235608480d9018e01ac7a78f6d035603cc1a588c903be07642a281a111aa11ca474c2a311fe1ccc3cb901f02ca01d408488e9135a10a44dac10900de01ac03081ab136a3d3479582d304de4b040738f171d9126d6084806f00d626d4797826511d926d608489af84c623b24d6c06f00d6018479a8f7d1ea63dc40d583b701e6098c1a582d31f2623240ef92c10a8a10c4ad68f9491d323a446848ed835603cc95448e9861e40e23fdc06b2c3e23b41b988e88ff306e4079826325511e5e047809301ae01ac0128f1704823b1a399c8ff054601ac399808f0ff11cce15188ff0ff623440d5816500ea04244ab879700d601847bf835100921ccc0f182c31e4d255e3bb814e8f2f0a8c47f806b203e1e5c07981ab02ca01d40848023076a04c44d6834b1eda255c0ed8199295e3c524d6c0f3035623240ef47f99e2e1fe24abc1ab021223224a6c2cd1081252608492a8919323243c849378342039c9fa491fa4960eb23fdc06f00d61fec798491981b2031c013801908e6137c1ca4915811e02547f148ff80ea0594076803b02124f5c03c48f38f8a127246bc2cd207123562078ecc91a3234403a81292bf9234e1f9839491a301ac03a806d025205f446048cd8082023c08481ab0fda039c3ac8755258e1cd4422820d0299232e3ac88c9a58e053a45ec1ab115f04240a748ad8372053a454c0192741226612980a286af0d5c1e183c523cd0d5e8e583c7239d04c62a2813085470d5c03a8071018e006444c8551054622b405587ca85470a8c03a816d11522262456c52d116522a626c88bc91330d5c2e48075113204c448f489980e244040cc88d88e8704c40d088f286af0354038806d00460d5c0d581a9031e429222cc7ed262e4baa225c10903424e8c3f643579e2e0364063835708e60fcc151807502da03b401d807100da01e43a4874b0eea1d5c3f68fc50212223a1abc357054601d40b680ed00763ce43c843578a8a0a8c03a816d01da0354038802303b63c5c4eb42a380e201ac03a80d7018e00641ab84591f12112c07380f31d9e3d44a7584690545112e2a2806b00e201b47828167089511662a2806b00e201b4782816708b10d5e035807100da3c1403a81ab0212059c0a792c70f221ddc3a18f8901ea04c41ab81da82631524098474380d601c406c80c708e61d0c02080491d9e104c7bd474387e61d5c03580710e861fb60d087ec907f01043f6c0e701491d76379830c8b930354011818e88b303d4225c06b00e201b478281ab021201bc79980d701aa018422581db0f224b1c44a9461059a20fa225c07100d60d5e0d0874285af06849fb42bb8b060ade36284ae81870e2c15d407580e201ac15b807501860b5c22c83570eba0364063847900de01b4035842f0fda112c7988f031f0606e444c8f4f0d3217244d748998b26098c0799493075a003c00a935e88971fb403583b708951fb638082c51386059422bc4e5090e12ba1abc0d905ae031c22c8479018601d415b807100de01b403580611ec23cb47808f5f085e115c0dc83512b5a1a6cadc8f4b0b320eb43fa83570fd91166061807500e201ac22c8f611ebe0ed47b2445980ea030c22c47fb876a3cda3fcced3076a3b323cbcf4f076a3d52250c69b1211116616284a086af023c13180e90ed50b5e16b8545018601d415b807100d606bc1ab8f611ebe10bc22b83b506a23d9422c87970fdb3c5c76547978ebe0364063806b00c2008c04780e7008a1dacb0c826f08ea3d741f980a5033652bc789445980d601c47b0842f01b2035c3fa883d075a14a42c685990e2611647b54357818601c403583570ebb0b1477547439e2e3b3a1abc07501860d5c15b459580da01ac78183b51e1113861dd8f1c894301acb058eee88b31a5433e435786ae01ac1db845886af0b0c28f855100321284380835729d612a6234859a894301ac225c2c51de50d5e2a880d706ae4c8403582c51dc50d5e0358357089611661628ee88897112c268858912920ddc4a642d7818601bc0358f2d058a3b82061c07100de030c16b907322650b5e16b803f078a030c15b80d500e201b425084a90a8a03b40d784e120d64334a638f1708b243dc0cd8ff689c301c427082c52119138607680d701aa01c403682c5202a22bc0b5932120ba22349ab93a720e912a606c84a1018e11e4340847305ae00fc1e280c300ea0adc038806101da06bc254929d2bce56b434d8079234a47a43a4843304e222d442244a9835e03b406c80c708e601c40368061058a4054846816b115e56b4847843300f21d24aac8845210e023c4ab44a185ae0f0c0618071233e0b14844448385a6223222cc16b25e201e21e5c6ef099d0c4e12980a685af01c403a80c323220b1483d42bb8aba160a108c8850df9030e03a806d0772030c46480c3077201d403682c502d6404a061c3bf077a0ee415b842f00ea0364063807100de01ac03082bb0372030c892929d2262084423c95ad0d3656e48b9859901de42ec8324211885e136416b40c380ea0ee41de83bf018605e426c8312818701d41dc83bd077e030c10883cb08d23ff483f43cb858a0c4e83f875d2105084615b807507720ef41df82bb085e036406382d708f241fc03a83b9077a0efc06c80c7056e10bc15d82d708f2475c28f8211265d0b5e0dc854509ae134446a88cb0dfa))) (q (ReplayFast.packedGroup 6 0x51a23d3c1b30f4d01862e880608ff703cc3fd402781ce009a2cec6db0b393c7607895aa9e2f3fbc7ee4c87811e321a78ac0f72a093c4603395569e1f03c4a424f0b8372520a783c26b29193c16218946a9e0709849bf4f0181e24b4a47bc44911ed0c4e021831289c30efc27049cf836a273a77ec6252b913bee218955c9df303ac9f14ef7808251f277ac0eb285508ee135823a9de303d49404eef81e649c2776c42d23e9227e214889e9d3b07cc74e4ee980ba232a41fc421107d19d60e086749dcf070440247ed80821fb2770c1c31c613b7e31195bc9dbb173caa54edb850a54aa76cc32f10d122560328894810f03fc043488381ca220a151c5a505453b5e13f925892a318d44a841918382064276ac61324c53b4e13e92129d8b16643984ec181960334121803307d53afe228854c9d73207437b4eb7896e1702753c1e9044d3a9613b822c8fdf1fbc001800f28e13a7e13b93089d3b0b941154d5583d208aa524c84513af003c1d24219ac2608624eac6c70b8d272e0b5847a93871a4c4e0d53d0df926fe077873093771b2418449b5a54a01ea4d7c0fd015d26b61258778930b110414086150cf11cc6b09873092fb111c0e387230a85256e0f3895a92af14eca7949178a16245a4a4d1a9236618148b0491992322524316862b1c51252648c8e890c6238d248cc6230c4e189471549178a32145c57948ff9492143c4f048d58bba235247bc3bd06ad23a6378855d0b8123665db85d51761235e5d788d58bc22fda468c37906ee2e9a33bc0390ced233607c804a91971604464c1eb041122d6244850091670704a6348a98ad200d244cc6d524fe1c5a41fc35307ea0f523a1c5a91cf51cce0f8925e8e5f0174104467781ca549403c4675887e13ec2a14595823a4be2250c56b07c2186222cc03b01de01e2176c1c3068d0b5e33a80df0ced0a8e35f86c524ee080e13b822881b3015c05540758c6215d2030c6d70aaa575437b40258b324d1200cc2ed00322344151807501b2031c036806b004a0db41dc8049076e165478684732b5a3c3c2188f1700d601b40378efb09423bfc13180f307e61cbc0308ebf0836068496f87331dee06bc45984fb1e15009646882ed00da01ac00c82a300ea036406b80c700de018401282031df61cbc78182d71e1211cc45483f3081a3afc783804108520d543f687550fc60f541eb84e70bf622cc77b92df04d2090c77e42d780d6006403682d71e2e3afa16bc74300e9080e036812900760ef41df84590406438c85890b32be203b4999874b0eae0b5c03687fb1e2e3f1a3fdc1a1113111661df87fb00da22a406c80c708e60fcc1df803b01da05b422c8fc90fda1d643a69333058642d222cc8a901b2031c23983f3094242c4ad6845902da03b401d806f00da01e43a4874b256a1d5c3f68fbd20a23f2a22cc16d007601bc0368fbb214e116485547fb80da035c03790b921b605b425095ad218a437413192eb0b321d2495a92e126aa430c92c90ae8e6701ac036806f1df601842508eff04c61d8c3ab889905863be2397c0d700da01ac012809304823bf2176c07509b2230426889170256236216bd01f2191080e036859507720ef486b41318a1611fc24e412f8e2e4814936402780820b5a00cc07502ce2304151807511fe0bb4399812f08461124037806b0032080c79a8131012a009c80f8f2a804f01ac03781ab02ca0424011814f25524b1c13287911e5e076c0cc94af1e210066176802700321cbc26f839500ea0a8c47f8733025e112478b84188e5f0a8c03a88ff05da1ccc09783bb08460594084806109b606ac07a8131029e22d44e092c711724aa43c8826303be083639f86fc825f0594084806f00d6018401380190ff6023c020883f1f223cdc214835503560684073844b07e60e5424c812f12921db43ba872f041a225241fc7fb02ca24641f9844b8082112a3fdc165021201bc03587fb11523b447628095085220fc4d78ec8907f2464035806f11523b1403884a112123b5c34c84690b2617144df897d03aa23da3fdc06b0ff6407c7aa47fb835601ac7c88429012a01bc79b816502120184079826325820b3416990391ee51cce176802700321ccc26a83948ff319642e24733a03e22ac176841107e61ccc47f816500ea0424151806f00d61fe47698ec51d92108c4d747f98356059403a879782121fea399c40d12310bb647f88d102ca01d408482a301b2031c035901f0e661e5c47488c903560bb423983f3081e1fe476687fb8342232c41f47f981b2031c239840f07e606ac084806b06a201241db87f90862255c3ab87ed1dae56b476c47f981b2031c239840f03560424037806b00c21fe47628ec904c603cc46b92c08ff30364063847307e606ac037806b00c2039c46689491e763cac13395ad1e790bb60b28797119204242a2854f09be1fec1a8804905da06ac03583f3081e1fe405b842f05ae3b523fcc06f00d601843fc8f2b119a3b223fcc1ab021201bc03580f305ae3b143fc8ed485db0064a7582ec8ff706ac037806b1e623d3c7c0826301e610bc95442ed81b2009c1f583e9130a1fec2af903909fa0bb417186ca9193042446a83b7136a02fc05b8431085e23244e189ad00d63d647ad89bb1ead270e0358f771ef23dd44ddc54f2b5926b606c80d5018e01ac011834b03be07642a281a10332) (q (ReplayFast.packedGroup 6 0x11fc28594baabf31bbc2e155f584a619daaf9c5570c0d57c62ef85db176957be28f8ed8abdb1bc42e155eb865e0d32af3c6cf1fa957761bc95dcabcb14d4ae9530da61a117aa5dd4bb10f1578eaf1850b0a1a3842af1ce490a2e387aaeec3771b7d576e1bc83771b6511ae235846301c1572634592e8a7571c1c28693aaab7f1bbc36588a98ace22a2adec385095d56b624384af2b5701741cb80330411227636a889c842308442bb55a980ba4f42accc165062d560e986845aab03176c149873eaafb1984ae9869f280e1a72aaec7e30ea908464268210aaaf14fc392554b81ee1a2413392e8aa7f0de41bb8dbca14f0cbc31d90a6aa6f1d9c41c85249dbb212c76e5309a612188c3148625192d1e663228798aa6b1c1c92095c6a6370a4caa0885f064e21ac98d926aaa5717745a453b188823f22415d4971056181a841c071276138a68418e28a0931b3c82450e186f24382a92c2851391543e93692050e31115622a89c2aa0b037423955038c6e147c84b5501892248724d3c293134e487c31b95eaa9ff124481d527b879a49ea4d3c293134d53ee1498b96a9b310fc1f654cf89221b2aa62c63b26fd21b6149886ca9772094278520b87a2482c27986b70a3e181c31b9096a94f0db4098549986e64312a46c2930d1d0a46148828d0ecd521621f83eaa9071c1c42f547da6ae54f47f7546f83d64eb270ac55d0b0d381e70a8e06a8d7147cae95469a8d218d43138c78a8d338343148c5e8ebb056c3ae5443803e00cc1ca4e3f88fa50ea703ce070a2614247024e079c0e143471f543d8d5e427aa1dc55d2a1d50ae6d885131b8539fe3838e7ea84311fcac04e458e121c1c722540d812e027406280d32b054fde36a86d90dae33ea9fac43f0882425a9f1c5590c7218229f0c6cd294d4f5e243903aa78b1c243838e7ca047408c20d53ad84ea090a94fd29f03b54eae43c8825241538e61ae83ea9c6b38d4313862918dd38d665286351c71328665086270c52188c6354ca39c6a18a43118ca698db328c313862918d9328e65186351c6d4e9eafa8718a747158c2ae9110a6ff54fc92753578c7e17543465345a0220cbcafa53298c76181c35687189cff1c143848e7ea63b1c24862531b8c6e1a3a987c36b0b0538d674b862f194532869878e350c6a328298cc5150a262be2987c62d0c5e31a2744ce890bb617846f54e899d12177c6fd5309a61218bc3158c94a6133a243198ca0a6031b5c37c52f18a2a142458a52e18c6e1a7a96fcb270c662a5a969c6f10ad21b2a964c8592557207483a52738d8a1b04939529d8bbe2e42940c50914e949fe5668509159d49ce11185ca8df31b3437c527186da12ba931c5d91d72422292fc55d0bce160a909c6ef0d9547d63128629152942e631290b89c4f389c57e85131645389e28d85151c4d47a6197920110fa151c9018868a32f465c289851515ed472e28d8a76a32f388c28d8b1ca24b122402e8059095d4486721850d1c152c0e89085090a1e2c0a890ce3f0a2a2c0239fc73f0ded440631b828b0d45268e31289a32b8d43a6319885ea1c3571c86ed5a9109d2c4628c8b109c2f142c28b8e16a1b320ec3f95081a1020fb2588c50b0a222c4285dc4352175432602e8398a18b11fc84f50c386f2537a70ac50b0a2e144470a50bb88d20fb285cc6291881412e857904aa0e741cc42750b58aaa1b5c98050b38b1616141c794baa1630c9c93950afa6321a92853d5f52021429698e86a4a1431bc4184509f8da255f284ec4690aa14266234869ca12f1b8439250958c6e576a849d08107d5423e02a80b0a1171c0c2f58de8a1071894841508181be033484050898ab2191430350878d3a1a7c13b908582060a72714ce290c6618c46344e29992a18d471450838c52189c6325081853a418212dd20d04b541fe050889108132034204507d872a162257acaf520fa2bc42898b02a0fb145428d8e0695eb145c288851915e941ee586851b1c2135de6bb851b159541d62e895cea0e7208c252506d8aba179c2c25061886a1104351505b886a0faa82cd4e30949415e37785c0a0a70d8c21e83eaa0a31914aa9504b888219fa39ec47f0e79412638385570c4a411e9208576a0871c1c2ab86252bb5410634a872493070d2c38a8982a0771bac36550398dc6172a81ac5d917e129460ea81cd14a140ce37785caa05b0604572502387e210d420e4a3194622b4280fc1d513d1406e2ed85dd1bf940662cd858aa02b06fc1a24fd58c563f52809c6252931404636e832f0e31402e1b583f08e7b1c1c2ac86d70e793ff622082811ff940261b5835d0b053ff6121803307e13fbe2ea95ce9fc70db42c14fdd8c7e17544374197837a065a75cc6d51d7221627eac5db1f97217c43f86fc9f9325bc1f84e618aaa173c315958c9cb3398431f8e589cb718ec3228e5a9f8f124c3654fc58926057ca6a4fbd8c4a365a7cac12b0df5397e31c8e5e913b22749364f938ab219143074f9190ca21643064f8581ae00d27c0c63b10dd3df631f95529eeb0194a804f718e0e533a7b1c70510be21fc9274f5b8c463a327abc87f0ded28c60e78a309eab526ca624f3d8d9e3cf27a9c2810d3d3d3e37087289e9b4c3c38c4f3d8e0e18942ab94ce9e733a5c3158e8a9e6b03c4994478984ca1e22798c51b2b7d3cbe25e95349e571b74a7d4f2781ce) (ReplayFast.packedGroup 6 0x55a41205743887e13ec696509b8f221dc409a508da1360ef48465741887e34b2b9fc1f10b5608a2b9ec361072d5ceeab49260a6634cc414b573986aa10a41d35737807201eab9ac62f0c56315271cc4351c71403e15583209dff07040c74ee3a01e3bfc771528f84ce4a3c78a47a59f4e3e843d28fa48ec33eac7ce8f9f1f461d847d2573382ce3ea2948c09304c2092c948573184c20a6a3f4c7e90ebd5cbe080808aae5b2c7c4f381d715a55cae5778ae30a422b82b94c1f104fa089ab93d493074e5c960079723802a21ca52cca591b3e28dc0e78ada94b35c8c59281cd14b15c8e0eb81d513d95c2e31786290ca1161eb8585050a02161c1ae9484ae4310cc32b42df80ca019c16f571f87c61412b8ec5310a015c6e142822cae3314649f0560181de580403e571788421172b8ac3110dce1c0ab89c51915195c462ae966d20d95c3e2b383af0b8d5a6e18782ad2d3649a2abdc6cf2af61ab43559046ae1b1b5438293e08e2f1b5c3228716ae171b14280850506d65212b84c6eb0e4a14ecb83c43f07d120d629281890f0620d2b82c5650b855c0e830865d0c315c06287885eadff1b3428d8f629f971b3428d8fcaaccf0174b3c5269861e599a278d26909e15bf62cc8591234526fe13189bea6eb03dc9ba534780c64d1ab7dc5b124515be601d810b033203b40c496a700f54de6080806b038e4de2b7bc09b04fa0382b7ac42906aa0e92b79c10b03520622b78c245048207e430c56ef8372054ab76c7ed28fe2252b75c1010a9e58ba807c16d02d6403ab74c55f0c3542c685886a2adcf196c34f56e58cb6186a3fbc7c50fed5b8e077807c90cf18b443356e18c2a0faa75fc5131d7d5b7e1dc91d6aa7b54f437b42118c660842b6ec5190df1483ea7c920f2b9d55feabf86f6adb70aac19482daadb301c4037806d0de25a84363830cadaf0adc2c456d585025b4eab48242ace316f4b1647fb80821fea78ec4231e393c561338f149e0f06cc78348bd82ce22f2af9c51f2ce12c4631295f296072c445814ffd8c2a3ff2ae3c6252b8d0c4e07483129def039c77b566b8e0a59aa6aec7051ab913b638484eca64b09cc99248b980ce22e2960c06525814c9e048932691f3019447c56d1878600fc03d56cf8f3e1d3c03c8007042d51c60b58f1d077a49244478013000a51c2b66c091041d5b2e234865907d543a636790e8a0b31b4482c55798d9e55e2b64c50d10e15b1e29a8550ad8b016c92d8144ad87016c1ca56c18a721542a56c287067d199e33394acad7f14c42a850a5a14a1a72b5ec0cb019a19eab5dc61b1da6172ab5cc097013a106ab5bc099013a1412b5ac39d288a1052b59c15f06115ac621584eb10515abeb189640ad5b1b043618126ad5715841c485828f1303a43c456a98b1616142b08394a63b142c98e4f8581a23e1277fc16d02ce3bfab53c7830e955a962dd86ca894711fc2514a1d865a2872884c55f2b824422b51c1c7068950aea1585110a2e36d2b50c6f10b8d5a7e2c98bb0acc359846d7507d8ac641f2a67c6f3299d5a76b1a86a2ad3707a493a5699855a5442b4bc2f30d9558ce32f968b0d4557ee29694f2a21758cca0b910aabef57dcafd8ee4aceb092c1a64d5d8e161c1c6ae566b8e121c2c6a34d2b8c6a18a4695526f8cb2186a8a9d67f0d414546358926ea2171a74a0896329afb18d43148d7c9f8f1bbc7e35109acba59d27f3c2312cd53f968a88fe522113c5e78b91531fce094c8855679813a59e2607c32f065a303ab4ac32d06415a4eb1895caad230314068829cad1f1764600568d84ea0912ae5c48f2b9559fe06f967ead1709d413d861aad13157c83686592a9e186ab43c27504815a1611a831eaa0b0324a825633ac6658d434f568380ba160aad2c5e72b495a06b2593fea823040ca085417ac6a505ab3fc0cd05393be60228ef8acfb07ac123567b837a04740b1567986ba00d2b3bc51f206d59d6a60855f2c7e41f600f803320f959ce0a7800b108959c621591ecacdf0da41f4566dacb65406b209500acd718dc30d5669860a05d4186566782b649d4a699665850608a2b31c44307655916b228caaacc3358c1948d02acbf1b347e5565d8abe530430f81eb2c7d596e15695caacb3511473d86a0acaf124c0935655a0c20fb2b29c635179158ce35296330d3d1d1636a8745296d58a637896310d955876b0e9628aca358f4365564f865a32bab24c6d12c912d7e5bb8b8f06522e92487c90f16be2d82b26c2472c7e5302b25c0cb01920d12b24c32d2ad9591e314909eac8b3a6411a8d62ac870eec1e38f60ac831bcc7e3473d8d9a1cf2b1fc61f0cbe0902b1ec2af056200d2b18c2b32c614e8602b93a0ac770b9c3655639898258de25a86caac6b032c066867eac6710ec2395631856a00d2b17c43908e5243e197833316f1006600c890eac5b0a14114550f8daa543a097c6d5025d41960339064ac571abc24e56299a260ccc66756278de6124c15a86ca9133147c44c52758de649d2b12c6c90609588ea6b84e49e9b0cb47a68322ac3f0cb418f4a2d865228b23f7c0690fdd5876197832d1979586e0b094d4ac33046408d86ca91b323645da56158e024652b09c1e70f4d58461968f7cac13113cb04560b8a6e058426756098c5a53b2ad3c6cd2b4d580e24a83eaabff09ec15043dd8832522c1ee923eabfb))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2e2c783bb08461edcb3dd2d7075559860ba8fa8ac3b06a47cf81752cf5568e9e48fb8ab2b03fc855cec501153f0601092249d8b05c47d44d578b320d4421883ac9aa705ec9794d418b4e565267dc7071a8131be319863118dd33de76295a299972f5c1968b7e9993332c6ab832919f532de67b8da70652354a607cc0f19920ccc6874c0f865e0cb465b495999960cbc4ac4a37897a12cc3654a2d945a30446108333189528b66078c1f065230d2263c4c3098e49da511ca1d145a28da50eca1d14453436b0e9660998f331c1998d0c9f773eec128824b1f813eee7dd824d2155593e26686ca9a831c243858d40a123593c84883fb1f65593e20183f51f61581e18d823eaa8305ac0a8552380420eca9d5c10925814cee2198844a56f0fd48b1860510221ffc1eb516387ea5c5a876c27126c1435621992bca08709b4a9150218cb25c1250fd2a911f2004c1d24a1d943a287a7e6cfcd1f0532d6196832f19693fa6288851514e53f367e681d7039e29b27e6cb99039a29da7c1c9ff13ea07544ed49a193422ee278fc27705393ade0bd972e9c1708a41864db582024d424d9c633243d2686197964e933f5a2c4c7c65f0d3d25fe4bf8db50a362b8a4bfc5150a262b724bdc37915b925661968cb8926704343ac87550eb64b1c3c08793256e4cec0c3492b877a0ed47c1491381fe24360bd808a920757041c948dd8a32146c70547ab920e243447e85cd120624cc46e89130f5615c406880cf013a026c04c9043125618a411a8945127e0d14196916321da13a4275889692ab189c9d549139206176448949458aba1984ae986e91d6d2496243921291bb24343d58933120624942ef898f0ba2251438486cd01365e6c937887925de241c78f897b0646060446e494581361894319895924de2552472c8e5128925eebcd8327065a1f0c49f4977861e532a48dc2ab065255da3d5c7ab123525b646e88fd2042410a4b2c47f0256127a3efd2010fbe47e2472c8e512fe25ec4bb896511e308d404e8097013602640508fe91f9a0f440c0896c91d7267c4d088f10a1a1424475499fab2e23d647a85190a3614544cf959d135523d647785170a2223ae475959d11e9263e2868509130e56744c749a18a2a143c4d0959d1365410e496978f124926961c596b892a326944a88b4a9267240c49985e1122540c6014801b028940a6bd489749fa3094412690309e7f1b3c8214e77813a026c73b4f218d861b1c2e04f178c5e5502205c0a108153b2697791f886af17341df8356920724ec79f89071d922374481890d01a2033c194833f1e2e0b1c7e84f1781a2033c19f890d12060ca4062829d1e2e23f2764c5cd2c0d3b1e86a8ff68f971f2c8144ec39d8e3c84761824b1d913c8612682511e413c5e04b809b1e2d5ea611a895e93ab1b0c4ea45739f4215cc7d657a782ee051279fc6e71e7d5e9604e809b0c3d5e8e0cd81daaf4312b41cc579fa5ae0e9a79fc5cd25093c7e49688fd046a241a763cec71e3e094c79f57698dd21594bb4579d81a2033c1a2579b925624942e98912af33123c2835797873a511420c4d3387160adca644abb8e0e189c28d885e956f34cc55d8511156d34ce28a85191a655e5601884951dff141477f84fe95a72b5c56d8f7d15a536166c2851515955e4e5868511164534c6698850f0a162ada698cab90a3234c2bc8d7911a76145455c57918a1e142455d4e7196361454738527fa4fe14542878d8caf1f026c04e93eaa5e34bc4590850f1cd95e3629d93b6a62f145442f4883a62e220abc5c1091159551e3159546a6db4db4b7a5789881e03f421a8474908f211c2ba578784c6085abc2c015042d5e0e3ab87ecaf031d2403c577f8c565df62aa958cada303c4b6855358c4a54d2333c66726b150fe29f943ea69b18c49a6528f81ee4a3abbdc6f106195de62fc95f8aeef1b7438283332b155dd62b2861aaee75c6c752869ea9ef0c44a7b57718aca19ac30d576f8e16487ab0ac36909ee0fc2459c505116613faad8c34d0c6e56c28ebd61523ad537ea6f8f56aedb1b2c2e59767a4ee5d9abb5c6372b215da633585c0a7a7007c9e9576785060bd4113576580a602c2b57d6af00695d8e3359096aec31bac2a08728aebf1ba433585c28fef123cb3743c987921fdc09847b59896310c7be8c4683ff03bc13081e5007a092c14b87b503fd5d762a481dcaeb7018c07782610ecd5d6625a89c8a6634cc4999509b8342010407380a30c6a1fb226ec49903421514020909b0a8a068402080e7026a1dc43c881db035e22740d084dd2eb1426e073909aaeb32c3426f89eaa13706b484d81da8fcf0d4c1eb87e706fd5d5e02a94eaaeab0ccc155831eac4b111cba6526f8aca49ba994c69713094a6e3cd879503fd046e08b811b0a0143c623484149f9f1964a3c4ec583423f3a6d5c6c12c493446049809121e1332e6d58d110666332a451c4311d891aa6072807c8d4f0a0412146078e0e188c353885b0c0e4ca4354929a8d4f228c43b86a70e311d1e8fc83290e8d5d4e368851910bd5d462ed95349fa706640d08fd2a05340a47d750278336409a814c19b20513f3e0cc8fceaa7b5d445fb8c090b9e2ffa349d53d0d255d46ba88bf50baa2fc2ba8c5d10bb62ff2ba7c60513255d36143867aae9708b411482f124ed5d2603483a310895d1e01c80a2ae8b) (ReplayFast.packedGroup 6 0x3e7c0e08fb50e2a4c947d38687266a3bbc16687b71d4e1d349998fa0a64b3af407681471f3e0704c168fb508664c9416692871f424af49c6d72901263e92992cfab1f6a1c54219863701da069c961883b264a1634395956f127a4af47d0533581da0d2c9c683368ecb036c2de9564839303b40d380c901b60efc21787ef28e209cc1328fb31f72513c7d34147b05a069c75e8091028e3ebc2c784312669051e0a3817f0392131c086982d01b63af43b28427085a3ecc7d89573305560be343829aaae70d8c0d380db01aa1eac75e8ea7059a55cc7d6805d245659e4b1885b72c811d960868091034e036c3b2582d81b63af405a826d04e6099c7d28fab1f4e07c40e181bf1f3a3e7c0b5954f30573e8401e936930530b34113578180c609c42c88873108a001cbc04e3184e2107c2218437087a19547da8fb31f620f1c0788e310a46118286ac1c721aa3ed2c13c61b2c29608e1368fb904c23e9c1009438afaf5f5c2c6971aafaf02d4c118fa7250e5f5c7d0582384c26082be0c7ab303e3eacc1197c11f49607e1328273303d608e130826d303f3e9c7dc810308764d6ab4fc2cd00e601a421180f1304e1d243a687eb256a608cb4f8f9d04323e8c17495751f56607c7d24219877e164c10c569f80e6609c3a487eb30460efc177969f1f45609e1de80f1304b0594040582388463af42c6952eb0435ca47d2581f836e5fd278fc0ff1e3d415601b803d007e3e847d681e920a96076210835307ad606e00f8228923f0a0c08081ab24fa48d47d6801f06a208a42c6891f02a160661e2981787660d6c7d658158636062ac09cfb90d12109c07b858d04be12fc7ce8065036e08747d1827d1f4a559c41d86550e2a5c1210ec1b700ca0b4c9a492db258a1e74008821ca693002c0069348b0231a2407b825f050609fc7d18fa52f663e8481e92512fa1603e04981e726bd603612f827704f23e8c7d581e705a6602e10e877b138d6026b8b8fb8af6f092c5a452a3835606b4787cf9d05f63eaa100c0930b7a3ebc03485ab1f6e038c06680c9019603141008ebd02025ff47d98fa708461a2c130824b2f6e4ba2100c1e503fa16f47d785ab1f6e163407180cd007a0efc03e94890e921d2c3a88fb125ea3c3c3ca87bb1f4e0984125950d04020a642fd85730d160d747d9840d07d53c3e0818fb31e1e108c2138faf0b7a3ee2787c1031f6600f42c692a31e1e3eba951c0e300c6024c2de8fb904da4af44228f9d035e4a8aad1c1031f66108c21292a31f5d50e607f8ebd02063ecc07180cb28723e8cc0495a30451602607180ff1d7a040c7d994391f46032cc058faf301208a2c05c0ff1d7a040c7d980e328e1602601980cd0765568e21184251f5e131c7da5439812605ac0d5826928724af423d82cd084a109c7d595a31f69601e0b2816b300b058c7ce522f884a48ba911cfa925763e827e0cfc12445600e9678fa0b003004410b56739026203c9639672afff16c4a8583b2affb01ac07f80e0aff70ef42a78fb2aff306b41328844afef063c7cf57f5812609ac96d536784c609a47d393671f495fce7d482ef1f4554569bb9514afe301bc99980791f4200dc0f4803f006a4ddc7d657ef836e5fb67d482ef1f395fa6bf097e8afd706acbda57e981ea01a4210809512263e9cb9f97e32f6e4b6abf3c4e7032d244e4898fa8afcb05cca2d57e3a5ae5bd2b9fc25f04c2098c1338fa51f465cfc7dc57e1876a3eb402897dfaf5e0222bdec263084601a407b80cd088e11047da8fb1012a06bc96d92d72dea0ed4bde57dd9f4e03dc13386892aea0a64bedc24b1f495f6601e97d4afaf00f4a4441f383ea07cc51b5379885e4de47da57d581e201f2be9c0f70d161182be8c24b05312186bd98fa303d203dc43092d7107610c403497cd0b1a55d4ab28fa50506559c7d581b71f3a08acbe7c2ef1f515f361de97cb88620eaaaecd5d924695f267538fa0af8f05cc04257c5887e5852be1c157060d5f06b9497bf85d23ea2bded4631f595eee033876b10e6201c00a83daa09b024c82657b99f4a21047cf57b7835e06ac7da97b589763e72bd9d7ad1d7a354e6a98fa8af63005401257af82f63ea2bd6c0f704e25eae1de88a2af533eb471cc40d1c71091607981af04894de621484231f623ecc04e9378af3713ec9295717886210ccb828faeae170b341a35705896e3ed2122c6870b22098cb828093001a3e9410b827f0f4609143ec85fb0ca15c1613188731e4a079c7d08ed71f4943b62c88f1521d95a2e0dd81b31f6a13ec7cf53fd9f3a4a8e2648fb4a4cf0474a574f15800600349514e31812a10849b04853884638c443087fd25ae203c1d39375069e00541a883f310a63eb2718c2670d1203dc21186510caa17ec3898e31074e4b5c40984610a8a19d47cf81b303623eac7708f9c9c63069c1a7923f09f63e7c0d981b11f5638c47ce485384ce1a242119741290a13ec2fd8f9f036606c47d58f9d10a63e8c2cc86511e0b4ff410b485385f61796b0e8fa88bc75a2c78a968b0b1e0eec133868901ee108c0348ea11d460a64b8283a70fe64b5c429883b1026178c2f28f050caa5c2c9ba84610a2643a443c88a110aa527496d83310a46499ab82c68904ce03dcb4582990b1e0eec2118069001e0eac3f992d710a620ec40992db0bca1954b85937508c20cc42918513112d)) (q (ReplayFast.packedGroup 6 0x272e924888e923f272c7db81dd1f56071c7da81bf01da247c7d787791f3e024403f8fa300ce069c75187668ef310cc2158fb90ef23ec2751c07f1f46036c1319784923f07747d581bf1f3e02440e38fb503863e74a8389cb1f6e01fc7d181a701b610bc832978483bb272c7db80db03ba5e123bcc3630e8507760ee92c31f3a03b40de8f9f012207147da89cb1f6e069c06e80c906961de40ef854508f201fc7d1826f00ce069c34086951dde3ee499d87b28ef307749618f9d01da06f47cf8091038a3ed403f8fa304de019c0d3878d0f262114b67842f0b1a247c7d741dda5863e7407681bd1f3e02440e28fb500fe3e8c13789cb1f6e112403381a701ba03247508ea321da3ee434a84790a8a12fc7d7842f0ece21143c987b326563e9c3bc8eef069618bc0ee819d2b214cae06d9320a58705ac03f8fa313963edc0d380db08f603bcbc249cb81da4b0c03f8fa3034e272c7d78593077e5c9c19bc26f1f56541c19b92a5a54a02024e5c07f1f46272c7da92c3034e513c7d880952656541c7d58f110f3a5764b65c4bf1f39576613782d3042a00449625507838653f60b58f9ca657513c7d8809500fe3e8c4e58fb52586069cbc08fb929fa4cac99980791f5a3e84003922b0b1a21cc9af950584d260b2a7ec09500fe3e8c03381a701ba03243a4874f0e9a1dd43c095590f263c4413482631f563e9c0e181bf028e1a647ce8f9f08f2546c275854503161d1c0ef544f86c601fc7d185cd01ba036c1ce924d0b1a513c7d6803f078a01f43a492b5207a3e94a7e9253091e5b4aa7ec5650c2a170aa27c39d081a541482984d10aca240a961c0dd019202dcb8b8fb913963ed4217842b1f5e3ec41b192c3078a0e747d6840d2a0a5b2c23a52c3ae2e3ee405b89cb1f6a10bc7d792c30e9210ac7d8836300fa00dc01f8fad081a53f4a8249cb80fe3e8c0d381c5038e3e744e58faaa5874ad43ba80c100fe3e8c961858d207a085c7d281e10022513c4478f9ca89f036c0e28fb508564da64d88fb0a5871dd405b807f1f46069c9618fab123e3ed40e289cb1f394b0e0e181bf1f3a546c447491f88561f461ce8fb0866f069c0e181bf26d23e72150c267305d05760779332828f070c0df944f1f3901fe03f81471d7a5f3caec414780fe036c0a390ed1f723ea4177822d0b765d620a3c14700fe03b403181c51f6a070c7d581a70192036c03c87510e9a1eec0ae82272e5207a47d28fa1135a5fd47d38433084a0a847dc86991f650576be7807e828f01fc06d80d5019e00f401f8fa11f5a07a411482270de20be40ae951480ff051c064807f2a0e247a03fc0c900fe3ebca8392c280ff3edcaec807f1f72036c0f982291e3e1bc42db8fa70d0e3ea47dc8267059a069c17482e51f561b2c1a58eef0f661f4419b871509863ed2961d5d9059a01fc7dc8f9d1e3e3e9c07992c32a135efc7d5491fabb201fc7dc8f9d0192036cc198faf123e1634a84583381b655ce0f985b1045101fe7ce80c92ae601fca83983182d63af2ab9c0c9003e051cbd78082828f051c7ce50d59f4a3e847d3824b1689051e75e80ed02d643547dc807f03d207c47d08fa5007a01e43a487510eea1eecc188fab028e26b4ab95831834e06fc9b4d51b029d435675e816b01da069cb8b90d526d2000c002803d25823e84133826d305b3e9cc15d54f1f494da60b590d501da069c9b48079001655c29b4d0ed00c6069c07690d526d24a347cf8273037e3eaaaecc0c901b65762762cec5010559c6a2d8fa6923f10c406494631f5a0b3406d96711f66247c7d592c301e65e169908fa6ace310c41a880f5076a4b0c1d38fab0fe206fc0e392492a365bbc7da407f81b608a42d58fb72ce23ebc11382cd0b1a069c064807f2f0a3af41df982b1f6a10bcbe78f9d0756492c0a8582b838a071c0a38f9caf0b3edc041930b009e38542b98a0080ff036c11381571f3a3edc16682290b1a069c0a8877f24921fd43a797af1d7a0efc03f8009075155ce7db95731f4d581e064808aaa0f059404550eda1da3edc06d816b1f3a3ea4a838fa305de08b411385af096a49daa83d71702d63e7425f8faf01da069c03181c31f5609cc0de8f9f01224b6c3ce92d72a0e5e141d655078b324af2876cfa92e2e173431b80db21da3e8c0b58f9d05de089c11681f5097e415a876c271034e05ac7ce80ed21da0efc95ec4bf1f5d435616680c901b6089cb9481e91f4a3e84049826d257a4354a838ebca57b0b34b948fa504da024c06d822703d23e8400f822d019248d475e8147257a3edc21885b11f5d55ce0649414a587069c139843111f23dd404981c9801e3e941d6858d2ae9051e96181471f723af40768fab034e037406d806303920b349438fa1007a5c6c113972900f216342dd85bd03c23e943a4874d24ee3ebc13597f525ea52242178fb11f6a58540e085fb2c0e3e7a0e4cebd01da069c0e48fa1007a01e43b2c7490eea55020e4c1471f723af40768fab0eca3ebc1df81c901023ed43a481c10eea513e99f8f9ea587051c7dc8ebd01da3eac0d380dd01b63e9c132834b264a0b3499a92c30e261f5c3dd833505361a04769867d1f4a16f418d8faf1f3e07240e08fb4a64b3af47d5834b04ca03b47538fa1007a4cc41258fa503e248248fb82431f5e163430a94891f61051e75e80ed1f56069c06d982d028e) (q (ReplayFast.packedGroup 6 0x74c401811d1f3e024410081b3254a3e8c0338031023e0484014802300fe0384b27876b100e1ee495c8107005e3ed4b918fb109d6273c18d8fa50486184c2fd86cb07b60d542668faeae473e7cb5297218a020fc2b52c0670bf61854b09d6131f49593eb528fb5085e10ac7d78fb126c34d84b2756a589923ebc2118fb32d4a10a47d856a5ae4211b4af0886389961b2a3dcc1d3100604747cf81b3254a3e8c03380910242047c10080310ece5a947da87b9084613247d747b98062047c09081d3023a3e7c0d9809104024a947d1806710061d9c014802300fe107cb528fb50f721e7c0178fb326f63e9c1a5829b0d02218c7d784291f625c842c6903d13623e92b90c6790cfa184438f86caad4b10bc7d78863a8a639ea401c023005201fc07180f501c210ec7d941d3823a3e7c0d992a51f4608040838023005200bc03f8fb92d4a038c07a80e11f6610dc21c84351f5e3ed47d885990e2a13ac0e9886310065c8444f96d58bf6090c7d241d381ea3ecc21c8fb5086a3ec427580b7257220e40c481d30a4d5a967dc811d1f3e06cc9528fa300ce024410096712d2f4b6c96b84bf1f5e1664b9183acace3047c08e843308623ed492b8faea54b5f3c95245bf8b6e16fc3655615aaaa0f6ab03d51b1f7210c42c680910dde1b2c2d28fb7077e179439b55d99f66040475e816b077e0202a83c02f04510806a8395d92a120ad4100827304d63ee47d286132c814df6011802902024df2aecd50704be4a9601782268403541c12f802f044e541c1008fb904e65422770d5d902a50806a83825f020e00bc100843b088a111c2208fb31f5e3ed47d88ee1045e0b34aa592a51f3a5bbcaecd24b2de94a96017950704be3b84117812106020bec7d596d52549552e1de97e11d793b8610086730b1a11047d884471f6a11147d7950704be041c017807f04863e941358fab06923b8416692239e163e72100d50704be008c014802f00fe03841218fa504d63eac11482012445546e2da96a4aa0f3e8c1378fab04d23e940179260a6cf09c47dc807f08764d9a2cac7210c261b2a176c25f084a147c03f859505d64be47cf811f092612fc2608faf0d960ef41768fb109d65bd43f888390a56513e389834885db4be401882eb0b2a097c1769361212e0c5a9b0c4410c22556a99ac1bb2c3a0bac7d552d3a46a3af2917c1af245d38c62c88271042e1e8c40c87d91c6149ce159927325a54cae2138431085a3ecc7d78fb1013a224a97ec71303560b340628fa700fe01cc0b581051f520ba47d5981f26694b66083818f2a354a961358fa4801706dc3a6806501ea5fd47d287490fd6002c009884504de09947d18fa71e3e3af4aba858d0b7a222c7d74765836e05ac948876501ea01ec1de83c71f5e3edc1518a36a52306dc03280f500060024002803d029a3e843bf92c72ade1fd42c6888b1f5e16f47dc842704e64b6a876c1ad1f553dd615a81212d2d021e222807f04f65ff400d80869d47098c07981ab03c6085c3cf9299107212dc7da842512e6152482680951f4a3ec430a92531aa7139c29241dd81ea019c2c685931f6e1c0498585f71f5a1a040ee83b51f6a244491749b584f64bf21b2c3b525b10776bf48fb1087e027403f81dd1f4e03fc9ad86971f4616647dc41ddafd60774b9f86810b1a5fa47d8842301ea01a403589b506ca3e946a98fb90b3255d47d14d53819610fc30a96352c2a1c7cb6949b5887e027421180f500d201fc07089b51f4616647dc923b05023eac7d2834b252126d603f96f7050a3e947dc80930496552a1b2c09304964ba2109c8f9074907766a98fa0838b01fc12f82672ffa3e9a0a3d29912b501fe4da81471d7a07747d980f5038a3ebc03f8fa3034e0374064842506ca05949e080831f4200841d9858d04263c94b384365828e3af4064836521563e721b2c1dd1f66109407a81c51f5e01fc7d18ea3037e3eac13782d306ca16341ce8fb1012a3dd2751c1471d7a01fc7d18ea304c63ade4898fa69d473e7c0ee8fb3084a03d4b664147828e07747d980f5038a3ebc03f8fa301ba0f0c1e38fad1f6e48a425b858d0b5212fc7da8fb91f3a1de48768271043a5b347d581bf1f3d051e0ee8fb3028e10944dacfb5038a22e625b8fae828f051c75e97af028e3ada1b2c07f1f4607747d980f5066f09bc10e421383ba3ecc07a807f1f46024405c8f9f037a06fc7ce821d1f55051e0ee8fb301ea01fc7d181470122000c0058f9f037a06fc7ce8fab02d626d4a30414783ba3ecc07a814700fe3e8c0d3833726c1056640c845a828f16340a38ebd038a3ebc0ee8fb300fe3e8c06e80c907660e74010835b06ca3ec420b8083012a55140b281591f3a22e47d581bf038e3e7c2838fb509d636ca0a3c58d038a3ebc0d380dd028e0ecc1ce835b1f623eb404a803f268d051e03f8fa304de084c7d59507254a051a0e2c07f1f463a8c7ce81c31f5609bc0ee8fb301ea4cac75e83bd08461cc42cc8fb903ba3ecc7518f9d01ea06f47cf8091034e01fc7d1806703863eac13781c51f6a4cac75e83bd245e1a0406e80db0b1a164c33e8fb71e9e17da99dc03f1f594cae7518f9d02e6581a961c3b528053adeb038ebc9d4707747d9842301ea51c475e80c9121b24347d44779885e1de47d741dd83ba3af448fceb71f5107760ee8fab038606fc7ce951b123e) (ReplayFast.packedGroup 6 0x1f5c4e6450787a63e7c09181250b7e222a276d2c702a50f4e0128f9d036e0c9c118810702fe141c0c584e709da0f4c7d892530bf61d821e9c107004a3e740db85070316080404984e709da3e8c16981e7258a271c1e9944089db024c10080251f3a06dc032823102fe218c3b392492ace20ec01784ed1f723b142c685b70b62547c7db8fb10d0e18143284ec5804a3e740db8201020e00bc9628ea1859a08aa276c2850b7a13b2431c025005e218c76d89cf856a595a431cfb9086610b47da8fb12a3e1b1c92b4507804a3e740db809300ca08043c292b9258e1d9c11d8fa30a0e0a14c044507804a3e74083802f00fe13b42de8fb9084e3ecc9be888f1d7913b611782cd138d08ee3c2879d03ce074e1698214804b08040838031023a047c0908f9f0122074c11d80251f7209ec1438281050a3e9c7d58fa51f4603cc18d806709da3ebc2648fb526c23ec44e7842b256513b60e980251f720a147d184ed05023e940f38201003a09ec7d382170b263edc033811d1f3e0a1c7d5831b01e6047c11d80910242041c01790d50a0e062c95c8767085e3ed410484cb27d1141e00e81d3019600947dc82851f4609ec7d382811f4a13b47d481e70402085c2838ebd00ce03cc11d811d1f3e024427388630e961d8c214842307463ec47d996e324424cea431c4e703a600947dc827b050e04741408f9f1f563e9418d801d01960a147d190d509da3ea40f38201042e164c7db85071d7a037c018802f25c61f9411f85fb04120fc42b885811f623eb41aa83d1077200fc1bf450782e2020a276c1d3004a3ee41428fa300ce04747cf82871f560a047d2831b03ce09ec7d380f30476037c0488201020e00c43cd879d25c61e0c96d823f031610a42fd8506804b074c2768fa704ea09dc7d28fa310c61e6c012858d20790096431879b03a613b47d382771f4609d47d281e71d4200947d74ea183a6037c445c0310765218e08e8f9f03a613b47d382791f5609d47d2831b04ee3e8c0f3823b01be0804083803125c61e0c11f818b0bf61814283c4e707e23ec2276c121023e00bc2768fa30a0e3ebc2df815f0455141e2768fa301e6141c75e8fa9023a3e7c08f8121040200bc17796070455141e0e980cb003a3b12276c0f309763ed4219823b00ce04747cf809104025a5a227c03f302d08ee08e81a91f3d074e2278fb92ce204747cf81a909da113c7dc8029004601fc11d80e101c64a947d180670122080401787691076074c826888a89db13b47d7823b00624fe20e9c11d1f3e06a411d84ed1f5e00c438993f9254a3e8c08e8f9f01220804014802300fe08ec07080e303a6141c7d544ed89da3ec42278fb90052008c03f823b01c2038c0e98fab254a3e8c033811d1f3e024409082010062166421881a90ed212ec10d883b2e420b342fd944f0cad13b62278fb90052008c03f823b01c2038c9528fa300ce04747cf8091040200bc21688630e2613b47d7859903521da4826883b11173e94aaa865689db218c389844f1f7210b4014802300fe08ec07080e3254a3e8c033811d1f3e024408f820124ae3ed40da84ec90c701fc0e988631f55113e03f81d31f56113c431c15f06911c8625d8fb48a0f5c2c10d444f8052008c03f823b01c2038c0e98fab254a3e8c033811d1f3e0244090811f040200c438987210e461b2c7da81b5089e3ec421584ed89d61d9c41c852a889f1844b90423ba54a3e8c3dc823b1f4a04747cf812109da3ebc221843d088a3ed42838fb11f7206d42758605089e2f7a276c8631f664a947d187b904763e9420f8067023a3e7c048820109da3ee422384411f6a3ec40da954b2fc64b6a276c1e7083e04747cf8201003a00942cc87a3209a1fd40da84ed1f6a0d5421f8fb090c71ee411d8fa5083e03340e98fab254a3e8c08e8f9f040200a421b939908723ebc7dc8fb50b3206d482647b98f72201e0768ebc8f7303d4266c91f1f6508ee0e98fab04763ea4175961c8477107c9528fa300ce04747cf8091040200743b492db0ed64a6496b880704763ee4266843d086a3ebc7d985992f6213b23d3d2d10ca113b6066888b1d7a05cc04144cd823a3e7c0488201083e4a947d180670ed6201c11d802f0486113e7d88fb9083e024410080670ed6201c96d92d70ed220ec2fd94c1099a13ac7da844308723ebc7d9859906aa19441d3844f07ad133620f8031003a0f6c1ec835307e60e5c7d6423b883e00bc222844708823ebc7da8fb109d60d54b0a41d3a54a3e8c033811d1f3e02441008107005e06cc0e988030f724ae411d841f088a111c220876b1f5e3ed47d8880709d6273c1aa831b2daa0f6a11dc7b92572074c401811d1f3e06cc9528fa30122048408f8201005e08ec2c694531f5e13b47d28243099a17ec30a8fb51f6210bc27597ba89db06cc10081070062079c18d904d207a062c214879b09ce3ec497183f10bf608fa266c2430c26218a11dc029004601fc07087b92572074c401811d1f3e06cc9528fa30242047c0838031005e593c266823b1f625a94121923f1f4a139cc0a423b8062074c2668803023a3e7c048820103664a947d18067023e0484014802300fe0384b2787690f5a1ee43ea92b9020e00bc7509613048619fc7d287130e3e079c18d8f0704761b2c3d3818b05aa0b3c2a9862909d9584e03385fb09961b2c3099612899b)))) (q (q (ReplayFast.packedGroup 6 0x3eb427d9220841f008c014807f01c603d407084391f650726017820f1f4607241419829041e3e8c0e48283004a3e740dc814d1f5e062c7cf812502460804083802f2dde1dfc3fa8335258a024c04a800f1f4a3ec41d6858d0e6608bc30b82fd0d950cd601783348393083c7d1802f067207240798fa704ee0cd619a858d045107267d581c9029a3ebc08380251f3a0ce4b77877f0fea4b1c1078fa30372062c7cf812300ca080401792c52fea003c7d283ad04fa1634a69822e839305347d78107004a3e7419c96ef0efe1fd4963820f1f4606e4032820107964b14bfa81c88797062c7cf812501e63e9c13b974b0b1a0cd219cc20f1f460b34012814d0a3e062c7cf8125005e0f2c115420f804a3e7410782d310823eaa107c20f1f4e05347d788031f72166419c80251f3a06e41008107066a4d249624841841e3e9c0a68faf10063ee42cc83390a3e062c7cf80251f3a0804083801d00fe0b347d48841068e3e9484b809310c6038c07692d290c706e4acc92a8867300947ce810704ea09e47d28fab05a60ce4b774803841e3e9c0128f9d03720804083807f04f6200c28392c5059a3a82283c02f012602549b48fa489db1664101420f81e600947ce81b9029a3ebc100802f040616642c98fb91f6e083c04980951f4a3ec411dc2811361083e0128f9d040206e47d4810725524b140b282cd272d080ea4997250759062e0c585071f7200947ce8091029a3ebc1008023005201fc13d880304060384bfe81031d7a3ecc0b58423041d080e2838fb9004a3e740d88091029a3ebc0328201083e110421d876b1f623ecc3fa83552a960e920c5cfa7004a3e741018fa304760b4c7d582cd0316222a11dcfa70316080c7d1814d1f5e00947ce823b1f5613b49bc888d1d7913b67d380f309d908ee0c580f304063e8c0128f9d113605347d780251f3a008c014807f083e108c0708fb30202120c75e418b81e6141c7dc82031f4600947ce81b1029a3ebc1008107006201fc06f828705023eac7d282d3063608ec276818b085e10a421184e71f6a3ec47d983f10ce2153c97d450784063e8c0128f9d036205347d782010b3210c44e389cd1f4e03cc28382d310c63eaa4e6c9c7029a3ebc1018fa30b3200947ce8275301a3e924e3c14d1f5e080c7d18599004a3e7403f89c7139a0cd4750c2d3139f0cfc7d549cd804a3e741018fa30a0e0b4c7d589c71115141e0a685071f5d271e0a68faf0862080c7d18599004a3e740d8809104020b3410d8335829a3ebc0128f9d020e008c014807f01c603d40708fb3087210d47da8f0b1f61080e0178335138e03cc1018fa6938f05fc19a89c7005e3a8427649c7829a3ebc012802f08623ee414289cf045d0cd601783350fa70a0c1e9d7bf044d0cd619a8fb707a603d40798fb31f4e09dc99043d38b1a3eac19a8fb70b4a16ac1e9814d1f5e3ee4283c43109db00947ce80910362041c10092c487a705347d78fb9086200947ce81b1012201941008107006200bc16685071f4e03cc11397290ec61dac06f8fa50f061fd418d818b09ce186c1f88fb106aa0eb219ac17f029a3ebc0128f9d004600a403f85cd066a0a1440183d3083e108c0708fb32bb2040c08087491f4e3af43ba933f02d60b3499243d3804a05340bf85cd066a0a144018f9d0362024403282010ece492427689c6866b5ab479085c10d8a049a0a6c0251f3a05340dc9704829b00947ce814d066a3e8c1698fab0fa60f4c2c682cd040201fc431833e911701fc19f486384f209fc7d38fa501e6413219ac7d307a6053416680251f3a019401785bd0b624c1cb9482271f723edc7d38fa505061a1c0798fab036e0cd4ab383290f765cc23eac101096e3ecc2128fb48fa7053416680251f3a00bc03f97171f723b6c7d182d3295a3eaa3d4d3c91f551dee7d595211f491d860128f9d004600a403f876087a700c41e983b28ec3501c0818fab26b60b4c7d143d3804a3e741008107003a033420f8443087a10dc7da8fb11f6606e404a80f5255205940419830829b00947ce8201020e053420f8443087a10dc7da8fb11f6606e404a80f52589053600e83d31f6605349128ebc829b05347d3803109260ecc0128f9d020e12dc7da81b902a649240b580f30b1a00947ce82012d9e3e8c2df85bd02463ee47cf864988665b320a6c3d31f66008c014807f029a040c4da980887a75c1407a80310766163424980251f3a080408381b9084a4b1404893491f3e3e8c09185be829b00947ce81070062053413b827904ea3e8c7d58fa5076616343e683398ef6256a0a6c0251f3a08040838031004600a403f80e111265ff40718fb31d7a05ac0d5814d2582492404880030e9e3e7c03d8123024a0f1c9228fb6866b024c0128f9d0402041c014802f00fe06dc19a8fa706723e8c13b83d32ffa3af40b5850725824cac7dc85bd0451141e13b84ed805e60a21e9c3351f4e0ce47d18277004a3e740db809300ca0804017841f088610f422287670ed23ed47d88fb90faa20ec30289cd0e2a0b3432b858d045d0ce60128f9d05a6079c19a8fa7036e024c0328201020e13b43d487d325b608fc19c86491f72021c75e816b254d0cd60128f9d036e041c1e98fa305a613b43e9833487a70f4c7cf8125024600947ce81b700ca00bc2df850701be107c2218445045e559c7da8fb9059a) (q (ReplayFast.packedGroup 6 0x3ebc3a180212fbd07764898fa72e7e247c7d980f505ce3e740d5806508461df40b2973326163eb41da891125b64b5c3bf87a903ba3e8a3bec77d2f5e27da3bec91f2fc23eca0bdc9131f4e05ec48f877d1f6505ee48f8fb3084e244c7d3973f01ea0b9c7ce81ab1f52200c7d1817b012602540488fa51f623e7c1ce858d269208744a68faa82f75c1448f8fb301ea109c1738f9d00ca244c7d3973f03561dac41e8fa90d12152439d83f302f63ec4402cd53245905ee48f8fb32a8a05ec98548038b625ffc74e81f306ce533c11542e785ce3ecc08090aa85cf008c03f82e7035e06a47da8f9f09923ebcbf488051f610b9e17395951f4d1f5e220827b2ff90b9e011807f0fae3ebc7d48171286a058c04480cd098a0b9c01092448faf1f5c7d6805127223ea23f8c5490e411f5e1a883b508465cfc07a8069004601fc1d292d725b60244bfb47a988460ed49dc477d9f5e1a24133842301ea1df47d197b30b323e849aa87a30f3a1f643db86511dde5f442fd8fab252a3e923bec5e31f6e1df43db92d72f5e1dfe211808b261602240658fad003e0ed41a882290b1a0e9a3bec6891dde3eac7d482e90ef31c040bd83168ecb108c22084471f623ed4bf497e10a925f4c7db471f9f5e03347d1871f1f421d947dc97ad121a3af238fc26300d203d420f97b31f7211042238fb11f6a02541aa954b0e3d1d9613184411f62111c7da954b012a03d420f97bd1d7a00f40d793468ec33ee42208fb1088e3ed4aa58355012a01a407a841f03e23e94130871f835e4b6c96b83a48c2f3e9c34580f3088a10f47dc8fb1045207a40f88fa12a663e92283c1b903763c3a263c4b32e963ea2241c07f07964d6a178c3d325460b347d380f3004601fcbdf84831f520bbc17882e51f3a5fc496c957089073eac7d280991f3e0c6c48343d382d65fb21e5cea502063ecc7d482cd05de0ba41728f9d0eca3eaa1a4c2e9067d0ce6071807c866b48ac7d643318abe162217ec17502c608b625a84c12c75080617e81011d7a08047d38fb708761a547d4822d1f46098c079802300fe0cc42c685a90b42169c7d787010bf20cd439883b91f5a16047d081e3042e4ad43a4933302d6601c7ce82e72c6d0cd63bc8fb501665ed2198cfb70d2a4cbc7d4422d819616ac116867d05de4bf47ce42fd88763edc03f82fd04023e9c1318fb71f5203cc34a843b0e0211e42fb854f0b1a16a47da8faf0ef206bc10142fd9f460a8614285ab2bad083e1ad8742840309ec9908fb6831709dc1e941538506062c7d281532ae63eba0e4c1f30451062e31b83cd2aea51e4399415385060d543f592f5085a18140a9950d1f42062cab24153885a0d543f58fa702a6062e2c683ac82a70a0cab28ea51f420bec7ce9439053905369038f9e828f01fc03796f71f4a1d443dd87490ffa018c3d580e126b60a141418fa71f723eac0798687085a52441508331208502fe0d79558816f040c4da40b39d7a02dc05995e91f4d02de05f807f016e09ec9bd40bf804600ac00d802d013a1eac7d88fb708523ebc2d49110816701bc0598fa2816f3af47d38025083e01fc07080b31f46051c7d580b725fa153c166834b1d7a009405f841f00fe150c0a686f3091e3e7caa092770efa1f5c9cf8fa50486184cae582e51f5102de7d5834b1d7a00940b580b701824c947538fb71f4216ac99891f72fb5051e75e80b3028e3e8a0a6c6751f6210a47d785bd098e08a20a3c07f0e460094bdf83488167223424182cd0f51009614282871f46120c7d54023806205347d7818b1f3e048c0928023083e10c4217842908463ee47da8fb11f6613ec1f886110d961c7c2a786748047062c7cf80251f3a08040838023005201fc0e48fb50166051c7dc8507088e03840a98fb3270e04047d38ebd02d623b20a9c0b3028e3ee428381c91f6a083c0a68faf004a3e741008107003a06aca3883392551051e0a68faf05fa3e8c2cc81c91f6a02cc10780251f3a08040d5820281670bf47d1814d1f5e00947ce8201066a02cc1e58fb90b3208747d5827904fe3e9c7d29811207a3ecc3d187f52abe355c7d892211f5902ce06f82fd1f4607247da814d1f5e00947ce8107016603d40798fb31f4e1d8413d827502a63ee47d2877d0b32051a1e5c2fd1f4600947ce8201020e0a1c1408fab1f4a06dc169936e866b0bf47d181c91f6a062c7cf80251f3a080408384fb1f62025419a83cb1f720a1c7d581b726a50f2e19a818b1f3e07247da84fb1f62139c17e8fa3029a3ebc0128f9d0402166410e95631f56181413f8fa4866b037c0e48fb5004a3e7408380b301ea03cc7d98fa70ec209ec13a81531f723e943bb87ff06690bf617e827d1f4a024c10082771f4e03cc0128f9d00ca0a0c7d581b725b64b1c083801d2552223c19cc16501123af219ac18b1f3e05347d784e709f6227c7d842fd83923ed40c58f9f024a048c0128f9d0402041c017807f041e0bf47dc951b0a0e08bc16692c5036e4efc7d542fd85fa05347d780251f3a041c01783351d7a0ef4a83858d07561fc49248227059a1f34a84433583163e7c092814d1f5e00c400e8023005200bc11382292c5216947db8f1f0bc63e9a17ec1c91f6a083c0128f9d004600a403f8fb3087203840d581011d7a05ac0e48fb503163e7c0a68faf004a3e74100810725521fbc04a83b91f62) (ReplayFast.packedGroup 6 0x5bd20e2c277098d035e05b87ab00fe16442c98fb91f5e09ec84140b7816e249c05b80d7038a01b47ce80871d7a05ac46041c58de201c403785cd13aa01b418485c51f5e021c75e969f2bd23eca06bc0b7038a01c403785cd0b8a035c03f93c9068e574c15241c5810e3af40378fa300da03b47ce85cd004601fc7d596d9036e601c23d40b7816e3ee43d585cd010e01fc0e481dd1f4617140e2936301c23e944038279012640f47d5879d096e5c5c7888fb483bb072405b87ab0b9a021c75e807f26b6107c1d88faf1e4208647d9843508725f047d88fb505364a1c7d080ed03b90b860b281628537021c75e8095077e141c07687368433021c75e83bf0f56008c07a81dd1f424a1c0f486f12a2a3eb43d4803f0fea1d4cbea41c98f56021c75e81c91f46120c13b956f1f421ee40ee84c71f5d07ce93b822883bb021c75e83bf007a107c17041c9816e3ee40438ebd00fe09c40e293631f4a201c81e92b50e9207247d7843102f507260438ebd3032021c75e844f00f9071613887ab010e3af403f80df083e1ee40bd8faf11263ecc3428e3103ce3e94aa781e31f4105ee1df8730816f1eac0438ebd00fe02dc13d8fb301c203d422284411f5e3ec49a587f3253205eca44803d1f4255bc7d1903d305505ee03f87ab016e3ecc0438ebd08823ec42228faf26961fd43a987f325324b5c04a84471f6a107c1e380f504f619cc0bd8fa30b765f540438ebd0046001401f803d1f5a3e8494381e92a2a0b3417c922282f7021c75e807f1e220864b858faa810f01fc035817b1f6e1eac0e28fb9039207740438fa704f607cc33180e0810f13340ee81c90b1a021c7d781c51f7205ec7db87ab00d601fc21183bb0d1615cc14280e108821d947d8881306aa5e7a0eec1c902f63edc07f8fa702023ecc0438faf0776108c2c681dd1f3a1fc414d41dd82f63edc07f8fa702023ecc0438faf0776108c0e4858d03ba0a6ebe9967b102507760e481c51f7207747d185b502023ecc07f8fa701c616340438faf02f63edc2a285491f6a0a6c13082651f4a3eacb94897d05ea572a14dc1ab0776108c034829b0fd6211400783a6853706ac34583bb08461ecc14d81d711f20eaa0eec0871f5e05ec7db81011f660eec21180ff1f4e038c0e4858d04c61dfc0ee41c9810e3ebc0bd8fb703923e8c2c982e701c603fc0808fa71f660774131842307761dfe3f890172e4d0b9e0438faf02f63edc0e48fa30b2607147dc87ab00d601fc17385731f4e02dc13d87d71f6603847d884230776111c1aa8fb5074e1df69188ef08ae73e8c04381c51f7205ec7db87ab00d601fc2b980e108761c7c7d9457382f63edc0438faf0b2607147dc8281050e3e947d5903d24a23bba173c0871f5e05ec7db81c91f46164c0e28fb90f5601ac03f868103e63e9c3458fb3087603841438fab06962e720f9c1c52bfe3ee20e4c1c51f720a14b8d95752c5a55949518fa5003e3e8491a8093010e3ebc034817b1f6e038c07f81011f4e3ecc130824b08465722043c1c51f7215cc0438fa303e658b2043c17b1f6e07147dc80871f4e07240808fb30d160b9c7d0877d102e1eec7778fab10261e74065807f04c6078c9e342e78ae605ec7db81c51f72021c7d381c902023ecc34580cb01e6013cab28fa300ce098c3be88170f760b9c7ce81ab073a02247d88165084259ca3bec57302f63edc0e28fb9010e3e9c0e481011f661a2c07984450efa0eca2b9c17b1f6e07147dc80871f4e07240808fb30d1603cc3d5806b004616342de8fa304c615cc3db87bd0f3a206410b81e103c63e8402780350efb0d6c1b18fad1f620f048b145738ae63e940e28fb9010e3e9c0bd8fb70b7a3e8c2dc858d039204047d9868b0f56008c1738f9d1f521df47518fa08efb01ac02781eb006a0ae4a264573838a3ee40438fa702f63edc2de8fa304c616340e481011f661a2c079903d0f3a1edc1738f9d03561f5482641c9838a3ee40438fa7088a05ec7db87ab00d601fc070825f050a0a041438fa31f4a3eac0f381c90b1a085c3ce87b7135a600a0e4c1c51f720a1c7d581ad05023e9404980871f4e05ec7db82851f46019c12f80f31f823ecc3458eef0f6e1ecc3ce88452526109416993fc838b05ec7db81c50b1e3ebc2c88fa30b1a15cc06581c88ae705ec7db81c50b1a163c7d785911f46091691a950b2a45071626681c51f5e05ec7db85e31d6d07160e282451f4e110c7da84371f6615242b9855117cd15ce21e8fb1086e3ecc066817b1f6e48dca318573082e551470a8bc0848b071421e8fb1012a110c7da81af086e3ecc2a4817b1f6e1a1407a841f019a18dc14582670d4224bc39d94632a8907160bd8fb70f5601fc0e28fa3048a3e9c07f935a848b07147d181f30fa63eac0d6834b123e3ecc213817b1f6e1a1c14586371f661a84498892f251d07160bd8fb70f56071425b8fb5035e09147d5877f1f4e03cc343877d1ddd1dfe25b8fb5048a3eac38a81af086605ec7db87ab038a01ac03f80ff26c63e9481e904d0f3e1e8c07a88390fb23ecc32a868108f215142944245886605ec7db87ab00fe09147d382792ff91df6033817b1f6e1eac03580230f6e1ecc3ce9491042e4d547d881e11f420d8c027803485cf008c7778fab1f5205c497c41dd84c6108c1dd85932fa6204c96b879d27e105ee0bd8fb903ba))) (q (ReplayFast.packedGroup 6 0x3af4079807f2f5a1c7c1de84231f72035c7d2809b050203840368f9d02a622ac0a34153836e07147d540d780fa3e8c0438ebd016e5eb47dc839f0e3e035c7d5828702a607147ce943101323e7c0da8720838b0a1c03f81b11f3e02642e480e082a701f47d180930846021c75e83bd016e098c079814780c64f3a06bc07d1f46079c0498423010e3af41de80b704c603cc03193cf0846021c75e83bd016e01f47d1826301ae08543d192b50e925b8c004944a81af06dc7ce82cd0bc901f605b80f3010e3af4031802300de054c068825f050a09f41418fb91f4a3eac04981471f66109c34480d71f5e0ef42f1807d1f6e3e840f48861038a16342d786550ca21c543028fa91f6a3ec40e4885306ca3eb20e2c0b702a60a147dc81471f66035c7d785e31f6e0a2c7d487010d4617da06bc1471f66054c13e8fa5050a3ee406f80b701e6021c75e80d72df616c47d6839d038a3ec206bc153050a3ee405b81471f661a2414580871d7a3edc35083c7176901f60498063007a092c0f2807d0e921d4497a87bb2a1a4c4c06b8297065618f4422414782a609f47d282851f7202dc07980871d7a08647db8687028e3e8496680d70bf618143db8fb10e9a38e4a3d8fac828f02dc0a982851f7208647db8687010e3af413e8fa504be01bc079802303d2051cb338fad078a51ec13a875104421eec14c823516f509d65da926f073a2ec42c78fae8443021c75e8e391f5a0f145d9414783d202dc0438ebd02a609f47d282851f72097c06f80d100de008c7d88605028e51ec7d6805d006a0d6c1b08faf0c420efc5d9421982a609f47d282851f7202dc10c8faf0b6251141ce83671f62188430282211aaa533c74e8fa8844309d47d2421982a609f47d2809305063eac1428fb904be02dc07980871d7a018c218822104323ec471c835d081a48842fd96e9072e5a2c02e87691f421eb4a86421982a609f47d282851f721814110821905063eac06880b701e60a2c011827706961e9213bc06f03d201742c08d55006a17d41b0835f0dce0ab43654221810e3af47d683b90432054c13e8fa5016e08846aa97b71f4108860438ebd1f5a0ee401f8153050a3ee4218827d1f4a024c1418fab04be02dc07980871d7a5fbc9a3421982a60a147dc843104fa037c068806f016e03cc0438ebd0b1a16bc2d2822104323ec413b8fad007e0d441dc948684ef0a6c9378e3884333ee47d280871d7a0f34302862117660ee47d6821904eb3e841258b568433008c7d481c9857254520a9c06f00fe07247d992cb1f6208640a98fae843307247d9806f00fe10dc070802d0f563edc2d8944482a707247d9806f00fe0f340a98fb508725bdc0708fa50f5608047dc86050f56080430e892c82a707247d980b7010e3af40a983bf04023ee40d7826706aa10a404a80f3010e3af403192db25ae0eb413380f3010e3af403194910e92008c03f858d2aca3e8499983d3300d054e214809503923ecc03780b701e6021c75e82191f6e08047dc826702a61cdc9a3858d007a55947d04153810e3af4011807f0a0e06ec0dc8fab1f3a054c0b187493049086605b80871d7a01fc3d580e108763ee42c7826725ce0a8c7d441c980de02dc14580871d7a01fc0e48fb70f560f1c07082190c2e3ebc2f18fb90ec2111c220822f1f6a3ec416685072fda3b84b7a80050fea1d4c0ee4219810e3af47db83c7016e1a2c224828b04323ebc2de86a1176908662c680871d7a0f1c05b868b0bc63ee422384411f6a3ec43be934a839355cc7d781c90b1a16ac7dc8219010e3af482a81dc8433021c75e87490fd65f320e4d5731f5e02dc14580871d7a01fcab28fa1007a07743a887bb2fba08a43b095d681af0984be840b79f4e02dc7db821901ae3e8c13b85b1098d035e13a8fb31f4e0864038807f05ce035c21384211f723ec413d809d01c1035e7d380b71f6e035ca0a8fb881af3e9c06b81c91f4a09a413a8fb301ea021c75e8063054a024c96d879d12b60b341738fa9043201c4011807f05423ec404e80e104f23eac16990251f390a867d380d703923e9413482751f6603d40438ebd00c60a9404992db0f3a256c3b487ad0ed61f640f382a10c0a09e432b823f06663eaa152c2a51f4d0b9e0e48fa504d2021c75e8fa904ea3ecc07a8fa70432035c03180df083e110c21e84451f6a3ec47dc82a105474cd40dc8f9c85431814049876b0fb21e9a0e4c1c91f4d09d67d380b704e90a6e2068474843302dc10c8275aaa23eda10cd67f1f5e02dc7db807f1f6609d47d2809b26b63e8c14d869704323ee213ac23104ea3ec47d780871d7a3ecc1de967f016e3edc03f82e71f460a8c150935b0c425d3c7dc42e781ae021c75e82691e020a969ff90ec84eb3ebc7d98423010e3af41de80f52cfe035c031827505363e9415282791f5643b4b3d97f4853701fc484936284eb59fc03f809d26b63e8c7d780b71f6e1a5c7dc8fb3043309c40438ebd01ea5eaa0eec3bd2fa9035e05b8fb701ae55447d940d781ae072613a829c81af03d405b8fb7282a3ee406b8fa30b323ebc2c6839d1f62021c75e8fa5038a3eb4b3f9228838b1814224842d007e0f0c84883530fce4adc2b893e681af163403f82772cfe575a05bc0871d7a1eac05b858d01ae3e8c241956f0f723e8401e81c51f5e163c1df8fb900fa11043a48fb10fd6) (q (ReplayFast.packedGroup 6 0x21c75e816b016e001c082814b004a02cc7d780e300f201f40028fad245616344e596ce80ff052c00380cb2f9200247ce80871d7a05ac05b8fa70296001c07180cb00fe4ccc3a887bb029a3e944d689ce829b1d443dd87490ffa02dc7d3814b004a02cc7d7800723ee48242c685b11f723edc3438eef1f564a2439987130bf6193a05bc025000e040c05b8fb282970094166814b1f4602dc0048f9d000e021c75e8fb3020622347d3414b800e021c75e80b71f66040c76982f0816f02cc7d784252e0902ce0048f9d010e108c218842f1f6601b60598fb8804b01b47d18025000e032c03f83491f5101b60048f9d010e3af40b5802500123e7400380e3010e3af40d592a7059a01b404980912f7101b60048f9d000e06ac07180871d7a018c82f4025800e038c0438ebd00c600247ce8fab036e01b496d879d258e00947d182d303a600443e64025804a021c75e80b7007a3e840f48007028f032c11340b7804a00247ce8fab036e021c75e8063000e038c036802300fe601c946407d810e3af401f800701c6021c75e802300fe601c03c406d804a00247ce8fab00da3e8c169890080db4e34012cfab004a02447cf802300fe063a012c2cd00123e740db800701c6021c75e806325b64b1c0048f9d010e3af4011807f267e5fda00ac1e92a29002600380e3010e3af4031802300fe00240818fb3002a1fac0368025300e0f4c7d48fa305d612fc7d58faf035a09bc1de8a4880db001cad18008804b00940368fa280e315242944025af9e002400380871d7a01b47d183cb0dde0092036d2bd002a1fac003800902063ecc07180871d7a0ef42118efb2dea0eac7dc8fb10b1a164c7db93291f4a09a40a587ee804b00543f580070012040c7d980cb010e3af41e5858d139213147d795a32a5d00560038009010e3af400a8fa307961bbc25a9277260e5fcc00ac749000e00240818fb301c6021c75e84bf09763ebc7da83bd084606bc040802502ca09bc7d482ed1f55002695e8fa700e23e8c131807d0e921fac95a8009016e01b410b8015075102de0438105000d002603e87491f4e01c47d18263010e3af41de8fb300da12ec0048fb480fb3e9c0388fa30e42098c21781af004b001c07180871d7a018c101806d1f660ef40124071804601fcb3097cf02c500969e7800303b9002621787eb000e038c0438ebd00c60eb400781af1089001e00380091f5e051c0a94007800e3ecc01280091f5e02dc03e8fa304c6021c75e80f300e23eb401f83c3268e3c5404a858d0fa101c60048faf06b605347d2809b000e3ecc0048faf00e202dc03f817b076654840708fab0502604a0bdc14d1f4a01fc0bd8fab038a1c4ca5a41c5816e01f47d1826301e6021c75e8063004a00247d7843d1f6202543b587d9000e3ecc2228fb90d12037c0a68fa50ca617ec25984bd2da505ee05b807d1f46098c07980871d7a018c0048faf087a3ec42218fb52ab21ecc0038fb3088a3ee43448eee829b001c7d9802500123ebc05b807d1f46098c0438ebd01e6018c03f809303ce4134ab392db0b1a1eb441d874d01ae3eb41ad839d1cf60ecc7d88fb901be1814344928f047e194c196941b1f55035e01f83c32fa9001e01280091f5e01c405b807d1f46098c0438ebd01e6018c03f8437000e08043d580e105023e9404980d725b641343a6858d28f60cd206bc00700123ebc038843700fe08043d580e1050e0712003c0091f5e10dc03880871d7a02dc03e8fa301e601fc00381c52a423e940e4858d24563eb401f814d10021d343ce807901ae4a4a0a6c0091f5e10dc0e4858d07660d3c0bd8fb11f7201fc0388007038a54847d280231dda139c0f28fb5036a05320f2c4c9202d07260bd8fb11f7200247d7843700fe01c400381c52a423e94302807d1f46079c01280b704c6008c81e879b0f464b8c3ff87d9047e1944340847507e60f6427381830299001e0bd8fb1012a00247d78437004a01c405b807d1f46098c079807f03924134003877a839302dc03e8fa304c603cc0bd8fb1012a021c75e8063004a00247d7858d24563eb401f84bf29fa4a32003c025016e01f47d18263010e3af40798063004601fc439821b000e0b34169928d05c23e720e2cfab036e06ec9fe417b80123ebc1ce858d00fa00247d780b702f63eac0128fa304c603cc10e96ca82f700247d78437004a01c405b807d1f4603cc03f95211f4a0e742c6980f097e054e25b8f9d03723ed2012c1471f3a00247d78071016e021c75e807f2e2e3ee40a98fb5084a10ac7d98fb1004a4b2a0a9c0091171051e95e80098012051c7ce814b897606bc7da41478356002206bc2cd004601fc0b2814b300901b62cc81468013054c03680d7085210bc7d880091f69035e06b8fb3016e01f47d1826301e6080c27681478b2608047dc400981ae3ecc21c80871d7a01fc965800907725fec0a3400981ae3ecc05b807d1f46098c0438ebd01e6228c7dc82010502164c7d2903d0f464ad43fa874907520024b71415381ae3ecc05b807d1f46098c0438ebd01e63e740a9858d038a3ee4100817b085e02ca0e2c0b700fa3e8c13180f30389054e05b807d1f46098c07981531f72071621884ec82a73e7406b8fb3016e01f47d180871d7a08042c983bf125226fc96a80b381663ed20a3cfad081a11ca06bc39f016e01f47d18263010e) (ReplayFast.packedGroup 6 0x13e4a7949b5981e32da4d8c65b2f1926b636186c92da514fe29f953892cb1b1c36186c92ad21ccc35385c2929b048c0ca413f866621a209cc139027e00d2420c1a910812516317948c8f5b18c43d6492d8a162592172c5d705c913b60d484ec925706acaa049278bce251248fc3bb12550f7e1ef97949227024cbad4911884e4dd2446c88d0f851e260d98788905310a4414490d87ea6072484c3c72fb11d9608187648797108c96141f18a8a07c217dc2fb0795240602793848faf02743eb48f982065152468c7232c4923362b2975e91830394b9b46a980721aa245cc6ef2e1d22de0cc96f291571baca1f48a3855a540235ec6d10d79227e286920a91371894870488d916e55f2445c6f32c15101e289840690e715849d148638a165082430c5df20690b4616888ae90a710f41ce84b30b7e4914afc47db80b21f6a420c0e72f45205e20888cc900f1fd43a9807890070934ba347fd80ae0d742088396853710d414d47f3837e54823f8c2810c2a092238ac6c1137506ee0dd87152b3d1fbeb0b919e8fd31fa40e781d715a91fa680f8a328fcf144c1bc94de8fab1aec19047d386663f723e8c6d70f9b17443dec6330df107ee11181fa8f731b44a5c47b78a1e0604a5d47ad8a2e430a10ac6d104291e9e095957e8f4b1b347b147a38c5e21c23d0c2ab27b51e6e1c5925e8eff122489293d08efb0e4c1cc805708311dee7418181167d1da63b48e930c8a3a5a3b4c63b0c7e3a4231cce951d3618e474c47658876515a3b0c1e304a6010c94d47378616058a398c6250c663112390d45d0a050976050851b241a097238fc66b28f11c0636786d11b891a3e2b285690485125e1f188b3092e051402d80532b8519ce30f8619050219f232fc09325ed195602d97a0899b13347dd8fbe8ca71574909464f8bda161230bc30706120a0c0f94605a16e05ac79645e58302403a2f1c2ad2cd91726193872c8b771c2c15587a08b5f14ec24794be808b01141be87e90149161e06386c52e3d151e196970d0a8e22722b9d0850d39152e9c9861e8a5354fc6e583751c1d141e211947089db05b4b7c40c18abe031c19895c303d60154060447b8b565c6a227c44f08f62f02266c09f1f7642a412990be898f027c1268fe4892b007c0178144890700bc019944321660e6223dcbcf089e0dcc5d7447580b64fca227c8d1179d111e02b93f2888b1c2c42f4443ac5649b21e9d3bb0e510f2e0e1952687530ca41998d74874f10d41f44365885654b21a4c06304c64a321a3c5cd0b0a54f219ac8710d6615d2195c05329d50bd602980ac85e3125c24a921c85db196c375872685cf0b9c2e785d7175d0b9e5d885dd17e10b962e98bf485c700cc120824705021282170c5db10dd0b4e02280e7033654a40c442b982ee36d2152c02f003a0822151c70b27c10a8632d87268533197ca00427d86f201d213dc38d095d09de359921084eb0ab4187813d059509be0f88bd884031abc3558519297107c610081f126b1096e28d862d10e10886156830f24e907c60f8820084330b9411196412a29080e156971084031b545f241f184060864100866103e2088473686230c6e1ab412d868f10d6215c3048d3b046a31fa12dcc7f0526363211fc41d08320d741f842218442364426c8a4d039a2c5210ac51904290886a1687230aa2188c31b844913821a3210ec81d0df9080610186d71cd639d436b8d3f285a0c9c2688e430d621b34100421984061b5c35886cd043207c43308e6b1cea1344a168e43064e34fc100c2012aee320a10cc5e11755085e28c8ae0842b04aca5c42038cd61b5c5ee42018a322c4a0f8c2f71cdd008e0118ff11fbe092c7f541e5a19e41bc0b48f6483bb1b04364830683a758b430d41c9811e098412692e880df5304b9e8618802b01bc00a41c584d241320dbc63520fd062e31a80a10a36096a0bdc62327c5054e31b96e8829b527c2c3414b846a5d52063c3e30c3d030605580cb01fa497412140b7af26146428a8e508167105499e841a810f1b44afe407f8d8e1afc182407d884a06ec422406d822e481a012ca1d14460cbc1998a248047008c8ab82512229008e129824d2219002e07a943280130b5c33e84410c3d001e208948e800b002c166806d1f4600247ce8005000e008c9438fa130466082011c00b059a01b47d180091f3a021c75e816b000a030400380e31f4e04141338261004a3ee47d28faf040247dcbeb85cd0b1a16ec7d894732ad65ea2005c0091f3a021c75e816b000a001c071802300163e9c082826704ca00947dc8fab1f5e08041df8081295e1d249d48f9e801701b47d1800500123e74003800b1f5601f47d298231f4207a40c5407d80163eac0368fa303e24982005c00702063ecc0368fa300123e740438ebd02d6001406080bd01c609cc9488fb900f21d24005854a80db3ea4036800504c60a7c7d3406d80123e740438ebd02d6001c071806d1f424ccc3a98819000a09a47d2826f1f5609c47dc80c726ce3ecc1318fa701821a0434b8fb71daa0f1c77884611f6a15149e4897d05c6572a036c00504c65412012c00504ca3eac1308fa504ce3ee41318fa32f7e4822002c025010e02dc003810500da3ec40598faf00123e7475e807f1f4600143a48775256a0e742c69801111d01b60048f9d010e10b4215806c800b01fc7d180091f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406c74b478983361e2246ac8d51ff603dc7f648d581d203ac8bb47f783423ffa122c2452be2235c5fa4245981223545db422f887a1fda035c05106b609140a3806b11c24c2c75083b301a6037c11784d509053a869858051048a051c1ad84d5120341141cc48e180a248d41ad805100d6031406696310766088c2db8a54828f01ac02781e9246a051c06280cb2aca238412285b712020d6cb574901809e2402470c06b009e07a491a88e1018a051c06595650b6a0ab452a49018b060822470c06b009e07a491a80cb2aca03140a388e10b4a178c4804a1f943e46141369154943f098413391688427287c007821289ef13dc21f966e84d7152413546078c76181a6f1cff1033643ca6b1c6cf0da2395267ec29314cd320e8ff84ae953f145c1bc934c94ab533cb574a338de22786156932c929b33fc6d683291abd0da61b4969891c71b1452a48e191d24e1246fcc0916b60a4c5d14787884e1a2423046918c5a11443488637212e147c75f47738abe1dbe33686728d7b1c24286977e8ab7144c8e544c988de1a8a240c7050e16358a22ccd7115d607546f1436f916e5a9c03c42d588825b82122d7ff0b6200cc12280cb04510b3e048936a84d7108407a80bf275d07fe6418a33158907969009205202105ee7f7949b02f5061e03280672179051e0a3923482c7146c28b8ade824b46ccb7e913a823f41ec28c851715f9011e7e88004802f41bc7578eb103ca13e487c810b002e0ab4a6581251ff601040cf8047025a1db43b887810eb21e4408f83271dae457c0b1917704f20a7407181a92542076c84d87ed0a26487a0b1c04101d2093422c411f833e042c8c6940922be3b4c185404782ca05b49798f64802f079427c90f920de011c0178031023e0b2c0928ffb02c6005c0e184bb2779005e0b284f921f2067c020810b01223ac48c681b3030e1e1495c87710eb604cc0ff915f0f120c6c135917711c22a7c9439255226e3d940f382cf05aa03943c38017014a156c240836f0a2e1af20ffc4f921f20244aa78ed324b20a048bb913704be46bc074806709921d9a0c3c4f921f246340d99409030e457c519925905021cac265872682c7067c020810b025a1db43c0816322ee553c0ff915f038650248c64163833e042c020812d0ee21d643b6878101d21164052824d07e6457c769925924c20a0489b918d235e019c0d98c87086610b467e91ab234e139cb83404783ca13e487c906f033207940b18165008e019c47188e111be44dc19482fb2319058e0b1942503865d842a8918d19062962023d06f03ca13e487c810b008e0b2c0928ffb0082039c09684590eda1dc43c0876f01b6069c0e19259030e463418d915e8edf07fc8bb824d22be07ac92c9261050246348d781b3190e13262198431235613248cf41ffaa9e457ca0495192319011e83781e509f243e408582bd055e446c023812d0eda1dcc3c0874f03fe3fec95f8f6502ba45dcb43915f281246340e1951883ff41bc0f284f921f2042c88d8047025a1dc43ac80e703fe1166085819f2749079683790cf02123abc7588167035607947fd80410342039c09692a10eda1dc43ba87590f22225405180a52136076c166851303fe11648c6921f1dae09348af41ffa2360b2c9c58251055e45dcb43915e83cb4afc7b2812522360b2ca6582af03ca032c06480fb04820cfc8bb915f231a0d2c0ff41e5824a0b2c15886c70d861b24a6592bf1eca03b40be906f219e059c05580af04f6015c74891950b1207940cc90f928ce06fc773918d0e5200920f2d06f1eca00ec4f281e506ee2782092c055024a02aa22cc1ad021204b4950876d06961dd48bb9461250e44da092d06f01f23d940b6803b01f645dc0718125219e13e487c810b033206a409692a10ee60d2c3a7918d25d60bec89b412581f241bc0848f6502da00ec07d91770192032c02a82bd024a43e40cc812d0ee61d3c22c412582da063c01781250ede1d2497591370412089ca1d82288edf1dd445e40d5a8ce253406a83df2c7901e601d80ed02da01e20f2cf6520de433c0f281090edd1da6049826125b518e63b486389d3b20a49b296f49d2711a4352841901f63a4213ec51706f241cc13e4e918832036420a4e758c6618c45a54e6f8d2e5ba2736c4492d7d39ae31688789ca3147c90d4e4387c651e2718c18114913856367862b0889366e0ca8193032e049401880dd0766133a526c6cf2a6927560e081928a7f1bac1ad853f076520be0ca8125006220ba452ccf92c5a1d72417c6f3129a064c0cb80dd0382586c0df89d5076520b6417882d0f9e22945264d91865213c26c6c2870689361636386c51aaf057c0934d3fa53a2e6a65bcab10a1e342a336c66d28f113c628c818108fe13c4807471583ba0a0c38a4c8394664ce2607d513277928ce5198adb06662a825e7c0e5285d2c4e57785df16592b562d19228959f04aca7a4a55824e22a2526d1512d292926194900e94670cb41948aae87a714ec4ab86eb0e5227241e94a258d8e185a511cd850a321444567423d8bfe08f250ed39d26165cbc20e49d58b7e0c324e7c4690d492726247853b2f1a255c4e484ff088213e479794d4939b3ef46cd43d3837e0f4a3f4c7e91b362c840e68a5493970cb444e49c9891e14ec4ab86eb0e5240ec4e3c1bf28cd27064dd95c4937f14b42a849bb8976) (ReplayFast.packedGroup 6 0x219c348837b052a1cd43b4437187a214341bc847f0262208440d885b104a2c44a8184ee863b06445d9431983222dec380831d1b8908de5d3819112321c0479783191b82345c4c58dc91b9626246e28dcd07a2165c6e386e91ace176c1e8850d1cd65d4479e8f3f104a4bbc1b8837b047208dc31b863d08a617f44aa84f30d76147c2e483208bfb060c0c292b088a7114c14a94ec8b2f372c9648ede8633064448c87011e5e0c6418e85971bb2173e23f83790a2e427a2cbc70103220c6418e83790a2e24642cb8ddb2ea2375a2cbc70103220c6418e89190b2d101643b8f3f101610122cbc3790a2e1c047978e6b10ee2154426880b0b2e235c1e88b11080b1a14202459786f2571c5d943cf8a3e574218ecdeb1ba611fc81689548633145c6908d1d1a32348c692847f0bb6226a0c8c70106320c740c883cf1b7a36c46db8db91aca173c3158db30a1605fc7978877010e1d0428f90970c6e251462643cf8bfa359c2fe8dc506320c740c88dc71b96173c6e0850d1f660f3c0bf87011e5e39ac9778c4f14923ef44368cd50d7618dc2cb8cf88bfb0c6418e8191072617f41bc86571bb237542e784d7109d195e2fe83791f660c6418e81911f1a17f41bc851706320c740c886568bfb3ecc18c831d032205fc3808dd31bda145c7978879010e4c74412851f292e425c17383f52ed5165e1938320879f0c6418e8191079e34520c8c6e12ec615940c881c12a2e1b2a18ecfbf06391656043851f1ec50c76a9e8fb52a7a3ecc4358fb32a7a16542cb83791bb237d418e85fc8b2f0de428b8f2f1f7243146ea45958a2e3eda18cc3190bde1c7c38085970b2a3ecc18c847d0e023cbc7588dc11b9637146e38c4f1ace3ef62e7850d1cc2269c1fa8fba9d633ecc18c847d0e02145c5d783791f823ef46ea90dd1d613f065d787011f7a37621e7cd1d079e345a2cac5951f7f17e4bb4922d0e3d1656a9e85951f6b36cc6df8dbd1b6236dc6dc86d70a1618ac35e4595aa7a3ecc2ca886b9b8237346e386d70a1a1af22f7c6c12cde13dca1145958a2e0c64a9e85ef1f6616541c987011f6e0de487f8f2f10d65df46fa486b9e5e39846ea818115cd16561c98d1d1a2e34646928d1f06f21b5c2ca87e71f6a346cb37866f26b1213e2388dd108a2475a1e7c3791f663464691884f1a3d0c6e39c887d20e90c663808f2f06320f34916831b27ea0fa41b5886b079e36cc6de8db11b6e36e423f850b0c56173c6268d651f7721b4a818f1e90d71b84365866b20725d9c93543cf9f664fd41f4836b10d60f3c6e08dcb1b8a371c2e78c4f0a1a1c04797861b0c6e21b46b343cf9f661c047978517079e374c6ec8dd52bb6490475843cf9f660f3c1bc8fbb1f1b37d40988821109a3e342fe4fbb86f2145c32b43cf9f660f3a435d3f507d200cc30a926124d5213e758831d909e208c098431b863248b418d8db31b7e36f46d88db70bb618ac43586d7063a36e2435c50b0d7b3cbc37c431b863248b418d831d8bf25da218dcf2f0d7a54f47d98f2f0a1a3eec7d9831b06f24c7218dc50d1f6d0c66380831906360c742cbcdb31b7a36c4626862f0a16113c435431d863a3cbc35e87010b2e2ea47dec50d1f660de4435cf2f108f538c09846579e5e39845d845979f660c741e7c70118aa37b46b682e70a1a3cbc4d384511bba217c43589450c6e4d6218dc319063a3cbca9e831b1b6636fc6de8db1189a36e4317850b26010c6e18e83931e5e0c6c35e431d8aca19ac310431b8a1a3ecc3808f2f2a7a17bc7db8fbb0bf61c4c797847f06f245947da90ff23a60f3c2ca831b063a46e4391862123ba154c2b5826d108e598c8e785970cae5ce22cacd251a3e1b5c3f385351a350c662ca83190dc249acab4867104813ee67978e6086331c7c79783191b6636fc6d88c4d1b6e36e436b850b0f990c662ca871f1e5e0c6435ecdd31b8237646ea95db0a2e398218ccfb30e3e17bca9e83930e0214347dc8fb70632345c6278181014243fc8818fd907ea26bc882431988fe0de48dc90ff03021af418c4fb98a1a3ecc1c987011e5e54f42f78fb71f723eee6e693011b8d3ee6286847f06f246e487f8fb90631195e86c865686333cbc6918dff1bea0c6436b8555108d3ee67978e6115cd1af635e8d1e9f6f54f47d98f2f1bde4c046f44fb5a3b6474c27590fe8b2b09fc12096f103ee16527d9c62d0c6237b27d8c0b12b7601541984faf8bee16127d6cdcd2bba37ba7d5c70d0d6641d42e895d49f533e943654fa783aa28ea7d2c01927253e8e1498b489f4314c43924f9f86f2359a7cec56b2e0d054e11881529f1b0b9c5da4f638cd65742797c70b16f53c8628794ba9e3f1c2490c4f15844657b2788c10326b53c3e38585550d9a3fbc37c887f109216ec24d85fc9e170d441be4f078d561ad4abf4f018c565d4a77dc47f04293bbea6694d49ddb108c1d24ee18a5a571276dc3292cea47e2762c7092d911f9e31887e69d7f06bc0ed4ebd8a1e111275bc8cf0d8a52fa758c5550b9e15d2730c6cf1cc13abe28a86f89d4b2edc5fb85d317fd23de47b8f972dbe479a2e3c6c70d861b242e395251e4126b613f89ac923f177c5c248f791ee247c7c642bb87160aea750c69d0d3e3a848424ea387a2498a750c0cb01be11cc8574e978ac607a42c24e89867a5d82470c19b0332001246bce891d16)) (q (ReplayFast.packedGroup 6 0x359c27784050a621b4c36b8fa10e52371c31b83270cd6123cac78dc8880b0064acd85310a8a0fcc27386f710fe1f1c202828719a910161558a49065256140d4810d033a06243c0851c879f021c5bd8075175e18ac79795e70a320f3c29886d30dae3e843948637064e2b9c33595df15d10f3e79795e70a3214c42ed862b0dee22143a083cf15463c3c57395d10c6e39b434643cf8032566c29882878dda3e843948287067a11acb5f4075975e1c0403a8dcb1b6237340b184ee80eb2ebc7978405285601d41e78dbd1bfe14a47d9909f0d5e4f821e7c1f10e0250ac27740759aca35cc1e780751ad5101679784051b7a37fc17b8fb32b4d10165d78701090a18ac04385310e023cbc6df8fad0a2e39844388df710963d8c6fe95c7080a0f34a2f448589de0dee28c851715b901d628b83790fce1ab435790dd00e90c763d68f56846f144437c4087810e2e4426d8a6f039a27da0c1d6910d3d021e11b87011e5e021c6e08d171b8a3734627863315be143c0c1831d1b8d060e287887925de0604ae987c30a3e0c9c3ea8f20810f08dc1bd81831606021c6b48dd103aa2b82043c7011e5e11fc2cb80871ae630dc6b58ac70c664c5c3db887f0a3e1212043c0870c662a2c0ea8c528b2f35b46ee81d515c9165612186a704fe1c9a043c0870a9b35cc0f8caed03aa3792043cf2f03e22b1c0c0808710e2147c40e8485aba641d46b741f188fe3cbc4388891103a210c83a81f1089212145718ae728d615320f8cf2f0e221f840f884858f6e147cae981d51bbd07c6573866121621f0a0c1c37b046e060c38084f12b3a3cbc2ca8597090a376c62881f115c2146437c87cd0b9a22346ea45978c66189462c44859e5e165c0c084848b931594b5d45978a1611fc7978aed151643a484f887f06da41d48788ae7079a574c28f8f1e8b2b374c62a8ae503023cbc24286291bd613c632d9358890b142c23f8879213e20941b684f5079a43c210bc50b042d0dee6928d0506f6105e68d81d515650dee68e8183046e308c68c850b08fe11a41bd8d190a163cbc874887f0c6611fcaa1909f20ea32bc1b68d1f082a574c1b4923e86f734743198d19046e060c3808f2f0cb61214aa18cae86e3060449694c3201d0c66118861a846f2ea411b870106322dec2e6960f06222ed47979735063654ac5d58b9116c60a4c2858329243d0c6e7978dd31ada315466d850b06523c5a18cc23703061c0418c831b1ad22b840ea81cd1ba2138c51c431b9e5e11fc285831b06e235c462d8633082e33841558329123637ec575818109e2292428f87c92ec637d42aa837a882f0c44285847f1e5e21dc3dc884d0252532c57581fd0f6e4124a7c851f1bf65d8c6fa43718c56142c23f8f2f10ee21e4426882525de0dc40c087b7292e147c1e690971e9e18dc19395910642112435c94a50ae90dc6797850b0c5611fc98e8a8b158e0db44d3927b1f750c6e2858f2f1bda35b462a973526350c6668e8d191a463414315850b1e5e4c6c61142599a3a176c69142379752060c380823706360c646e98dd91bb635a46eb82170c56176c79788772a6a1ec43a0836d18a20a4c11a91fb04b23cf4224809f079a105a18cc245176e08dc5d7850b1e5e0c646fd86252cbd0c663808319175d0c6e380831b1a3908de380823706e237646ed821709dd0dc611b83710c5618cc62d4371848a0dc2229cce10bb6338a1e7cd710bb635ca1b8c701046e0c6c1b883cf0b2a37dc33584528b2b142c279cf2f2cbd13be7978fd486333cbc18c44858032128437695a119f21c9419d833d0a3e11ac78f83cd0efa10521e7c3cf176d114e376847f1e5e1c9428f87b715d90f3e285831c86e3142c23f8f2f06e2217c388887f0f9e0f3c2298d730db21bda229cf2f23f208c422197711bed110e36c86f8879f337438f866b079a0f3c78f43718a1611fc797855506e20aac36f921686e33cbc9808ce286373cbc68c8d231a4a0c662858fd4846f374c68e8ded046e37a4b9a8f2f205a165211bcdd31bda37bc2858f2f2a921b5cb9a86f88307060c5d34185846e09fcb7885ef2e75060e5d4818503061c0418c837117550c666e9847f0636574c18c851f243637aa18dcdd308fe145c6f4831b1bd615642218e51212d110e1e886271e5e425218dcd6d0cb6136c9ac8a3d03ae377211bd41d1f3a5b920c2c1830e0208dc6d88db308fe36dc68a8f2f0636574c28f83191b7618940c243198f861984374856506323f3a18dcdbf0a1636dc6dc85d10dae0c6c6dd86250d790c6e7978dbf1b6e11fc6dc831b19a6261c32d85f5052b5b9c14a869c86371b5c2aa82ab06350dee36f8864847317445d842378e023cbc11b8dd31b82376caed86310a2e21c440e881f088508de11c87010a1a2ebc318823706e237241e885571ee208d462743718c623cbc2e74237975e18c4286823903061c0479782371b9a1c443e7831d1b8e574c7e787c324de147c1e6832704623c7c35d831e863b3cbc9558870863348b42f7976c846f08dc5d7429580321bb467c94070e4908e668e8d191a2e08de1bc8631263906462e6888c8307060c5d341858f6e2b720c1cbab0632064448c823716f61c0418e83711b96359c1b8898913160f442868f2f1cd621dc4488f3f1e7a209442a8741108618dc31e8239113e425c0c181850a3e13bc24293591b86) (q (ReplayFast.packedGroup 6 0x21c0a4823d09a252dc44e841710fe21f43e3831d201e5cac0c08d6903aa374211ec075177105265518cc1039a075451084df19b1031e3ce903c810f01d41d4808705c21b640a4926d10fe21f43e387bf08b205942cb950f082e0aac43a97550e8a0b7c16d81b103ce09a422980c70db249b443f8f2f14460a8c874823d11024eca20bc4171a09165e5778d7503aa379a22cc08709ca0526170807509b20522229d4b711121f8444e950f086621fc7978dc515ca35b4ba9834d0bfe093c0e8865e82931b641d48453296e2274a87887f10fa222421987c70f7e1f8422c82ab10ea5d5416e82db01220434134859726220524476459782fe2b1c0c095fb1ad105260e6814915bd11666828ab3039a289a229caef1aea073452142e180ea0ea46728cdb195e2a8c6608cd50daa227428c851f054607543188cd9213a334a0a4c2ab0db2480479581e52b0a031c43f8433035e059c0eb81490f8e1bec41a9694818f0aac9008f2b03ca561443f888908661f1c3f097552d2a4c4413082e0810f01d47978087018e380c6f78dff19c63494367862b15da09646ed837b863a21e46b985151bca073426f8a40863b0ccc90192ef10d2147c807817f11690b860799326818f091406342598302143c2f240c780ea0ea406386d904b2021c37b887f0f8e403c0bf82e1063a40dc28f88b506f62bac0c08dd886f71b343158fdd038a209218ec7c7201e3804577819d1c290b8642584df0b2d031e03a8cdb08a60ea4670862b19ca1b545518f2f11c61be428d80c684b3021c03a8d1d1a460964559862b1a4e32bc79783a908860b8481b851b109e18ec28f8d15091252fc690431bae5257e2063cf811fba21bc31b87a0810f1c0403a8f2f0636021c7018dcd1bde37fc6718d250c561b7419980c70f9e21d4baa817f04622bb428c97770c6e18fc31d8df71bfa15942c386212bba36fc1e681b718b9031e79788a70e221c647be94f10a2e18dc6fb8dfd1c8636fa043c24506361c0442a88a90daa493c43f887d0f8e480c22c808719aa372c19997550c561f4ca7884450462371c6e481630aca031c6d84087a49e21fc3e386d51e5e0c7446b88752eaa05fc118837b15d636f4ba98587010d0dee199886f0c6e493c43e920310fe1b54797862b0fa653c43d2975315ce2ba4721837a88b31f1c7978dc51bda336c57288752eaa5d4c0bf823108b2161c41048d79e5e33847808aa2915301d47978df119ca38046e78aef0db218acb6e485580ea347468b8d231566349c31585190f49071619982ab0daa0794900887f10fa222479581af0f8e1efc3f084332eaa0b6c98880f303891e8666f8cdd1c86334a2f2c87925de21d218dc24500ea0ea43d0821700ea0ea43808f2f11ae21fc3e3885f063618ac42a8d231bb217945754217842e22a456f485599c232bc42a8e1486371c046e28ded063634723d0c7011e5e37346f78dff19c634946ed8aed042e18ac3d048e399ca338442a862b0f49235e37b924f0db23392454c5190a1e37021d4c9a1198226841d48d04914755a4123489f8d9e563244dd44d248921ae11a8f90903718cc62e407580ea226c40d886b1f4e28ba44dc86b13be01d626a807490d729bc40d8867839a073c6b544e989d2404a0c2c2a1030a1c92432c14112ed216e244971c90ab2a8c2878cd6909f2acc2878d18909735b457281cd14790f3e29d83ce904b3cbc41248438526378a412cac72e0235a2410c0870c4637aa40dc4d100e91cb62d095cc8dd31ba4335872c88b33ecc22c8db690173f0c856825121811fce3f983f707ea3fd23f9d19308063fe23f3c99d07ea100c76847db84c244a229cc5390e51096612c8d248fab03ec05740198032320a3e6c01911c51f2600c8a548f6f00643ed4139803204e23d8c0190fe5152e00c854a8407006410142f180320bc2241c0190905086600c82188f5b00644544781803256fa39ac0192ca10a6600c82988e3f006496546e18032545235ec0192ccd1aee00c96288d4f0064a5946678032199a348c0192cf11a3600c88a28d0b0064b4945e38032178a32bc0192c7911ae00c846a8c7b0064b1845fd803242ca2f7c0192475173e00c923c8a53006490e40e18032038201ac0190069147600c91fe89e715aca7f44598c6218ac6de40878c4a18ac6fd407580ea116404344ef8a625c74b018502890b09fc15044598a76574c1e7c6eb138101d65d48bb5079e10145c88075010e1c0422c83270a763d3a22ccf2f1e2e2d221e7c4d700e90a1e1bd81631b6101d65bd80870e022ebc03a83cf1bfe35cc14381f0864329240bf8956850f18ac6e68f2f0a622bb428c8879050e4bbc36986b10e520c9c190819904010a1e00c85311ae618ac4cd8f2f10e221e49778459050e338a22ccf2f055629248fc817f04625c742c3847d1bfa155c43243cf810e14ec5bd83cf010e01d45d7870108b200646b88995090a0a1c670448585ee480443f87c7149247e40bf82312e3a161c23e8dfb0aae16ea1e7c0870a760f3c043870116f62ebc2ed862b090a359c6e184f319aa1bb4392863709de18ac797886d189d13ce797844309df145456f44858c56121436986d70e4a1ca431b832709de14446ef8f63091e563c6f044ef8bb618ac27944858bb618ac79786f9080b144428c8ae2879f021c5d785db0c5601d45bd8701079e) (ReplayFast.packedGroup 6 0x80e5368b7903022e5a097c12f0a3a23cc46e812f04061bb428e88f3090e13443d585cd1d1222ac55996ab0a7e07b41d48583157625541d98ea102be3f14391899487530e442bf83a88a7f173437688f309a2162c2c2899d071614fc363856302be224c4cc8ac7061923ce243855d2cb5229651e88f28ebb35f45a586271889147609787ab114a265c45282030a3a23743d5812f0dea2ba455988ab1d1217342c186c50d8e15842b183b31576535429a875c914b2294101851d11ba04bc37a87ab0b9a162c2c28add02be0bac353805b29952b762e685850ac6266436386c50b1614fca6a853515ba1d763ae84e4914b147409787ab114a2b8c574c57f0bc52b8e10188dd0dda04bc3d585cd0b0615844ca815f0a512296101851d285a04bc37a85cd0b0a1b1c2b188a509c92b762e687ab15663a2448f869d0dda24b47e284e50e4659a23aec5cd13321d74563c7231d412aee3d585cd123e1a94972841c95670cec3348cf884330e2410c4a8b8716160a52fc53b28d929566bf8635188d294e31493e0947b188c3178c9c944f2eec28d8a72934f145c53842038406147446e491b8ac2246a4cbc15f12a9246625f94d291e73a3c3148c9e91bb237437a88d891bb17842ec8bfc9173594c5ae451d825e15743d585cd0bc6411210cc55d07221472101c20309a20862434cdf30c52315a3a2c5cd2d561eac2c186c50d7e1d12143c8dd14f5086609782030f56173410c88f3117204bc2e68203043221a447982870d3a1a944d3855f282d23ce25d909c850f04bc10185cd0f5611a414388b9804215842f196a8850f17340978203043221a4234891911720db4382815b132e1b344d3855f20b6517c14394b72e1a23cc43f946908fe289c0958a7491731eac097815f0b9a160c2c585610a510a1e14389170bb24482434c6f30b9a157443488b909220be43654219825e080c3d585cd0432294c352869d14aa4f0c52f949f147a255252fca53214a235c2998eee94ab507ca0b4a5388d2119ca66854f29aa0ecc91594bc84331bcc3d585cd24be41b42ae8a2110d222e41d784910432133c15696a329a521a683685cd14a61a94972884f24be0174379855d10d21eac4d3868529163a4a529c5cd0aba288437988690f5611a423794cd134e03841d7888a947b157cb1341d3aaea074a32ec65d1a59289e3e2885f094a51a2510c6f10cca08942e148f3a96e5c3443f88f328d12706b9681cd03aa294a4d3c58327f61612101c7010405120e0df8d8c840704bc10184830b9a442488549958d8e26524cec7ab0b9a162c2c283910d4d2666b169086932f27dc2ec8a02932b158c186962d2ade1a7a4aac5290ac2178a496c7ab0b9a17f62c583870bf9120e24186f5025e1eac2e684e52d560e2c15d85831237158c2cb4139ad560e2c15d85830ac604e2241c4d504065a6c10187ab025e246c1c3838f0c7a17342419268923f11b423280e0923704bc2e6858b04065a6a48cd68f1771080e09787ab040523b62ae85e291c74994b0c45398dda0cf429c48d7a13211a48258e92852b1eac2e6865b052904be0978238915300cc0108208913b146c7044893890e133a440c03304812186aba856d0c3508e6430823910c22eba30ed6f10c3921a633183b10b8114f6247853d2c35150e06480cd0a85215625386ca909f196434e451d8a3a1aea0b8c30502e20c3240dc27f0d1d1f4e9378ed32041165e0a18596888f105422384188f43247c5bd412f825e1c6e268870189aa3f322dac4d11f9908f62db8a36825f188411e851f0e0218dc330812f0b7908f611e87ab055a1c0438d82230b6a1f243d0815b061e04f413a804f02f91e8637a84e48e37188431b82ad2ba616f437a85cd2a1e0c9cbbd87d30f411c062e68621210e08f437a822109c916f65dc85df17f108f631095e5047a0ab42de8537097612c4a8d8665055a1bc41a2830c8b7b0ab4310823d0cb21bc438085bd0b6a572c38d84cf09224ec440d84690efa43c240dc2ad0e0208f42da84d92b96188432c95e51c52206a38dc2ad096a546a380c2ad0c4208f4af28d3f0de21c6c18684d90c6e0c9ca878701039a2c4a38dc5cd09b2188411e86592bca12fcb50909d0d9a5784a2f8e7f1c521c6a412c9cf01f60f7211ec6210b9a08f42a7869c903739fc366871b904a1c6a11ec2ad0b9a1884378881b044a08f42e68161109e119c8a9484f8f560384425c46f0aa108f6410823c9037173415686f10b8a12fc186881b10951c6e93694b70e021c6c1008b1290971eac42592ad11261542425c5cd0d3e188240dc5cd10361882412c6cd10fe20744128bbb17a220d655d8ec51601209648b885e90431b142db84ce903709e434f47d38d8a1314b5047a1a8a6588a3a2c7b7095d1c6e6e785df1cad1c0652f85df1485071e0e380e0840304ac10046fb822e065232fc70b21d1188637a824484bb18d412e4597827600d222cc6c50b85114e11196a0882f0cb4a8744058e0a562a1d4c63d0f910dee769977085c3404488095ea85bf12443c042db822e05120a4c40502922b7a151cf2f21d22d2211eca3720ad07c60438d7303e2021c6f7881b00ea380c6b98d250d9e338c4cb89991e5e2bb412c823d1bb60dec6e6423d8a32151436783330dba096490f97770e36072c0e88267086654da0a4c4050a2a370a043c0750752)))) (q (q (ReplayFast.packedGroup 6 0x136418f417b846a05ea18fc6d91599064606186d90296135426c84e91446126c38386f70df221fc31487c718420aac18f8927079e064218fc629184228b4625886f0bfe0c7a274c707187618a4566449b829613544d187310e0e1b6406186f70df221fc43e87c715ba13a428c849b05562ac2245c51909152b3651186f88e7b18a4b2f4191818618a40c8873d187920d63138834956f0dd47cf46ff8a36143456646018c521bfc55b84428b771b6436687df0c0216ea5bdc6271849122e2858acc880f0e2c48d848b080e12ba4d1c0c30db2268c511870716f5268e36c814b02821c1c06189a316f71cc437c49a3a4fe53741b689a316f520963838c5c8b9f20942e745fd8a7e14a42fe44e981861b6437b84e910fd284631486271421052e0a58a05029630fc0a58b9e987f073453e4b6796ae3b6c5c4414b8296030c37e887f0e0e2d0c3148a5f09a22d9cba98a6894bf2dac6608a68924b073c61f485b8aba2492192ca6d2ea62e52101ca6b1f962df20e2cba1039a29fa0a5c14b040607340e2420381861b6437b887f0f8e299c37f8a6a8297030c36c86f7199229b443f87c713ea2d1c314814b14be2e520a5cb790556052c11a8325174a05fc42d820299931b6437b887f0e0e1b345368b9918ba2d1a571c3890cad07164f981c513dd2b765688d0f15c62b74155831f064a369c193817f0302363cb8e85310d821ca2660c5152cbd2b1e196905094bf04ac28c8f072ea5238e471814490d718a43118c468cbf4d64563843b2d8d13a642b87c7187621ac68482350cbe404c27483cd14bd32be6da8c9d87723da2641c0751b9d31763149316923753244d2891a94a334ac6174a31ab0e3284a64891b923634ca4f2c9e514a228c46cb48218d7e208262dc2391d491e1e07b87869007039440142778d5609da038c42500e1316621f9826963b03d458e450781da141a62bc5691e2931560df819298a711a420e453f8ac214fa628c6cd1ac5122e24595bc90a70d8c42949338e0e528219ac6cf06690d26031928c839303a40e440ef81de0d220dbc51b036d06ce0d989328d1b1b1434642778e1a09da263c28b098d313e07997f8801706bc0054071835e01c258ec1af2eb9273615692688fd31fa431289e514a228c44e649e595a227940eb8b1c989b46648d183b523593116061965f1e0e3912621d1c11eee0ee48dc4c038dde1b1c6018656986f030c67d8e072cbd1ad635a965e87374ddc02d839a98471b2c9bb84ab2d8526d64da86331459304e197918e955f33ac28d8aae8e732b6c28d8d8089371b342ab89a309361ce22b3c56729fd300e1d785ca9613393c28a8b0897f707f416392710af12f0e562850f1a8d2c9673885090a1e2c925ddc50f0df12dee56885151b2d28ae44487e1110a1d0414995b112891e9e1968f8089d30aac37f8235064a13a46c146b581861c2c35586b50e0e2b0469b87a714552be65bd8b150a1a2be25bdc50f0a36386a3d0d3190f42146c71242018d9a0804b8c4b738a1e33c256bcaad166e2a6456b86ff15852c5e5a6829317292c4e1428e97044d2c2e71e851b167d21ae4358d8a960b143c7024abb95762c2428b8af89577146428d8e0c932f265c55d4afb825e2dca563d42d29524d6255dce0f0a362c2a33dc43b0cf52a8e2a093b692b325646644a538e161c1c5c4489d9c2e38242868e409127224c44e8b04947b29c43138a7c88b3171482984ff0d821162513c9a7161e145c57f49a78a32146c709497f9aee146428b8ac88ab7156c5df851514e1224e28c851715ed21ae4358c3a837710cc0dd486b9a12052c6c447318e6242e46d0486980b200d2332c6650b8920368fa92de8f434c64590478b8f16339c28d8aa68f17146428b8aa48cd3289c28c89a6891b35ec28d8ad085772f1428d8a7c82931e847f48bcc8187030c0a488dc834b0aac4354149891a29bc5a48149174e146c55d8bb316223cbc36687110f9e2e4437f8b7a8293030c2e6814911ae426433489cf08d20a7484e96bf1049052609780c3091a069415d878b0dae05247978b4914a62eca3c5c1491e5e337443495428e8b29ec28d8bc2857717341c582bb0b1604ec3a2448d8bb2030c0978bfb16de2d545c381c5173906960618238832336a43148c428187030c268819081872b1c44986f50b9a064409781f1018628f479786cd12fe22443c5880d2a8625fc66f8c1319c22a8c66981a519b1101e2468528834b02847978451080e3cc41e683d106da335ca6e84890a0a04a40bf81a4912704bc4498afa96232c44626862718b12c4631486351b752bee563812f010f1bd4043477b8ef62bec2868b168ef7146c2878e1c89c31dec6b0435786ae13847bd83c11f112baeb218f65077e467a574c51b0a1e33a2571cc411b4208d46874add988236840a58d0e832306445638ba8832306445638a3d1e5e04bc5b18a6f0db25c62563c191025e17845d08b5916e6300c0e28b8a947b28f46fd862918b52aee0978b62947b188c3178c58932f146428b8afa832304bc0c88893a0da081492f805d0f56157437788930d96124c37049958d6a12723d0c5190a2229da2dec90f0e31071611a87de83231bd412281c50f5606420e2c5bd0b1a34fc09786f5010e177c3d081c516d9224e3d585cd0e47171c1d786568a7f0e1c2c1451d867a5f0a1d4d6190289) (q (ReplayFast.packedGroup 6 0x29962858b1a8f17289c3c5897e93db12b441a44cd899a05a4761484393d6299451a88431435137626e89ec994f329c0ff4cb7946e0d5a653c50f194e36545e1832919e5329e653832f066632da653d32319890dc66af8b3d19fe299473383711d01297652e8b2b039a3692642d6ff19612d9e6428ca70c5632620b3cb6702ce3bca63ccf7702da41e257bc63515ed310e63c8c4299235a3434f4ae5873a18740198cde95c74f0491b8ae292f72b7c4bd8ae498f331e47b683bf236931e61e283b71edd2b8e23786a494b718cc3158c909433296c63c8a1887230e44571466d8aca19b492c861e863b0c7443e4cb199620ccc1978d06996332c41968cc299cf354411a8c98953318ac3198a9899cb09348ac4105820a038266ed1c723860efc7bc4b3399ba396c72c458f8b22163c89f456b8ad60b8e1718b3299c7352c6cf832919e9338606580cd0cf9337e2b5869099bb39a472f8e6498bf1c143848cf2924f249c318863318bd31d67bb91c5077a47021bbccdd06ee3952493cc750c6a382224dc9271c92143c586448b8916126a30cc61f050218621bbc37306ee38b266ec37506ee3842228d1f308a1336e0e781cd1b391e2e197878a9993195c1718cc8992f1b3c823461d876639ec1ce80df0c391a46b1f861880df1a44b1f806e806300c464b4cd98b56186a66bc6eb0cde555a669c7090e16351263cc62f0c56285464681cf1529296e63c8a5a9433286454c81cf192133263638b330cad3306384870b1a793296384870b1a85325e1f38efe992b06e487d48ff91fe146428589e298d75e943e44b3387c2187a530cb3314c2397477d8e7898cb31ac317862d0c563192635cc6b192e18d47154c6b8c6218cc6354c8f967a29940e78e86990b18bc3198e8c94b718bc3198a5a98f318bc3198b29039e3a12639cbcd0a422f2a630d40516ad3176a068fa4987f16042fa4c3d985e0d5a2e3c3af0b8d1eb637787ad0b9509a6138826922dd28e651c8a430a4228ea61dc4b90d9530be25696c4984b288c6024bf38b4628da5b8ca0917aa04ac5404b6782da05ac80e4acd96ce2b341dc83c323792d9e8db8f6d077a46d256ecadd1e192d5e2b282de96771f2cb1083b9164f3f4c813800485bf3f1c16f803496430e7473d94c0962b2d245748635174d092e7948f5904963d1a584c415073a0d5a582c031073111466ff8dbf08a237920b3c1671e190c6e32c831b24dd172632c85c895d7158c2c44ae9974e2edc53796ff17712b7687183c321b52b5e28d90e8959b3dbc1da8f72959723249374ac9ae5211ecb74499393263cb2560cac10b22164c8d24ac1a266163c89e49a3a4de5ba42fa4993a2660ef489b425d8da209724c6c0090c350a061408240928f251c4f7498780b60ea24b3c05b0731251e5a98b5714ce268c5a648e79326261c4b3894711ce23c44c64ab584d209c47a44aaba20e3f841289128954b45d48b983b91e9529f601880210289297e2388a7d0bf923de07681de86af0d5c47b47a18f42297c1e383c11ebd297e7b483c3233121ae5758a5e8fdf1fbc43591131ec929f606280d308f1297e7b491ad077a468a511cbc707a22f8a4d1c51902560ddc8398efc924f14642858b1890ef113471d486bac0a0ed47af484d81be4bb241ac05b0caa00c40a247a1a35a3d941e291948e631b4443b884d06ee15d435b909e8dff43c491f909c8c9320d45828af08c032c3c2878e4a8bff2a3c28d8c5e8b7716ec28d850d152116ee546850f18c114c6298851b0a1a2ae2298cd290a1e2ad2288c6ff1af2143c56444ef8a721bb42988fa10e4211041f584ef0062063a274ca750a1629ca24dcacb0a1e360a222ca770a1e2f620a5d5110f5a1aea089c6ed0e51031e0638b71029613640894407815600740c7433595d22a942868aa885c32aac2878cec8227030c06381130e1e1c1c52f4113818e030c383965f0c522d0a063c0c709b2052a063c0c70226052c17087a103222c24288851916410b8608986d901860cd437b887f11121f1c3f0849b08860b746a48c8f06520b848fc42dd83aa29f20c8c9a50282101a063c1130db2052c06186cd066a1bdc43f88890f8e1f840638191164e325416e8d4d065247e422282e1849e0d3216ec51909be394a0c8c113018e1b6419a80c30dee22243f0887f0f8e052c17084e905ba137c55d8bd10a1614640c88b15158214c4194834d0526427456b42e18db2030c37b88890fc221f4901887f0f8e18cc714880d261230bc2348a4905c2060465296bf190913a608980c30936110a16eca970a32137c63c40c7866a044c5f986d901861bdc44487e110fa1efc43f87c70b7613a497884e70bfe0aac1948a4923f25b6c16e81a9033a043454b81891db61e1485a80c68bff2b0428a8d488b7718cc40681d5191d13a636c80c30dee22243f0887f0f8e2d9cabc449b8e162e2219ac113173d08de37b887f103a212419a41918db2044c06186f711121f8443e87bf240621fc3e3814b02ca2b0459d81ff055629248fc83431db24c4416e826101e61922089c1910186052c26a84d9093613a40b28b510db21bdc43e87bf10fe1c1c11b81d502262a1a274ca8f03aa31ca24dc6d90dee21fc3e387070c01044e3e38329149206a43e386d9055629242dd82dd022611fc98f431fa57e3cb20c8c7070296030c26a819110d6) (ReplayFast.packedGroup 6 0x1c9a312c8f112a2597a2cac0d30cf1155e52783d11489150605b86ed14ad126e5408bc701422d6a242ce2d1ce60f44745447f826e04f401a43af980a2d6cb238bd486e330142ab8bf70c4a325a153cbd516b62a045e38c2517ee02841bc900284bb2f8c384825c84ff29cc4fd81cd172909e60f69450834b015415340b7816e069426a84d914a502de05b86eb122e0bb413c827f24dd06961e980b7034a574c2a0851f0f860dc419f827f24de031c66f41a586e202dc13c81a518e2294a0d2c27906e2031c63681a484f302dc375891705da196c13c827f2dd20dee2fa96e686e31bac05b84d1090a0dc406382f785ee2fb21b8c6eb122e0bb432d827913461a7a190d5690b290bde6828a80834b2cc45ff8b75171a30145ea8be3184a2d6c36f85590da211fc0d240b785ee02dc1d7837b018e2cf46d681d51d0e13444a68c0f09b20dc205bc6e917461ba41d782f706f6327c598849b171a1c0462880b70e221f3c5ba83211a0d1c0626a8b2313d5126ea1684d1181e13641938c5109362ca21bdc5650cd60decbbc43af875e1ba467184d116650ebe17b855d0dd619ac1bd96e929820ebc2e546e985ee1bac06385650cd60dec2e597792dd253041d7c701075e09fc551833e875f0ebc3358e770aca1bac37484c320761cd41038c768e030ebc335970885ef1c0417b8ce28e030bdc3808ba116a32fac0ea8a7e8e030f3c5a8870109d12d4617b8a870c5e2d4438586cd10e220745c388dd08852e1e7f78b6e8e030bdc3804abf8abe5e3c55f8cae96a35e445c38b810baa1c2465c4a87968e21b653381d516a10bde17b8c0909a2303c5ea86d1093650b41938cd316b63c5c5d142f790da0bdc60784d117a62f8453f8f95141b1364503486d941a21b438586cd0a6a4d6431b8c0f09a213a446e95930aa128363178c0f09a22d345a78b5514ce136436b8f9513dd21b65c584d1181e34c49ac8637141a21b43848b8090db1b345c38b4516f217544364a0d981e13443178c2d1852309c54386d71f2a13645064d0796ea341c5404d099a122c642868afc9a13146c2878e1e9a0f2e8c7188be28f9b1b1c3e64bf18c5e18ac5a94b839572597a599c0c719462cc45ad8bd515022e8c28c8b32846b0a7c5ad8c05171a2a0446f8be3046a06048754825968a2e0c5c4882514d5155e2ab855917e134160ea8a3499ff5e3c1c8833099e7008c47e425d97aa2f1c46f8b5b04ba2a02274c4e90a1e14645e54cdf99be2e8a3eac7d5135e1a8a529c0c714a630145d18b5b016e18a45994ce7a4b241f41204ce397da2e8c0ea8a8099bf2f8c5ea8a8116ea36445c64b33980a2f545ba8b8d046a1b445994cdb988249fc37c4cc1865229241a6819d19f932de2e6941f018532be2fb941e981f50b4afd81bf181d17762ee873094531c243858a28994b123c81d4c9f9e7218947ad451d8dda147264cd3b1088d323e63d8731193129866288b6719a6126c6478a5d14c23b744384c7da34646646578c4c98ef1b1c32b838f0b11121652b8485122d31c629a909c98df007c0554c4786ae01d2618c3771f59245e32d891705412cde6738e8a92eb1c243858d0a91e3274447d897512be26a447889bc96673b2443c4957996e01d2459c48f0a76255c45994c7037e5784a4a4b318e161c1c6ad4b2fa082154252bd215252a1c9a4f5ca5703aa27aa594cf1714352c6e010801f0ce219bc12083e90c3d2b1e0c981bf03821ca250dcb1b14352b166018c60922f502c3924649a046014c99e80ab082a033480542878c921b5c14346498d9a1be437b8abb122e21fc40e8648957f0e449eb4a65808e40ba059c143027602ca264c0ab01f61322357c6cd11221be441186af0dae2992546d79d00fd227619685108a9731bc66d42e39f4a0b8c01a43e7806a0f9c2a543df8c662a321c2c3df0ade572a059c0b30ade00d436584ab2d71075e0eb8c4681670e144b780b28f4f28ac3d3920f113928aeabd8cc12cbd1e9e890850b0a2e386220bc87d2406105c43e9203110a1d0463885190f4e2afa359ca2b0df9167e37b86f9110a1acc3858f0710a2167c69a47a78f4e584419682a9050e2cbc661886e957f30c463b8ac5157e18fc4a24ac38c5618cc64f4a8f94b6338c54781d516512a3e31781d515292996581849f160e361c0ea8e4c8c03122c5478e4719be180428c8a64882f105c28c8b3f166e2b0c5638b30882f39a459984171a7131c6599894518e2309a63bcd090a322ac2638cc772c2231f2618ca870a32309a5b9c6fd0d9a28ae5b9848b151e28ac7234a8f951e14642878c7096e7207443887090e1632946858a2b18512ab65b98aac985730ac3158633186133c65248cf123f130ae615862f1a9d2ae638587091a162ae40ea8d3a99c73a143178c8c99731be422186d71971061632d86eb1362061254cc6f50bbe07c2547ca8f0a162a4252dca9903aa296a623c1cd15253106620862f0c66368a620cc470c563102591c1d7039a2c8a663c28b25c132d66718cb5198d318e318863318c533c6118817f0b0d256631a8c408fa325645168ca70fa11326b1a84c899b738bc31a8c9a95b318c43198c38946b28d466d8ad899db37f46df83d11bb533a61498945262257ac31f8cb899bf1c14317829310be4c446984cc38a3e18dc75b4ca98dee21fc37c90e90c5632a258dc1cd1535))) (q (ReplayFast.packedGroup 6 0x17dc74b418583ea1a9c0688228822725b448340b3816e02cc08981852bca0ab40c185a5032757342724185816e272405b80b30226084412e8ed32ee206140c986fb0469064e05980b70422061412e8192830b02dc14f81131da608440598223055a159cae6859704f616940c2425d8dda0ab42ae885b0752261c125c2070b110846125821109c9092e125821104b9092e10880b7022602cc156943b0496051c34684e50f564d64a1685ab05f6059c462424b8e5216ac8224211816e02cc0898223090e09ec48b4113822602dc05986ed04225794ae9866104961b142ae93d100b2017415b84e4846b2c0c98486b504690846059811304f602dc1e9829504224c2437682a5032a59f43594295816e044c059855d055a0b0cb1c90a084f702dc37682ad10b6121c9e8814304f509760598193016d044e2da80b302265794272424bacb6130c8194113816e02cc2da811303261392108c5650cd65de20c9c6ed07a62b1c9ac866b242a4c2435941858f5627aa089c0b7055a02cc42d855d0dda294c05980b7055a216c27280b7055a02cca1d855d0b1241142e686ed091e124c0ca885b20da159c9ac866b242a07ec089838f0422561c5b98234822702dc15680b32876123c9ac866b208a216c2498195242a1734836823519421bb45b940b3816e1bb40598185022607f40f49565250658b406880db156650b4a4a853b0326092ca9e865e84970ab44aa85e302be4d0c6c24113816e061405986ed04962acc114849524ee532c17484b10225092e12e8185016655d414f85f12a7a092c094849504525994b1680cb285a5254945853b00462c0c50c837115721aba12ec0b7030a02cc5518ab304521254a6582e9285a13920c2c0b3016e1bb415695cd090e07d438086e88167061416480b309ca02dc12e8e89156622ac0c286ed01660a5419088e30036038402d804d092a29f42b782ad08de255c2fa8321830a02cc14a80b704ba22ac5598e890dda0ab419083d31f920ab4162830902be051400d805b123e1052190c0b304ba139419d80b68543284450240b3854202dc376829504ba121c19088ab055a2acc7448185058a0c240599691053a5ff408184ad097e17d462340b3816e2acc74486ed055a0c9c05985f50056247c3524327aeca134462d85f500462a1a150c0b7052a0f3c67d8185028604ec15695cd04ba246c353899d12a223ac4784295816e09740c286ed055a13ccac482a1052a196c4d8832726b209e4514837b051631443338b03041a25d44f286250c66597a13cc2ad2b9a15b42cb425d830a0b2405b8185055a097413c953d261216d453e8495048e15bcae586fb19f6253213cc18504ba29cc05b82ad2b9a0f3c268813b0286246c353887327ca17dc4738a5f1879097605b8185055a13cc12e85f104f20cf41c295cb092e22ca1c2d53d0cdd0dc650d8c48867b1254a9e85f1053e14e49ac942d0a6a335ca63867124c24f944b38075076657ec1ab8fc5028a006c029846b0046113c3754279855a13ccae684d10276050c2b68fa5248631749f280750766031423b8c3c84bb02dc3768abf1451084601a888d0f91061605b825d15660cf492c81fd1d1216d437682ad0a820a94454818f0e4e0c9c2ca818504f2123c108812f19c5084667d8b0306e233ec5818384830b314405b8185052a161cb72837b0aa60a2c108866794ba28d46698b031366286a108c20d13ca0844312ca0f0b5f24945444595816e1bb415693590cb609e425a82c3061115062da84e5016e272419e825d26b2196c05b85b50b2a33ec3d5959d11ea18921c2c7e92cbd0cf619e80b707a609742da86ed055a0e14272935908d2196c64c43858b6a0cf405b83d3299609745598e89055a06142a0872705d60e146718e29186d0e169ac8c5b0bea268cb638167135e11bc34c86670046231a19ec25d0b6a0cf463884e4867b16d427280b704ba16d419dce890dda14d442585350cce006c59796a884bb092c0fe85b5016e0ab419d88a90be254f412e833d0cbe572c2d781ef0709197e50c8a61160628aa19ec53926b2197c33892f300ea4324ad0846b16110976125833b054a07f42da80b7055a0974ae5853b0e4e5e3419e95e1031e5e6212ecc652a7a1e9c12e433b84960cec05b4595855a255444685e286771bb415682c3060a0c2419d84bb02be58e439289550abe1652125caa32a7a0f4c2da824b0cdf2c0c50c8b1a8497210c551953d0be202dc1e9829f0b6a1bb4156853926b2197c338866f00ea287427995a1076611ac2238b091ffa092a421caa318ca54f41e985b510862c0c58dcb8319c5210e5518c652a7a17c405b86ed07a62b1ca65829f0b6a0ab49ac942d0a6a197c175839309e61874a6a86c5163602c40448669089e3aec4214aa38b6a3ebc2af8a738cbe1392446c6ed1b0a057c0c9833d061915ce2b9869e84f709ecad641838cc2060c4464a578a9e1a8a359cc51046a030c3594a53930e1622514c55f130e0cc2478d65f11e127ae04b8cf28d6b030c35a484382ce597c42149a3ae5e50dc352494d89d2597c11a4917816e0ab438087288f8717d434f4729816e532c1748cf88e4f1bb418684bb0e511c06a8d962c84970db4b7386eb0046092c9d0908d02da28a45008a0913fa276c503850f2bcd1bae5a98b5914ce2d3c5aa8b5b1f56143c73046e9acca) (q (ReplayFast.packedGroup 6 0xace06f9278854f088c18642a18d8a289213fc4b10aa107ee15981fa848f1bc494a8733048e485445181f724e61314bbd424f8d9a1b54ac5421f843e2632108c7a50416597a106c883179d080e1f188cf0ce6338421d8e908287265442f406f8dea02c410682ad00de1bc42ae8143061e25dc2c4943b26ee05ec23f979d02de28ca0bdc22303f642846d581572969050e037906d0dea40641b6806f20da050c10682ad04f638fc37e887f11121f143f0827f093a1c3c28c817b14d629b453f8cfd2621077605796350fa905ee37a80b117ae2a0c5c78203141501be10686f5016201bc2c4817b0ac61584187897704ea04dc23f8185151905ee13d8143041a01bc19882a70b12158492781dd10fe21f490182a102f61e940a484e908d226fa0bdc21102f61b3432496b50a7a531c127417bad6a05ec37f8fcc82f71bd4366853d02f6063c127d4f32bf6147c154882482f73f14296845680df01bc1b6820d028609ec153817b12ee04a437a80b11aba1b34927887f0f8a093c42f84d90291093e38784a5169a18a45e8417b84f6050c106806f054e05ec15086f5057602c415386d51aba093c37c42bb855a02c40a484e911ae15ecae5424f8dea02c4153836d055a093cae5857b11ae1392127c2110e1e493c43f87c50d9a093c196827f02622f7c5ee956d169d0a8633482a0854f1bd40588d5d17ae2d745418c07180218a428c930082f701bc0a1817b04f6077637a80b11aba1b34927887f10fa480c0ee885f09d2105c19241dda3fa084445296110c462e220bdc6f501622d745c78c07180205ec605406f86da083437a814304f6157ca4f85f7054e527c2af836d0286083437a80b104f601bc15d8323061e25dcb19924f065221f40a484e924061544a6896a302de0772194c1290dea02c4927887f10fa1f1490184a5172a2dfc66582a910de147c31b8551119e31ca191c20d0daa1c142af814304f60c8c37c814929c213a2191c70f249e21fc3e2965b08fa127413f42bb881a1a54a6042a7855a1bd40588bd71802573c43f87c50262572c5f2406f841a157c37a80b1028609ec334944324b601bc13a82bb0f4a0d1c15342bb8dea02c45eb8a83171e282c45c82038e1608020a1c2030dea083419496d7028604ec1988865123602c404485890ac2158c353887324860314bce959711ca239c48384d108e60cb4566420384060834156833c84070ca413d924f10fa480c101820d0712219448d832305760a8615087a485771d1415d87170c8a554c849851f29620cea150c211147a07341504323865209ec927887d240621fc42b891b0dea02c414f8a310bee0b5c3d287450576156432295530c12449c9c1918684071bd4a4f85f7041a246ca4f8865065209ec37a80b106460d1c3d282031726146c53642038e0a0cb4101433b913a14c2191d24f10fe1f1c43790370c6e147cb748231067622d40bf832316f229ac0e689f28677530419d86a32cfe34b21a3d3710c6a2df41968b92867b1bc42ae88548653246c13d832886771a5491094c086531bd40588a83171e2f2445c870b1f95083637a825d018e0cc41b6855f123609ec106924f10fe21f43e387c524061b54063890f0b7a18dc30d88cf0462093cbaa8323067629a2127cb7f02622e02106c27b0dea097448d86f501622e945ae8a8316ee2e3c5eb85190db21c2c19486f9041a093c3ef433b83022da2190d78f018d097612e8320864f18cc5a5432181620c84193866909a2156a193d70d056f39d415b43218a962fe45418bc916ee2e3c28d86d90e162a6437c42fb94a234ac5bd427b8b9a527c061425d84ba02c413d82fa854f527c2e682a685f7031ca4f85cd05f60a9e43790370c6e147cb74833120fa339c059925b01b6123c153427b818e0cc426a8cff185e09ea17dca2d03fe32c431a8c8484bb02c412e8a27018e527c2e68b8f0e162ddc45c844284bb135412e42ddad0e39ba168c6690f490ade5a9863517810a9e0c78500852b06e4168427b862e0b2a12ec0b114162a0c0e68ba4846b2a0c2878be484171c2c5c741f58cb2159434f899f210a213a0c1c5db181502ceb7494c10482037c69640b1816e02cc10580b10442574c0c185a50962596a058c0b3016e082c455815b04420c3c26a8ab3055a147437689cd2d3655d4aeb861703ea25dc24796e51f92136411a80b108da111a058c0b701660c3c10584d5044222ac4e6969b055a056c376861712ee55d40fa96e5091e3f2426c82350252007c058839b1c520a9c5818cfb01861aba11ac48f160633ec094847d005e41f4575892d06da0ebc5818cfb0d5e0844436862905ba2fa2108cb470c522e7a105c0b3041602dc110815b04460c3c1088235028e082409e817c846b082c0598211016e0ab42b38221044625dc23f80c5026e09d492184d902ee195403a85f908f208f41ab4211816e0ab410580b304423b4cbb8815b09b20c3c26a943b042211f424781470d1a33ec581958702fa04a43dc88ef12f207544d542118aba088411182ad0ace1354376897704ea161423f85ab0b124d64a069446841702dc37682ad01660c3c0ad8617091e13544e6969b09b22c0c11081f5068e25dc09482110be20a7c00f9575041605dc51b84b100ea11d439283570c6e4cf4011823516ce334c6474235960608d435786ab0b3d08d65478c408423) (ReplayFast.packedGroup 6 0x1bdc43e9203018e0d0437c8ca707f2105c8bd850f29f6364a170c0c729c2058a157c2af0ae22a62157c3890d02031c0b182e124de08c4b9482af088a08c406385650b1a1bd405b8343066a2c9437b887f0f8e12348fc8c352cd643a2246cc5f21d2307a1a1c0c70bf61c14927887f10fa222490187e1068657ac0ce8ed92022099c21981af0ca203cc3ec846d1282250c3b5446d863a43a21a1c705056e43a41a14445a4fe1bd405b84451b2a312c19a87090f79111693f924f0f4a21fc31987c706865d5461042afa4de3f3c2b28659280a11a4b198241003e00bc15788530f590b861c486f5016e4fdc37b887f08da0b8437a80b7164a59ac8748b5c85c30e2423684450dea02dc9fb86f710fe0b8444487e110fa480c2b885f50d02031c2fd81630e0a0cbc76c90112bd610cc0d7863704ce0a2c07984a12cb208ac24689291382194426a87d916061dac8748952891b1bd405b834108ef47042cc91408457218411542e18dea02dc1708b4688db15c437a85f5071202dc0b180c708d242644e78e93010e0d04572966b255a1f5c3e88c7487131bd405b80c702c60f8c7e793f708da11dc23680c702c60f8c37a8fcf016e4fdc37b887d24062d1c1c48b5c88ef0f8c2b886f51f9e17d4749863305c211dc2468c010e0a3abc5f3448d966a2c7c8f487a488ef0f8c030836d24ba570c99e801f003a1a443628efe85c318cc5d28b9905c229b2236c0c702c60f8c2b886f51f9e17d4749844596c2111454281d5182d111637a80b70c662ddc5b582e114d1097667888cf0f9e18dc12e44178db21bdc43e920315b62ac41ef8ad2880359ac65d8cbf196618ac36a8bba87f3312c61087b507bf15940ce4389a022330c76c4343982e2a140ea8c10867b26d4b3b8720866b1b645bb43278e1a1c3c65442e18a2a1e9215bc2e10a2a0ada18ec4450a2a4a02168c2d10a12143c54942d198fe145454842b78a122aa213cd24f10fe1c1487487a50c56306a13bc489046f233ca5f863711310676927887f0f8e0d0c7f3975482c71bd42b880b7033a058c11b85db0ba239d40618bc916ca29c42ad85fb07f22e4a11bc6f50ae202dc0ce81631792156c73a87a4833b18c418e8163006207f4318855b2af5058e0b1849702c61bd40588bc9006207f40ce8c652af6031c37a80b10daa493c43f8849046e09dc28885bb0ef60cd4197958084ef07f42bc836d11521bd419e84890efe137ca6e8bfb249a021c2fc8c7c846f25fc20b89970f1656020cec163006207f413b80c70dea02c415b819d19d62bfc22189a70a1e42d47108e33224a2b2a0cec03103fa493c3d2887f109215e4164836d14e20b4428794dd1779058e318831d00621bd405881630c6207f40ce957b0a362c2c55787390db233f4200419d8c6207f4927887f109215e41ba808682c7134434081630dea02c4513838882c718c401881fd216a031c2fd924f10fe21242bc837906ea2adc4bd89891316058c1278cd48063067403780311781082e1e682310c3d080643e888924061f8438c8cc7069906760ce8201041601bc0188327018d082e018806f112608040ce8237018d0806105819d806201bc100819d04f20c9e11b84d1232d09e6018806f1126067411bc12f0dea02c43d28bf8840300c40378201033a219426889e4840308dc100803100de11b40ea8476846f18d437a80b1006201bc0ce84d9046e09e44938c9b19022b3c50a4279855a572c2b282ba84bb229c8084237806201bc236420180de00c437a80b11b4e1b54382848d033a04bc4ac86f8833b1bd412e4031806229c4100819d10ca00c45c981cd13f108061008af50dea02c4018819d025e08dc3d28bc8846f080457a823704022b640ea8c62846f1bd4058819d006204bc57f83df0f49082e0378e28840300c40ce820b046e1bd4058812f05a2384c697870b040213645234237806229c2105c327006312942ad819d0c6200c437a80b1025e3574b2f40318c62067409786f501621274318819d025e08dc1b6820b2b2e00c413c94dc894b1344105449dacd6597a200c6310d261004aa343898c620e22105c20b03390e263d2823706f22f5a105c6690c6204bc3d28389046d0676105819d092f177c5d3419d8416125c5b286d90dee21fc3e38a710dea02dc5e487a5033a21d45be449780de0ada105c63104160c762ef831d0a3629ba18ec6f5016e0c745b143f983aa2474490824e863b2ee4382954284171bd410586690a3614345348a75016e1b645418a6b063a1bda105c6310dea1e9405b8b770416110a127c6cd0e0a0cbc90f81cb03a2093c44b826708660fe211bc6cd046e1ab4355958c892b493c442874110a215540309357076a167223bce230c6a3232050c0a107a2401a236caf71529113e3359358882f17fc28b9712871315c41c44031891200c20fdc56903f50f963628c5884b31c2c12c42738da22a7a0ddc27303750f4e07a922e879f037c3b940d581320352169c1a905a5060e0c18bf8875f3a0c59f8ebd1ac10e6e5a985db16b10e261bc837519050e1679183b922310c8e36687a50646217a1bdd59709121aea0a1c51706e6050a1b8c15f0c2d0d1e317862d18710cf629783e529610cee58b8bd28653059498543258abe187c32e96e886471c2464541438d9a050c43f86f70d5650f20a1c7c502850aee37989bb1dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x173436685e7031a2c4498242858b560a14ab245879c92387c1b98dda8b0713ecb8343e9833e0104085809100d210c413387670ec64ae43ab8189014a139c1f983e886cb0d4c1fd8365099b557405241c78872071a002c4cd000a29922bcc093282515be8d78f6b077a46922b6c64707ad0eaea0183ab23361664898456b83363ffa27ec0c310dd13de01685c705bd132ea4f941f00ba08143918c6088b35ca4b744441a46a09d404543f9868244ba1f7c2c300dd0f9e14f912a85db0fe45cd42a78d921b0415342998c4e42220c6c6f7249e1b5c6fc414da31244bc8c58f5d22e200fc13183b92c01047604e818d201204741f783e9019a037414c411d831a1a94804833305da02740a6867509fa132c08e925f0aba017435d92872d120fac2208458823b047480491092cfe0faa08ec4cb029a0ccc1768675031a027434e90af0882578433f8583278648dcaa79125040a0f9c08d811d058605f4afb886b0939132e0c685852bc21a720a6c4cb0b0a02740a682f10a01132e80486c50abe5214280414d89f613dc0a6818d013a1a74af0858306ba017439a82c90a52132cb564333831a1a7422095e10b0634b4afd84fb0aa1063604e84350ade157ca0f949f0ada34b41ae833308de240c4cf88b50e3e063429443338ade507ca4f805d06ba10d4696855f013a128419986851d4d0cce2b7949f0ada10d4a0f8d2d0abe240c19988b5040a1af408e856a866715bca4f820505da15bc2af941f293e10d46968903091215b445a81230dca1bbc1ae924d08e6040435e84d5022e047418b95f713ee282c50489f3140627c42ec833308ee21ba091c6cb03da048c35e456fa0b638e4987456da83e527c02e809d06ba157c27b84b90e69020607680808ad70b0c181436b97462e341968c0c85db0bb41b545638ac6162493e94650d45158e9cd92370d450dae2b1835d06d6160c2b3c5ed0161158e1f5948508821caa2aac069012a10a496d454b81e6094c9c581cd052d078e0f187612f0d073e0b2972d1382073c6cc454189ae02c229dc311299508ee632926f1c5102ce11d80b28a7304bcabd453181861b5437c452f9cf6511434e452d83d60904aa7898f2cf90f3e9f583cf24b1087e20192330f5103a6074876883a755d410f81d28a3b02c45dc451188420fd494b4509921e2d7a279c96f20b5138600e8b0485cf276c28c89fa85cb0b941738bfc894b0324a3344a18196503a24eca3b145e07544ef4347ac420d1c1de87ca892f3fdc76583b91fe9125678990f9077a43da246cff71d960ef47fd448580c601a47b0446d886610c48d04451a0d63b941dc9068870b0e1488b4445887619f2221d133085e44e220bc12f10dd049e0938fa8880340a44e843438802016410283430bc5100615682cb040a081c1a187c887f32d4c1498bf4875f281c4f7829313e90e6e5ea8ba3181a2e345ff8b5b2c9230121c4cb2b1aa239cc2428b37030243ba150c6bf05410dd632291e286e32c9c3e583b5068f23847eb902a86871b142b086f30c7a0dc401a42798de609e219ec34714a907fe15a81fe866b3a64b228e950ab224ca11dd2150c2608ecb264327a94e507a0f4c1e903a50c8e2b28ed319b10c6e1c3838f0c7908fe234823e85c328245d181cd1501058e6248a9b192632ac63d8c3302c6322214cc2990d39058e196852102c6060441642d197da145454042b78de21f4a023c08b2e5e5a72002c005008e094c82742af896a4fba13cc2b52d6509764b783ee849f0dd452642378c56177211ac4511d0e21dc6ff422b828a532a0ffc4931aad06c6941830880ff5e742d2807e8347159418d419d833a3254851419d836206d486841638302218a05bc1630dea15c406385fb016e0abc0ce85db0ba2060c57d8ba1125e24c453f81a317c2143c12786330735068e37a85712a7a15940c185db15f609745c5419d8dea02dc0ce81ff066a068a0ffc6f5016e067415786cf2cd607fc11586d90dee21fc3e382370c5608d442f42379ac21384524422b833a1bd405b8b7683ff1bd405b8ba483471bd405b82af0dee22143a0887f0f8e058c06381a30aca233c31b819d03fe0b445d241ff9a0233444a28c1e833b07fc11b924f10fe1c1406381a30aca1bd405b82af0ae20adc0ce9791185611b419141ff846e493c44487e110fe031c0d185650dea02dc15786cf0ae207fc0ce8c2b0f4a134430041ff846e493c43f86d5055e08ac13c81ff155a56045a14237818e068c2b28163091e08da0d1c6f5016e068c15793f70dee22243f0887f0f8e031c0b186cf174a0c9c5bb82e12cd60ebc6548cc117850b8637b887f0f8e0b466788b8e83ff1bd405b82af03fe0cb420042798d9e33146668cad154218ac75e422b855e09e20d1c1a30e0a1bd405b82af27ee1bdc43f81630ae208ac66d846d14b60b4419142b7855e0adc13c422b8e0a4fdc06383e304061b14a5f971f0a3e070481b833d196a3abc0ff41a3855e15c404383430a8a1c1437a80b727ee1bdc44487e110fa480c2f88163018e0d042b5861d05c20cbcaf58ed92022304c8e0842f0c6e099c18b81af01e601a41158165228211dc56189291e4a110c9e5911f03460b1c83c42e186860b8437a80b7055e4fdc37b88890fc222143a082790e1e2ab4674849518310d0e17087050dea02dc15793f70ae217c46208b61053e) (q (ReplayFast.packedGroup 6 0xd6c25b912b1fc20ecc25f84b322721a2c2a481af216e01940fc8267227a16cca2986bb037507e60089137084a023c071873b2a6e0fcc1fb84e703db48b489a41bb84ca09848979129251219ac4b240e983be004489b80cd01d2083c2d49131097e12dc2e8839d216e44e407f80f9226a1fcc48a806522563f8408187550fc620cc005890d00e209842fd8713270244a2074c1df002244dc07180cd018a44f40f6913903f244c4914835b0b1a2fcc25f90b700ca06e407481bb225603ec7f086050a92072481f805b180507260d092af117906ee0329139227a004489b80e30192032c062868903923f8402b863d067e44bca4a8983037507260089137227a1a2413391390372019421380e3011e25cc0dd883b225e19442fd89ad039244a2074c011226e109c07180ff01f244ac7f08267011e4b7407441f983da44e40089137084e038c1e18f2d01fe03e48958fe10d12100c0818549261907b625b81df802244dc0718993226603fc07c806908460ed41dd912b1fc244c489d808f01d21d543ab80a7227a099c3b1800b0c01029e07f912b00d2004489b842301f23f8404780e90eaa313c897875f10321f8c97a875700a2038c0ef80a7227207b489a835510520f5c27385fb12fa23442a28681247107b607f912b01f23f840478c4f225e038c1ae81f9225209840f68763220e06ac9798173216d029e07f912b01f23f840288011226e03a43aa92f503be1d7c40c842301c615240d7845f0d02029a0fcc615135a5f146a08d5883db010c97a808f002244dc06682612a1a180c00585fb21ce44e427d83f083bf004489b80cd07e60fdc89a81d986ba0b541f58397225217ec2c0950d220d03a6028810307e60fdc89a835d01d20e54256903e82070c4c3f69107207e05dc97940a780a203e47f0808f01fe44ac0089137084601a4053913506ba4c2c0b2817702e640fc85b810901d21d643aa92c7189e2254456912f059a4f2489c40e98be21fec2c09106814f004489b842300d20d5419480f91fc2004489b83f7011e03fc89580e3014e441c021831304a61d543ad875f25fe1f8c627879310320f5c89785fb11a244e42a49239051e077a053d2f302ee05cc81f844b216d004607e81011fc23cb40fc8bcf03f207b489e81011e5a03f47f081032256112407180cd019603143a4874b0e9a1f8c3ab80110c12144c81f80a7227203a40ec9131078a44ec34a85a90e860e7433c834f226a17ec1fd842b07ad0766256922b06b6083c02d85b90b662404259861281d33cb4031808f226656dc22183bf095a016c62780e9227644bc89488cb220e0c4c9c583f30336496ca5790e6814f3cb401c854f096e44ccadb83bf00b644ec34a847107e60c4c0539107049a160446491288023182419c8011226a076430b401181c61124081912b01fa3f840808f2d03da44f40fc86090a2640fc19c84bf216e1d2c3ca87490eea00e406680c506c60e7492684b328a6053c08c80110f6e4e3c88341d983da44f430480e30892040c89580fd1fc2040479681f90a2640fc3a787930e961d5c3a48063019202fc10681d90336531c873420d820644ac81f81f902023cb407e8fe11d560a34147820d0cee51dc5da83fd07fe0754898905908de12b46e145138e9e1e4c3a587570e92018c7548eab03421fec77b87ed2136076c0ec8803220e144c14691290fe24d3c05f9134867344cc3a4877503f207b489e81011e5a018c07e8fe1020644ac19c8429088644d425d90b72766053c87381071dcd0ce63a487eb0e9a03a489483a528065bd41a79131226a103416a41f982023cb403180fd1fc200e404781032256032406281650c0a05b42e3903f022a12fc25d9133088644e40d7854306721d243a687eb189e03a4a0183a5225e44a4898834f055e07e402d80348a870404796860502ca05b481f84bf022a56dc14bc05b137107b60808f2d01fa3f8401c80e303da150c89c85db2b6e0a5c03d84318976181214bc5db226610c42a19139020644ac13381011e5a018c07e8fe1011e038c3a48297108a06a48734617896e44e22a1c1ed020644ac133863702023cb403180fd1fc200e404780e3086606bc64392d70e9a0eacadb83490202130e25f860487573cb44608605097e0eac89942978e92040c895826702023cb403180fd1fc2023c0718297189e211489781ab08d7499c85b429781c6040c08080fd1fc207b489882970e961d5c06680c901960314218842d226644d41b1895d2f3613ec1f9846b0fda150c1ce924d207e130c46685a30c2758643db42978ea21eec3a587570e9a44ac1338f2d00c6441c3fd83132716094c81f83fb03360a5c89a90e70396045c6438ee7086644e22a5c08f1e5a018c42287b30ec61d5c01c912b220e152c1a441ed83da18260d78601835644e42ffc4bb216d07b62ed91330862040c895826702023cb403180fd1fc200e404780e3019203146438763108a1d343ab87b3069201e40b286050b8e152c81f84b50982057c88381ed05821b822f8c3970caa0fcc2eec7ed207d176e081912b04ce040479680fd1fc200e404780e3096e12fc89c8605086606bc1a445d19e5a44dc4c983c3245244c22e3cf2d0c0a05b49da903e8b7b06ac86645bba42a32422dac6df065e18fc9d3459f8a5201ba2cec0ed279516662c083928b2b1b7c36d8d02831b) (ReplayFast.packedGroup 6 0x11489c81af002244dc2a4842501d2038c047816908b6204440788150eae1e4c0368b1d03b602940b28001008600e400591071e5a4954895828d015101b605e903f020603240cd806c82d3004489b840302d244c205ec011226e011489c8549084a03a40718041034202f489881692b0602920b4c103002244dc06683f307ee34b489a4103808a000c3648501094a000a05ec4032b063be2053c17727c901160089137014e44c408180451e5a5b443a487eb079602f2081c431008b02f4053913101f201147f040a7802244dc0538423017b12dc89940a78006004489b80a7096e12ec89990b7020605a47968f1d249202f20b4c1032266000c07480e3019603fc89581ab04260984894810783ee0902081c165261605940018f2d02d240fc06bc119052d02f69d989c721cd029e89780e901c606b40538f2d01fe44ac13284b7097644cc85b83290425029e008913700fb12dc05e913280db01b48734003800601f489980d71fc2077c0539131008b004489b840301fe44ac0748045227a24444088757020501160348011226e108c2018107225e03a4071804512fa151422d92310795041e07f912b011e313c3aa8102808b004489b840306a203a4273804521ce13ec74e9134808b004489b840301d2038c0cd82d3008a041c0858499207e0134bd340a783be03fc89580d71fc2023c008913700fa44cc21180690006038c0668051014e0fcc1fb913506ba5d042c1839509ce439c25681a9207e22dc1f492b9227a1d9c0dd87da814f077c07f912b01ae3f84008913700fa44cc21180e901c607ac88383130ebe2064488845d227a1a2c053913a83d7077c00180e900a212e425d84b106121b2c2bf93f309a607c20efc07d2266000c7968011017a44da0ecd0e72e8644d206bc011226e000c03e913301f23cb405ec4bb0a0e42da03ec4b70007004489b91390a92000a038c4bd0966226a007c4b3248d000e89c80032266003c7f08071011e01a40089137084a03a407180cd035e02f41e9800b25b61d8c407807d25c6116c79683f307ee100c07f9135226244ac028868b03b244ea05ec071002244dc21280e9017a3cb407f912b04c244a406b881310224b5c3ab81df2dea44d20efc011226e032c30a81bb0626092488341bb87e6100c16a835d2261035e0748011226e038c22d84612fa60fcc1fb8681227606ec89a40bd835e004489b842501d2038c066807d102620dc22d83f307ee100c89a91311aa634b203ec07301d2004489b80c9018a4b5c3a688c102ca18140b685c7207e045437984b507963bb4898834f00b612b43db822a80e301a40089137084a03a4071913d00e244d41aa83f708b609ac409881101ae1ffc2b64071a27a01f489580ff00d203a40089137017a077c7788813101e035c419864d00e1077e0d78011226e109407480e3019a1904321821f2262035c409883708b6149c1f984e71a59035e07492d72f9502f679681af011e004489b842501d2038c00592db0e92203c96b88c108b605b41f9903f0756016c25694e680fb023c0348011226e109407480e304ce1e1c407884500fa0b3c0dc912f08d6439a007c003226644e4007913501f644ac07c8f2d00d2004489b9139084a03a407180bd226256ec1f9845b04d6204413287ff225e5ac4a5190e6817b109401f83f51e69003e0d780fb225601a40089137084a03a4071800f0e921d4c3a687eb10321da406b845b0f0e44a41a783f305aa44f2007c1af01f644ac0348011226e109407480e3017a116c23097d30f0e0fcc340913b227a06ec89482610ed2003c96b80d683770b544c285a712dd003e07d912b00d2038c066800f06a21d8c89892e300ae076206bc0e9002244dc21283a4817b01a40089137084a03a4409880f25ae02f44eb800a817b03ec895826704c244f489486151d8203e4796801101ae44da001c011226e44e42128003037644d41b180bd1fc203e407d8f2d2256099c13081ed227a44a440982d50e9a035e20880d6817b44e400181bb226a004489b8425017a1d643af874d103207b489580ff03be3cb205ed139000606ec89a8363018a02f479680ff2256099c130913d22520b5430a83f324a60c4c3f69107207e046c0f58868817b06ec89a80bd002244dc21280e901c6077c3a487531066206422d83f31009077e03980e903f106ee0089137084a03a40dd881310221d343ff875703be44ac07d80ff1fc23cb40fcc4c31181077e008913704ca099c130912f227a44a40ef8fe107ee0c4c88381eb041a44c402e81f90bb9083641f84e709d6315487341f9819a03141ad8035076649342d9961883bf44a4008913701f23cb40ef913b12123b5c88341dfa27a004489b820f01af035c89841bb81d2004489b80e308b60fdc1fa8fe1226203ec895826703bd000e00891372272109407481bb1fc203e407d8f2d2256000c3c397d303da44f489d9135041e144489840039e5a004489b80e901c6130c00141ed81d2004489b80e308b60fcc0f6400380c6204c407874d0016000c03d41eda45a03a4008913701c611843c397d30d0244f489d85a92bc2329467041bb802244dc89c842501d2038c04784bf216e01940dc81ba83bf5f4c89e820f227506ee4229537101e139c22d83f307ee07b2074c011226e033406281df01d244ec1e383c11e5a44c407f80f900a2))) (q (ReplayFast.packedGroup 6 0x6f438f4029a26610d4000802901023cb4b7584732272010c0254081801e40fc076806d0e9e1e4c04081a1135e3f82040c435000211cc00185450a9e076c0d7913880db003c03c903e805344cc007903f0006439c0858199035200a4796803b01da02043c8878f0e9a1e0c03d818900da56da040d13300523cb4076800f207e439c0d48199086a000c00081db0a8a11ca014d0e7086a0004b758473227200a4025c04b1fc101f6007903f07e6103c3f68fe080db139c910405981e64dca021c545011e10bc034800f207e000c00081af01ce06849e581db04be1e4438f92c7037a22bc85b4029801e40fc020808f085e01a42a28003021606d40cf80e710823c9c9e5878f04be1e0c0c4939509ce08cc1d388812251009695f8fe080235b4499b8510801f01b403e800f2262016c256835b00524e24b61811901025e5a007c00100225064796807d1fc200e4072800300b244dc2a79139001e44d4215835307f60094873804310021d345e74043822e44d41ea84e7032900960cd8364801f0044036800128323cb400184d709b202c402183c52276003c156802507f10166036800128323cb402c84250c2d01b6000801128323cb42a280032266035489b8993084603c402c9131095a035c1f9845b10261d3403640d780b244c407880110a8a000c000948f2d863f841ae88c1226a1d4c1fb815881ab004406a913109b24e847f084ad00b600442a79139000630bc16d8145081a439c08d9135033613ac4f140d58022153c00094191e5a03b4221913300060ee401f807b0e921faca01405980221514001805880eb039400188c100ea1d3c89c87931d7d02f625f8992815b2304072942881534e847f040138fd61dd41d28013029d01f6000928a80eb03d4001803911821d2c3a787570f260294a98884107e6076202cd6d10ea6206402c4073a8fe4eca02cd29700020fcc02c406d91824a2c7f04043800627da008c00128323cb403680112262010c03e83c500e656dc03a913b226e17aca2284db14f901f6001849d09b601b600891310086000c272817702de3cb485b80ed007e01b434080a900f601f43a4877512560b3405b854c815301b402184e502de42dc0bb8f2d01da0044898800300020f1403995b7227644dc21b84b70d2a1a6c9ee8071227244f4895843304ce5b34873813d01a901f601f80ed0006000403d87490e961d4c3f587750fca2064447801306fe0fcc03e913727ba58bc8998443280501f603e8ef1227101b60089131008613940bb8f2d007e03b40b790b7029204a4001807500f61d243a587750fca24ac4478013022201b42b8960d07020fcc24f8471104644dc4439201046901d60089131000201ccadb9227226d01b62fc8245227501161f993dc802301b489980430002029c79680452d860d7c1ae9135085201d40b790b701da06ac2839137094211c4239962f1156535c4268011225d01d60538c2f008b01d4036913300863cb40549137017a4d0485b8f2d0006104c7f0840d226a01141df842906aa039448a83f31d523aac05683ad179e06ac3a497490eea1f8c447815107ae043c08886df0ab2191c41840bd80b6136c0a240ad9e5a039401c8003100d02a6036913300060ef403e8507227242dc2a4816f1475027ea478fe080eb045485b811721ce000c9d987770eae010c92d83f309c201b4899807509ca05dc79680ed0a0e44dc20994591fc101d6001800109b61b949a896191e5a15ec89d83bf13ed01b602d804327120d6c1ca83f300da439c014802f0232045485b8075010315747e3407586b6000c1ce83b32cc64f0c590913501be107c89c93b309d61ddc3ff83d9048656d2014c02900b64e241ad8395000217f42cf928b2f2e17a42f388df07cd00a602d835b271200ac04d80290f5640c4bc79111225244ec2f48221018e1002036c04300b64e2408b80990d4e0d6c32b8a368087010c89b807507e601b203ac4d5008644dc256913100e61264001800114764d44796803f2da21d243a587750fca3c2c1be83832266004c2b88075096e290c25f91390a46053c85b407380020f0ca0c8f2c80db12b4898800100b3100c17a8fe08087000c0008043095a01649ee847108e658bc89c94b1057256dc26a88ab147101660218001086a11ca022d36d1181010e1f98499095a44c415c8f2d00860f14adb913b086e0afc038404381da00fc001807b0e921d2c3ba87e51e160df48998013097e223c85b400380063cb40b280010115000e0398605097e01cc218913902da40fc30284430006070c89780db035e03b4039801180020b24945829d1fc244ac132854a800705b481f816500e6181421880030022171c0228fe100a6045425a8501028a12b426880432b6e219a022c1150e6e439c0cd809f096a1bcc08a80730a02010c0a280592e762aac5334043a27212b426884d32b6e02c4b95401180e605b481f8605037a04540c7400380063f84039843102da40fc3028165097e110c899807301ae44c4adb8351074a1fd43a986a8801712b44c340038d8e1b0c039816d207e18140b2800100a60ab425f80ad05820ea4a6484ad09a656dc0f840018192000c0008fe101f2002c0008fe101f23cb407d912b008a44e4008913701d2038c0368043225101b603181af084a1da43a680808087000c06581068017059415685c68003) (q (ReplayFast.packedGroup 6 0x5afcb60909d2b3a01942e7407380f24274836846900ca02f403980ab00ea008421f89bf07e102f6234909d00ca02f203cd09d08d2019403c80bd937e0f7203cc46900ca4b9403c86a4816b019c39d40a18f56257c47d89d1135202844de40b3a88a48ac1b38588813f416c71c85610b11020e06880d30cfd019604f855f0106019497280fb0b120e3c05540658106314c04183870abe11a4bc78064813f020c84e84690abe58ccbc79703013e136429b8a1d0209027e041855f013e1624234909d2c66104430f827f09725d1204fc083139e11a42af978f0b0243c41f0806580ca027a057c51b0c6a21c2056cf8b08563e1a04fc55104fe30ea041c09f2cba020c2af81e92f1e178c102820709ae13c457283410666160416e80a98b9a423c34084d901124e5c1a08509029a3d748c4918b1fe645c41dc825515d1027e26b84f10abe01bc2c4809f0682343426c84d1062e5b145b89066813f157c2c482ad2b965734192907d0165026e19686d5018613f406386f7206e080428f806f0bce427404d809f0c522f1204fcc690c8a319a04dc6270c6a2a5c0e6969b142d020eb4495a48103463c87e916122f21e247ff407d986632ac1968c4880f72b04092407988d216042f3841d00aa132203ac4191d2201ce07d969c80db090c9d68f5280cb0ac42948c768097159418c40438d8a0b7a014c6fd296e060a008c32d082d003e19793a6800f1b5c2ca4003a0e23ffc4a491611e0645e2000c00f00e63f84001913100ae00040554003801e01cc7f08029226e152400391350006004418f402587f6009a007c06d001e40fc02591310092001c89a8029085606bc04a800300863f8403280251e5a018c96d874d258e01ec04195b6804b010c012406581da0c7a021c06d009644c40039135005210ac0d78095001e40fc07381a107f60194021406d816a003c81f804b226201240039135000601b485b80751e5a12fc89995b7013d01d603690b700ea5f948954075800209941308267225e44a489e809b273101b6007903f117a01b47968081004901b6924874f00d9012e007903f009642dc45e92490e9e49f403c8f2c809749f403e90e72fce12fc899804b24fa3cb4054913b00fa439c0568007226a0d54025927d1e5a02a489d80ed00c601d4014842b035e0254001859d0aaa1d8c3b5854525ae1ffc41e83ad10520f6c29583f30c8a02f423840ad837a0264000825f01c210ec89e8267264244aa054c3bf097e44ca03ecf2d001e40fc0039135005213ac1b7404b8096439c04c807d037a02a4be38f2c8153001c89a8029001e40fc001800100c600ec076807b0e921fac05f825f01c210dcb7a913280fb0354054404b8052001c89a800f207e13ac27688b71e5a1e1404292c702e6012a03ac00f207e06840544043af061d8a014d139096e00a40218073004a264a021c0292272001c89a84b7226610a40348095001e40fc00084390a9e11cc23c83f300ea44c4adb83b700fa44ec34d8695225644f4079826700861d8a03ad1390872153c000847308f20fcc0148007226a12dc89983550852003c81f84131fc206843f687550fc60f5c03a930b02e6035203ac0071e5a0efc89d869b0d2a01d477495b4805300a489c4073801e40fc0d0807280fb06ac2ff40438eae1fb40124029896e44cc0039135001e40fc25d96f501ae42da009c5eb2b5d001e003807d0c2d001e0098fe1001e40fc0d08073000e44c4024800300520fcc0218f2d2b6e02b203ec1af00263f84007903f034201cc21a80e70006000425f8083216e1ddc0e487570a8a01f42394013815e103c89b80072262000c00987492da20c7a032c00300ca018c45d90b702e63cb206bd24b1179004e00391310fd61dd41e59133096e020c89c4007800e004c7f040af800202ba05ec6952279027e9b6807a80e701cc04f913722623be43ac877125ae000c007903f008204b4007903f021242dc25f83cb2265027e000946280e744dc007903f0082000c7968ef5226201cc05683f7002644d2039d13700063cb477a913101d6264c03984b7226a44e4a988759258e020e007903f000612fcbc590b680eb3cb488380032bea44aa003c001000d004e1ae800f207e000c0098073096e12fc89c90b7037222bc3bb92490eae1d3c4608f2d00a24c2c26a88d30fd9004e0099137081a00a2009c0751e5a004c26a930a80eb027c8998507216e12ec89c800f207e06842a48074802753a47f0809f06ba44cc211800100a2020c1ca83f3001e40fc0018173216e1fb40d580130ea9027e1ae8449001e40fc4c98051102e4c2c26a83951fc205cc1f987ed216e1d6496388bc80e712dc0009139013e518c039409f86ba10f4926839d000202f49169053045e139c2b28123013e44dc14d847320da13441c9409f801e40fc0018001084a12fc85b8295089a035c04f40bd80020fcc20684111fc2035c85b94630179035e007903f000606e43cb40739e5a12dc007903f0076000c87380d707e610342089137017a3f8407590b7033e01cc05240d7a9e648b206ad0b70103003c81f81090342010400193cd1179010e007903f081e01f47f087590eae023c07392c70102439c02184bf0095020600193b3216e05ccb974043801e40fc02184bb009722f485b4043a26601a4007903f0006000489c8443035e1d8c457825f216e) (ReplayFast.packedGroup 6 0xa4c5d2406582ce0bac63c4063a36601ec9ae4049976a3e8c5c8404786221b9c156847513220b2a020c63f0baa4dfa01fc04100923b3201cc9e7167628fa00dc0390bda02c4023801b007e5adc01c85e700e601944df945f013e15f42f18d54808f006c01f96b7007217b40398065137e517c34d90531c72027c2be82070bc602a201fc48f003500e600d945f201201cc032948520b61542012c4d1003601cc032802509de031a012c07300ca2aec0618d5d2cbe01940398e350eba026c17d401b80e6019403c8025007201bc2e6857d0036031c73f8af92cbe25442f1401b804a1c1c03c8073007201bc2c0801b073e13442f385cd008e01940ee8083007e063403184d9013240c459d40838e1e0a1a031c06500f200e4037857d0bc6031a01fc0790bda02c401c84d100f2179c039803f15be2bc45838b01161e189c751403f80f201cc01c85e70b9a00fc4118887249e573c59a403f807e29c41b98aef15c22b9c1e88eb9053100fe01f813115e500fe313813102862b8201cc4d100f2179c2f6807300ca2ffc01c803f16722bf45768b0d163202141b9829910b2207c098403f80f217b401c84d100e6578c2f38bff00ca4f1401f80631cfa37f473183730da2211c03c85ed00ca01cc636406397aa578c0318373176d018e31386450ab230945f182991056018c42e819f0811018e1e884a32a760a6201fc0790bda01cc5e3403980f217b460680258ace01e200dc0790036009401c869b0aa100e601c80790bce1a8c23380b3057a01c201cc07900361a542a8402580f2006c0398065004a107c1f6803f0d2a47b4af9842123c9009603c85ed004a01cc0328c25008e01e40318697007201cc03296550d2a009404181650bce17b400d86810a8a46047c391e123be06bc05680a1239245242c08263224624e403ac03d0691018e00d855100f217b4012807300ca42ec34d8063184a4602031c0652176009403c85ed003601cc0318c2523c1018e03a8063008e01e434d803900ca42ec03985ed004a179c5ff8545035e30948f18267127230143b3864528910286031957522ce244c3b487930e9a23dc0ae834b22464a0c8dd4075808e01e403290bb0892009426885ed0b9a01cc7c38ced144638dc73e8e6306e60f2201cc0ed01e63d42012c0790036009405580750d2a00fc0768038807f00fc215843323c500fe8f0842d23d500e6039806f015601d405e80790d360094031808302ca179c00d8545007202848a59183250646fc0d6834b189e1e3447b403980e601bc0558075017a00942a2801b0106059403c85810d2a1a6c01c803f00ca02d40d781ad035646848df90df05d6031a05ec08f012a5d5c80240b582ca03bc05a8271230902d60b280ef22ea05e40ba80c720ba431c16693aa81431514039801b0106059403780790b02009405580750d2a1a6c01c80470bce02d4aba8d55143e5d5c18780a0816b00fc8a4912d229a02540d78267069100e603191c9239a45f48e88095085603cc0d7826729221e3447b9757069640048da919100724aec0779142815b5b441e19426815701cc0329080804b01cc0329081008e006c7c581af00f201cc03785811ef6179c03286810a8a3e1c0568095004a1a6c34b946f034a55bc7c48f8f1e863b3c3f38f3301d609b405a40258036011c0568f8700f201bc2c08f7b1f161a042a28f5101e600947c486a307ea0a1422f8f33101e019c13180be804b01cc03780471f0e006c7c580790b023dec04181650a8a06bcbab8ecf004a0b2477540838036154403c85ed01561bcc18b80471ec202f4866816b0b7a006c8d085e700e6019485d869b233a45d404a842b010641940378d55000102ae00d84d100f217b405e90770bce01cc03284cf04ba1b14248849300ea1a549ac89af01a2366c3e580ab00de167c06382c32f3a534a068cc230496051205ec0bd057e01e42f696390afa01bc17040bd80f217b426085e7003601cc0328551165e42ec34a81dd032e1f2c055806f0afa0af4b1c40ab97fe2ce45a0808506e902867fb919d090a46848ae9175232210ac0d7947480f3135c03c408596722c641e88afc8107155c531407980e6019403c806f0186423c04182c31ffd020e039807900de011c03280c309b202c48478085040e006c2a282c3018602c47b491b1035e028404181a105b641c2050c0391cfe02840b68669147a3112050c0c311fe3c9c39e89e8810b0b0c1648f691ffe41c43fb816d09b901e626c807300ca134468480b11cfe31b403c80850142293c724858702564162050cc6d014229045258373263902865ea8c6d1df502165228e1f1df6384203ccd0915da2c6457e94991619014604b899b167623ea027d6830b09011e039804700f2013c2c2858b0d8e1afc02884df288d013e03c9237009e1a942379234810715ac87e4079803601e49cd855080f3011c03a8695244a158c02686c704ea1de4165407580361542023c06500ea17b42f3945b0162011a03ac01b15c6162c0428550803714d4039806500ea134426b801b00de01e200dc5350a6601cc032801b00ea153c26b90a509a215f42f180c700f334241cd4075a4be41b42f3807309a201742ae8395299a510cb2d84f68037019403994d909ae14d4b48801b0106295a00dc097005a006c2f3925f01420e5447980c680e701cc2b3846900e6)))) (q (q (ReplayFast.packedGroup 6 0x1eca408ef706960b343aa918f108a4f2413391b2809b45e47ff82532b66496488e4045835615240e44037801a4afc7ff808b246a4b3c0b2804d223a41c401b91b1008a468c217808f0eb205cc86981af0212039c3fd92a922f2097c14e4045806e46c491a804d20e2022c95f8fff02e6434c0d780e702ca136445e81c90eee15243ab91ad008a1fb201bd235009a4afc01b87f720e100de01b84b7234500de91a9463233200dc00e92bf1ffe0d44073808d21fa07049038ee709ce46a421483fb099a0f52046c00d257e3ffc0459235003e518c8cc804d20e202348d680e706a24b3c88e803702ca042c0b996eb21a60fccb7680a5059a1d540d99561231e5474000408f82ca4b1c0b9978b21a50236a319199076a009203dc165257e05dc7ff954d126e41c203cc76500f5014e00d82f6809f4b3c2204049849a3d02006c111009e21fc00680a102090036082804f10fe0444482924f0b9a003404880931216044436a8f4d0c6e013c3ee931105161a1c34f8962801b0244049890b02221b547a6804f10fe1f0402485fb001a02ec05c96db0e8e014c927404f816224143e3890b0122024ca6d893c8093012408880c300f2013ca4e40798122024c05889d31216044403c80c68093044448580c70092024404980b113a601e6050887f0f8e02fa024c11101860124027c21d10b1012605881111216031c04a808f0126013c08c86230c1a1ab403c887f0f5e01244b0404f8222242c06380b1024a24a40488093009e023407289c5014221fc3e394db12d1039608880c70aba41b42f38a210222030c04a8093049245ac68890150239023608880c701620232027c111018e02c4027808d93b2028443f87c701c9013e08880c701620494494808d01220254049812b0aa61ab435b86b900f221fc3e3882702621e6c00d906d0bce03ac0a4804f0a7e18dc27a86bb0c1618a4178894a8263242c04989c52c3e25a2095c0b1024a24a404a80930c1a183c3148637129e03ae08880c7011a157483685e724be013c62b80ea824b025404985591f26183431489608247188ca41411b8de258641b480348233044404a80931eaa0282088c90b11b607540e689211186138c49c4105816224f2072c091012625c4a6d8980817f536c4b54053a7da16447824039ae2a173437384db09ae134c05f804701ca1b142a982a10232057c25f84f9007208aca658053025204143f7941102210396156965b2c4e0394157810f0e2a0c24c0d822a8233136c37384d3008e135cb8a80bf0d8a0a840af84bf09f200e411594cb00a6107434d80250223125c1c28aa504a602f201cc2c927a201540e78038821f0ab407282af0361041e0d481af21f504168458dc704fa36e2081c1cd14f503ee8fc887b2db503d607c80b101ea2a0a07cc0f514da03d43198a770a8e29aa07ac0b70c6603d409781fd01f202c410840f9829221947e640f58ae203d405b812f0c6655ec28a80b1006203e443f8849124615dc2a98149025e0c745f7827717d103e6058924f17dd03d631980b7025e55ec28a850f029242d445480f50dee1b4c3bf826e81eb1454319887f109215dc2a98149063a2f9c892837a81e3453c8a283c51e6d018e16b806281df476c8f783c31f3103b624982b50b7e09e2075c31b0afe1f22074d1750696462a072d63929a5036e2c089908163150405884db1f99035e0b38010817f4bcc9f294ca817b02f405f40d580363f3205fc9dd141e075450940bd83ae16ba042d5f70021005e00b80a70fdd01e609786f68023034400882e700f2280450480b1016e282c09780bd0f4900464ed80791402009404286f50bbe02c450587050daa0044020862b1d5e13444ff401180f2280401280850bbe1bd40588a0b249e22243f0887d240621fc38289f5016e276c46188bf0d023e0c4f9801105524c4428f843303960744133909d25d22b5c4fc408589a6282203ccfcd09a227ec03c89f90a2e3f3400d804101a2282436880b1075e282c01280850e0a582203cc07901a228240618fcd017e150450582e70f4901e67e689fb01a202fc00d8a090da2157ca7089fd0e12142c42f889110fe208ca5b8a0b089e01e205fcfcd003602fc02040d189ae3f3205fc62f13dd02f631989ee816b23b41a14041974201045a84059835a0162059c47b1625020e2ae8184807f146c041403b807600fa056c56908a502ae4d2813881531b240bd409982ca1392043c9d51b35020e31a840a809318bca554041838a2832012cb9114de00940ea8bac804b135c7978bb7004a2e9c0208bb30c4e29bc28d85310a3901060128bb7008207f40184041976e01045d78025174e18c485a8bb10aca021c15685390de2145c28686cb175212245d54041976e00945d386cd1e5e157c5a48041196e0db404c8a6e808302c458a8025976e02a45d68a6f01622ee4012924f10fe010400d8baf054614642688ba88083493c4428741103a2d245c886cd1e5e2ed402489450c5e1e8c02094c50c6e143c5d88bb31c862eaa012cb49016202a45d68b91176e1b34797812f018602dc4d085fb175e009465b827b176a23641c58083042e3c5a054cb9103aa29ba050c12f249d027e2f381a281371bdc43f88850f5e1d0412b8153128902660c5820b036d02162e687ab025e030c46e84cb0489020e1f1866c80f317dc7f1813080e7) (q (ReplayFast.packedGroup 6 0x11c00d806b040a01b443584f9274233dc296899905ee02f4b96812f00f256ca036c2f3040a15fc1568f750dc2033c17e406b80de0bda023c0092e2a001415680b100d60e4c27280472c7101ae004971500ab134401e40479d26426430888d680130024019c5f5002b134c02340098bda15ec00d84e5055a5732002c2ad001200541888033000a17d42fb857b0036064a016c56906c2165c23a4005802a0b14378803300420ab405880052d0259fcb4892ad053e5dec78885e70d2e172476985a5005a1b2a01ec05505ed00b69bb84a709c20e4c223818f07ca556a002c03d005a1bc40198015062200249858021000a01b40088ee311be1724123806a80db02c4b25979d00de00c42fc8055213a17bc9814055817a03d44f24005807a00b415686f100660054188800926165dec76985ab0b4a1b2c00286a300ee00c423484a70131001601682ad0de200cc2d286cb08fa02c41918d5d1da6088c01e80150622002498585f900de004449d8ca3000a086454d821518f500f615680330162025c02b80d92c965dec11185a50f9100ce004930b005a00f415680330de24ddc02a80d680d3008c0088a67039a2d1a02ac05b095a240201ec7ab006600b400a8311007a0154822824480ab016c019802d00120ab48368835027612ac0a5403d802a0c4400487ab004200cc056802d208a091415b806d055a4114378930b0162015401e84a709ca0e4c258909c80ab0c34b25968101b2024a01ed51b0d3e1a74b3f92ad1e2100d61128664806700541888009006604bc01582f6806700cc00484ad2616035a019c0150622002498584e500560b1406b402f9f0a08a2016c2c30029007e67082d7088a10ec14d876e802b002415680b1003e1bc4850830704465e7400a93770596016c2cb83a9006a1574270401584461bc41568015005a02d4270402d84320a9200fc2ad29a60024156802d003e17d42fb8c3f003626dc165401f85420ab437383092cca4a0c00f82cb095a0ea2016c2a100120ab401682cb0b0a27b2016c2ad25061bcc18440098de60022015c12f00d22ffa004c9e1061e0ab4184828301625e74010964b056640541a296a3009e06740be814100b611d409b9377072a020c29480350bfa1b2c05496811da603640f0802b09c6193c00481d308f215bc24a848d0336011454b8799153900ae006830f00de0084242816501622ffc2fb801b0a7a058c7f28ec7008a202c76190e507423f6c01e810d27bd0086058802106b61bcc019802b097e00b418789e12f3a11fc0be402d897e00ac010803306b61bcc15680b1005a00bc02a979d0dc200d402b805b0a764984b4080710127035c0978077802201ae0028b5a80ab00841ad80b1055a1bcc01584bf005e024c1d9402d8de60ab4058802d005f037c15983b11c1500b6249835b0066589c37982ad01620ecc56a85bf0b661574076830d09c20c44b25813b27fe035c34f8244805700841ad801f005600bc01685690d4e0e741d9944527a6033474840338de60ab4058930b009e01acb258170805b0ab451b402180aa00cc156802d00420d9c3e440558162025402a964b009d01a62eb8c5b0036010202ac069012a0bac174805506220c3c15680b1059a0acc1d9858d096612dc05285ad2cb6514c32980f1103602e403b90e3078a3c2203bc0bb078a01dc0dc80ee817702c47cb8ab51e8a09140f386a130164c5478c407780ce0f1407791f122da10cc4ad879f0f3a49242bc807702a102e600682cd23b23dfc8ea90d704e210cc0dc801100ee086a052c0b1012a0acc25b84b30766163403482eb05d2015418882ad059a01c451b943b28a6206c0529681001a1a841228add01de45948bf9147037210940f380f726bd02961e183c115ba3cec7cc8187037210947cd82691e8e256c0f3879d301615e478d80f7262a3d6204ac6f3055a12fc259830d01260ecc06f81f280ab511402a8093855a12fc51b85b72ef50156058968100d20b0c21b8095014a1ec4058979d0906024c034805505d60c3ca22809106220ab40fd82df006a2d5c2ae85a3022e004434f8005003209144a340a5812601a4058979d05d651141568a37058a1f32049c069012a01540488093058601a202ac055037e101a050c2df0aba082202ad28b055a0c3c1888091016210dc17580a118de5e740ff803500aa01c434f858b048a035a04cc09900210286a2285b3146d0256a2282ad01620254050815f2c965dea050c0c5288a0ab405880a1006a052c262964b054d028603482c301fa02440498068812b03f40628091288a01a415682230b6e0b7c1618093858a017a034c06901265114156823c8127511415684bf21410246080804e80d31bcc0588091009e03341d9964b055a534c034830481230ab405880910766037c06e8345123102463d082ad0b5a16c426290a0811f5dd45ff408d8e0a1792045c0b119e901ee2e98bdc809b53ec5a740459fca131c128910e806f01140bb8037008a03fc06592bf1ffe41c40268ef70eb24b1c0b988bd21a50116022803701fe45e406680cb257e3ffc04492f327ca007c010911d20e20ecc3fd858d0eb2078c9638001117a089c86982f900d313142df4045806e04048d18045261631340124045801a00dc0b28101235a108c03480ff22f2038c06592bf1ffe05cc0bb90d320e206ac02291b1009a) (ReplayFast.packedGroup 6 0x84156801d0b361a5434d85c9048e13cc01186c50b960bbc03b40238006002c00a80050622007c4d7805f006200242a78021055a13fc7e2882f00a21e0200ec003001600540028311061e007c4d7805f00620044004854f00420ab40589045015a0074140843b11f2009c237803500461eac07080431115008e032802300f9009e46f824520c605b47ac401f8012005400580050622000c23484a92032091401386f1003d009e2248311061e02c4008804117e201941b5937113860d2c039947d1739007e002831100120054234800320320914187829f0952118c2a7800b004202b400e801f0502159430c978900d1007e05884491aba4c24ba6867b18860894b5080d700820dac9b886c509f2270c149965f0a0212bc245401d8b8a17041778820802b0014188800b0012000c01082ad01620d5c2cd801b0bea1bc42e48015083a105400e86a32d023a7c18684bb0aa100766a0848f276100561ab85cd00622a045e38bf7180a146c127400b800a0c44187800300424afc027809125e602249f280c9003a28740c7803106e22a02004c00506220c3c00184e5090e22c2002c0050592002c001802100121fbc2428005016211449ec84970076021427c802d003e02f452c80150196037c12f84a108f20fcc22b801329ee180c37387030072192c34a83a32349005624b87ef24b2421400a8ec7154a0ee4024401f805a06843f784850a8a153c083802702da3d7c7b08f67085e007c12f9259210a3d041308aa4803f003408580e703422114301876d06e604ca005c003004200243f78005003e002c22893d90342125a00fc00505920024001802108a200143f793d90076125c014816502fa13e40ab801f0fda1d643b8812d021600b687b90f507723c4a00fc0e70fde02c41f9801f09421dc48429259068a1d643c88aa501460164672402982ca000c01080090fde00142a2854f001605f422884f9020e4f6424b803b19ee009e013801f01ce4a7a00fc135025a0dcc08590f4802b1fbc8429259154a09348ad400b85920012004c0b1009e001497981472c9605cc1814005a996029ca65800300421fbc0028009001600f400a84690bf2091463e40158016000c01087ef29960cac018849b092d002e00280d08013001400180210fde532c19885890aba158415089bb0c920024a7b84d708e1002603780532031001600194cb02de136c00290190b12497c1504005801a000c01082ad0fde09d499e84972996039c0b7886502ca0e1405880050bea17e434d8a3321421a54552979d2c96089411185a52b720d140e3811b08da099c0d3841b00ea00c41bb8f5e800b000c01087ef04ea4cf424b94cb02de02c4002812f18b6091451981f50b76592c9ff804516b500168cc8c9d2345000e001815b0009000e004800300420014005855d0459002e2ae86f1055a02c4a1d93770242002c1658581040a14a427c88e90502025c3d5979d2d220202005c4ab130d002600186f1000a008415680b10012002c00a94cb00b6045423a84ab0d9601fc0a5401580420014001800900161734378836d055a02c418885f9002a1b142a985650b42007c06980df005a1a3c27c967f20c21a8c282846500520e4a00fc021000a000c0048311055a1bc49bb80150aca154c36285cd26160db4058801f013a1ff471c802d09f25c841a3851f101a2a0437e887f109215d455e8ad113962cb200fc00300120c442fc82ad0de24ddc00f83930efa11a4272401f804200140018009001600542d085650aa61b1437882eb05de0c442fc85cd06da02c400f869b058a13e428288a3051200a627c8d5d02c2134418e8029123e24ec089893f01f223f2014c23b0062227c1c4401f855a008400280030012002c00a85a10aca15a42a986c5062217e42e6836d01621a8c0af84d11aba13e49d68eff2d22052c1c6823b00620e24713889e802b0ab400186f100420014177937700120c442fc86cb0b961a5400a84a70ef9005600483110bf2008400282ef00061bc42e586590cc60ab49bb95cb07e1002e02e86f1055a036c39692730411002600186f100420ab4056800926ee002a004c003001200141778021002a1fe4b5083610b8a198c27c805507320e4c27280572bf608fa00ac0b10006008400282ad261602b400482450de24ddc00582ef0b8a5a842b296bd0caa1b14058829f2b523b54008806501b2008c9b8400b8caa1cbc16540098de24a12001c00b002a002400585f305ca4c2c1b680b1005e000c008804100ca2fc41b5802911121f8400f806102062e7200fc2ed17f22e6c9888b84800700bc004800b0be60b949858021055a02c443582cb00ba56ac464820927420a7c20681e103de007c001402f80160014156802f06024ddc32a402f8012002c2f9930b000a008415680b1005e0bacb2582b305fe21ac23c84d108e900be15682c50615002e004930b00160014b8a802f05d6008401980b10afe157c03782d70c720dac66e40338012002ca72802f8de60ab401982cb040a15fc02e800926160084005886b000a5c5405893770d96048452f802f005631ac031403380120a7c9858021001621ac0029715022a297c015917911be01bc2bf86f3021d002e2fb85810af61b9c005853a80130014004806b006617b4023406b80120014b8a89ed008f006c9a04009a616001401080092e2a))) (q (ReplayFast.packedGroup 6 0x340088013002a145c42f88a1005e010c01a8017008a5dbc0ea80490396006c000837904e606dc210800b1072000c007813f04b2149200cc2ab011a5a1412c817f009a0012006c00d000218cc009400d803a010434080b1003e00ec317802d0c4600140018019268a003411887470045009631f8046804700943178022803f00ac3178026803b007c00e404d809a00262818008809b0f8c004403f809a134401f404d806a1464003400180022fda006c00100190076000801c80930004671404780022ffa022c00106d5010e000849a807f0004168403d8002120201dc00111bd00e60008d0c806f0004689403580022a02019c001199d00c60008c0c805f000449a402d80023122015c001195500a60008dae804f000474d4025800230ca011c0011abd00860008cbc8033000460e401780022e3200ac001178d004e0008b5a802300045d1400f80022dd2003c00117a9001660280018006003c002806f040a00a41908001000e1604008809f00362b9400986952dd23f340c884a10481004e103820500320094163814127ca1fba008c005001e000400380290dea17dc0208011002630440588c4b07be3082009c0b100261bdc43f881d0abe1b343178ba50e0a29b412d8027172609dc0044011804a0014014800f0002010403781fd002a026c00886d50db2134404540158052003c00386f50bee02c45a18b5d07be2d12003c00f00020014014855f0642507c0038a8b072202c40378321040e081401786f7103a07f43668041002a005c5d28b4717261c140578a6c802f010401786f710fa1efc901887f0f8e07f42fd803101360d6407d8b44802b2d8404d8b42801f00a400280250b9a178400380408003008c016800500de00a437a800f000217da007c55f016257041e74001800a00a4007802d00460a7c00a803300de08141038321016200942c08035000248945528341069600aa000c00500520c840378207040a003c01a8581005a3ec40008033004a1fbc26c92f280030014011829f005a0054019806f040a081c190802901621bd4012847111aa008456485810bee00042c680350fde48d4979928901d200ac00b817308460ed419b90ca806b16a45624021804a507c9ea8020804700b400a8037002a008c002402d802a00140378205040e00a419080b1199200bc37b887f10fa1f1441392030076006c01c802d179a00d4004852103aa3b64553403b8162001403783210052081c1028cc9005e1bdc43f87c500660a7c01d803d067645e201ec6f5000a00a4190806f040e332410280a10bed00ee37a802900de081c664803a802b00140378321005202c437a8013172a1bdc43f87c5104e005401c820719922e5401dc205016202842af82030bee0c9c0044039800a0c84014806f040e332410286f5013e006c0038c3f01820024806812929de0b8c1e6949709ca05fc0aa84932d5a049a00ac0b1002600940028b950dee21fc404803b0036005401c8b928077009419e8143172500e6927881d0e0a1b3453680af168d00de002801b0ab65c3401b863510d900de53881d5177d00d603782f129a100ce1f780048063010404d8b5c805f02849fb402d81622f5a00acd81172a312c56d8d9f06e6113401f4005816e0012009c6d50db23342008c5e10c5e0a4c22a4005800a2db2007c0b30059003631b863f011d00260068be309a62f2c007831509a600940588be50e0a002427482370082004c03d87310c662d3a004c00917b5003e53a8b97039a0042004c009001a000c0588be517c601045b48b97009a16d436e800f214e2f7431b8bdf0bd21b8c00a400d800602dc006800519dd0036004800d005201040588be50daa009400185e1005e33bc662806f03fa026c60a402f804a17840588be50daa001403781fd172e026c5a7400980362e5c53a81d517b1001616680b717360b3405b800501622fe2002c2cd018e00142e686f50c42316c16681a2800b00bc19782cd016e031c36c86cd0dee21bc81b887f10fa222440e87bf0fc20d3453c82670a3e10cc31b832f0e0a17ec0d780f3000a1944341825b004e2f0475b8bda800b1f6441d80050012019c16c402f865e1bd42c68031051600cc017886f0c6e1f0a019c031059a02dc1764031865e1b6439f802f8b1a08e2016d7292ee900ae8c580250b3246241da83b9231a4e6c7ae40298006031a003c0030346001a013c7092e01008601b886a800f02c40148ba500520084003855f133e15cc31b8003016200940138b9c80530084003855f133e15cc31b8003004602c401281e516de009e2ec850910dd008e058801b17de07545414021803e007600d8ce2800f006c00384990292007c00180b1018e0e6a003c003018e5dcc00f801b05ee2f5400f80030162031c5ff800700365aac055852f18da389c1a08d0d003a0084202833480433ad475685931d65007e26d80d4803b163c23b40158aba11642e1400d800602da005c00d052100260068972800b00343b54003804a001416280050586000c35f86f10045000e001800b002a0014188801f135e017c0588031090200242a78021055a007401580230d8a154c257811f1f8a0aec043805116761a9c7d48b2b101a30c444f4023800a0c44187801f0062002401580110016000c05885890bea0dac032401d802a0014188830f003e26bc018800b0006) (q (ReplayFast.packedGroup 3 0xc01c800b0065001605886d1000a17ec01f800d007a5d4c38887c111421f3c001803d00723c5c0188017001e3df436e80fa800b02c400280090052001c368800d0c7600fc01b97770029002601a8007000a1b44004863b00610026018803f02462284808800900060082004c03f001a1c1c38887cf024622841968607080a1c741e686b10a3e5a540bf81810011002e36e800b004a1012005c6dd0e1621e420292ef0c6e18ecbaa804b0009000605880310026012400d8c510016004400680b1007a006c000803f21d221e445092ef000600fc01c8017006a003caf78018802b000c019400b816200c438280070da2) (ReplayFast.packedGroup 1 0x18fcd09ae0002001c4db00031c6c0008041000e00d401f800d000a1b440588029006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39949 : (runProg 6 (evenMask 217) (s39949,get4 s39949 0) p39949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h64 h84 h90 h94 h100 h107 h108
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s39949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7009,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R (R Z4762 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1935,(R (R Z5186 u20 20) u84 84),Z1935,Z1935⟩,⟨Z2726,(R Z5706 u100 100),Z2726,Z2726⟩⟩,⟨⟨(R Z166 u20 20),Z3860,Z7149,(R Z166 u20 20)⟩,⟨(R u71 Z1171 71),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z5286 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z5835,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4131 u20 20) u84 84),Z7378,(R u71 Z367 71)⟩,⟨Z1387,(R Z5013 u78 78),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),Z5507,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u108 Z3117 108),(R Z6754 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z609,(R Z4459 u96 96),Z7712,Z609⟩,⟨Z1736,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1736,Z1736⟩,⟨Z2602,(R Z5607 u96 96),Z2602,Z2602⟩,⟨Z3441,Z6860,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3712,Z7056,(R u65 Z23 65)⟩,⟨Z956,(R Z4801 u100 100),Z956,Z956⟩,⟨(R u7 Z1981 7),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),Z5731,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z267,Z3882,Z7172,Z267⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4953 u78 78) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2160 u44 44),(R Z5307 u86 86),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2927 u118 118),Z6029,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4163 u20 20) u84 84),Z7539,(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z5038 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,(R (R Z5528 u93 93) u100 100),Z2404,Z2404⟩,⟨Z3255,Z6795,Z3255,Z3255⟩⟩,⟨⟨(R u16 Z663 16),Z4524,(R Z7751 u28 28),(R u16 Z663 16)⟩,⟨Z1768,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1768,Z1768⟩,⟨Z2640,(R Z5639 u96 96),Z2640,Z2640⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7099,(R u1 Z40 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4847 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2019 71),(R (R Z5241 u86 86) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,Z5762,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3978 u20 20) u84 84),(R Z7228 u28 28),(R u7 Z316 7)⟩,⟨(R u90 Z1322 90),(R (R Z4975 u78 78) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5431 u96 96) u100 100),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z2956 121),Z6715,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4197 u86 86) u93 93),Z7603,(R u90 Z482 90)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5056 u78 78),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u107 Z2446 107),(R Z5562 u93 93),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3335,(R Z6819 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z4666,Z7780,(R u71 Z746 71)⟩,⟨Z1830,(R (R Z5142 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2660,(R Z5664 u100 100),Z2660,Z2660⟩,⟨Z3574,Z6906,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z7123,Z88⟩,⟨(R u7 Z1132 7),Z4896,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5260 u86 86),Z2055,Z2055⟩,⟨Z2856,Z5783,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4065 u78 78) u93 93),Z7276,(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),(R (R Z4994 u78 78) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2284 108),(R Z5451 u100 100),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u121 Z3045 121),Z6735,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4251 u86 86),(R Z7650 u28 28),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z5585 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3382,(R Z6841 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z4741 u78 78),Z7820,Z811⟩,⟨Z1903,(R (R Z5169 u20 20) u84 84),Z1903,Z1903⟩,⟨Z2683,(R Z5689 u100 100),Z2683,Z2683⟩,⟨Z3619,(R Z6961 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z7039,(R u1 Z7 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4766 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1949,(R (R Z5190 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2741,Z5711,Z2741,Z2741⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3864,Z7153,(R (R Z191 u84 84) u100 100)⟩,⟨Z1177,(R (R (R Z4924 u78 78) u86 86) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z5290 u86 86),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z5857,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4138 u20 20) u84 84) u96 96),(R Z7502 u28 28),(R u1 Z389 1)⟩,⟨Z1391,(R Z5017 u78 78),Z1391,Z1391⟩,⟨(R u62 Z2351 62),(R (R Z5511 u93 93) u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6759,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z621,(R Z4473 u100 100),(R Z7733 u28 28),Z621⟩,⟨Z1746,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5613 u96 96),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3447,Z6864,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7061,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z4818 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5227 u86 86) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),Z5739,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z271,Z3895,Z7203,Z271⟩,⟨Z1235,(R Z4958 u78 78),Z1235,Z1235⟩,⟨(R u108 Z2166 108),(R Z5311 u86 86),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2935 57),(R Z6409 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R (R Z4171 u20 20) u84 84),(R Z7568 u28 28),Z440⟩,⟨Z1554,(R Z5044 u78 78),Z1554,Z1554⟩,⟨(R Z2426 u43 43),(R Z5534 u93 93),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6804,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4548,(R Z7757 u28 28),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1789 u43 43),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2645,(R Z5643 u96 96),Z2645,Z2645⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7104,(R u1 Z44 1)⟩,⟨(R Z1075 u93 93),Z4860,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2030,(R (R Z5245 u86 86) u96 96),Z2030,Z2030⟩,⟨Z2839,Z5766,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),Z4006,Z7243,(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4980 u78 78) u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u107 Z2233 107),(R Z5437 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z496,(R Z4214 u86 86),Z7612,Z496⟩,⟨(R Z1605 u93 93),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u16 Z2463 16),(R Z5568 u93 93),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3351,Z6828,Z3351,Z3351⟩⟩,⟨⟨(R Z754 u80 80),Z4700,Z7797,(R Z754 u80 80)⟩,⟨(R Z1839 u44 44),(R (R Z5147 u20 20) u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R Z5668 u100 100),Z2664,Z2664⟩,⟨Z3593,Z6915,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7129 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,(R Z5264 u86 86),Z2070,Z2070⟩,⟨Z2860,Z5787,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),(R Z4078 u78 78),Z7325,(R u7 Z337 7)⟩,⟨Z1372,(R (R Z4998 u78 78) u100 100),Z1372,Z1372⟩,⟨Z2304,Z5456,Z2304,Z2304⟩,⟨(R u121 Z3055 121),Z6740,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,(R Z4399 u93 93),Z7672,Z548⟩,⟨(R u65 Z1703 65),(R (R Z5094 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R (R Z5590 u96 96) u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3388,(R Z6846 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4747 u78 78),Z7830,(R u65 Z840 65)⟩,⟨Z1919,(R (R Z5174 u20 20) u84 84),Z1919,Z1919⟩,⟨Z2694,(R Z5693 u100 100),Z2694,Z2694⟩,⟨Z3641,Z6976,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7043 u28 28),(R u1 Z15 1)⟩,⟨Z932,(R Z4773 u86 86),Z932,Z932⟩,⟨Z1957,(R (R Z5209 u86 86) u96 96),Z1957,Z1957⟩,⟨Z2757,Z5715,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z7158,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1196,(R (R Z4929 u78 78) u86 86),Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5295 u86 86),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2902 u64 64),Z5864,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4143 u20 20) u84 84) u100 100),Z7513,(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5029 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),(R (R Z5516 u93 93) u96 96),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6766,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4490 u100 100),(R Z7741 u28 28),(R Z647 u78 78)⟩,⟨Z1758,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1758,Z1758⟩,⟨Z2620,(R Z5628 u96 96),Z2620,Z2620⟩,⟨Z3471,Z6869,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,Z7084,(R u65 Z32 65)⟩,⟨Z1023,(R Z4832 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z5232 u86 86) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z5744,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3935,Z7208,(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5420 u93 93),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u57 Z2941 57),(R Z6551 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4179 u20 20) u84 84),(R Z7589 u28 28),(R Z464 u26 26)⟩,⟨Z1563,(R Z5048 u78 78),Z1563,Z1563⟩,⟨Z2430,(R Z5543 u93 93),Z2430,Z2430⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4578,(R Z7766 u28 28),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2649,(R Z5653 u100 100),Z2649,Z2649⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R Z7108 u28 28),(R u65 Z65 65)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨Z2044,(R (R Z5250 u86 86) u100 100),Z2044,Z2044⟩,⟨Z2848,Z5772,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),Z4026,(R Z7254 u28 28),(R u71 Z325 71)⟩,⟨Z1355,(R (R Z4985 u78 78) u96 96),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5442 u96 96),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6725,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4232 u86 86),(R Z7633 u28 28),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z5575 u93 93),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3357,Z6832,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z772 16),Z4716,Z7802,(R u16 Z772 16)⟩,⟨Z1879,(R (R Z5153 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2668,(R Z5680 u100 100),Z2668,Z2668⟩,⟨Z3606,Z6923,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7135 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u100 100),(R Z5269 u86 86),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2866,Z5822,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z341 7),(R Z4092 u78 78),Z7341,(R u7 Z341 7)⟩,⟨Z1376,(R Z5002 u78 78),Z1376,Z1376⟩,⟨Z2318,Z5485,Z2318,Z2318⟩,⟨(R u121 Z3059 121),Z6745,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z580,(R Z4411 u93 93),(R Z7688 u28 28),Z580⟩,⟨Z1718,(R (R Z5098 u20 20) u84 84),Z1718,Z1718⟩,⟨Z2560,(R (R Z5595 u96 96) u100 100),Z2560,Z2560⟩,⟨Z3415,Z6850,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4753 u20 20) u84 84),Z7848,(R u65 Z849 65)⟩,⟨Z1923,(R (R Z5178 u20 20) u84 84),Z1923,Z1923⟩,⟨(R Z2714 u84 84),(R Z5697 u100 100),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3647,Z6990,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,Z7048,(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z4781 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5217 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5727,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,Z7164,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z4934 u78 78) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,(R Z5301 u86 86),Z2136,Z2136⟩,⟨Z2914,Z5871,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4158 u20 20) u84 84),(R Z7524 u28 28),(R u65 Z421 65)⟩,⟨Z1459,(R Z5034 u78 78),Z1459,Z1459⟩,⟨(R u62 Z2367 62),(R (R Z5524 u93 93) u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3233 u64 64),Z6774,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4507 u100 100),(R Z7746 u28 28),(R u16 Z653 16)⟩,⟨(R Z1762 u100 100),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,(R Z5633 u96 96),Z2632,Z2632⟩,⟨Z3498,Z6881,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7092,(R u1 Z36 1)⟩,⟨Z1041,(R Z4841 u100 100),Z1041,Z1041⟩,⟨(R u71 Z2012 71),(R (R Z5236 u86 86) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z5749,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),Z3963,Z7219,(R u7 Z309 7)⟩,⟨(R u90 Z1316 90),(R (R Z4971 u78 78) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5426 u93 93),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u57 Z2946 57),Z6611,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,(R (R Z4183 u20 20) u84 84),(R Z7594 u28 28),Z470⟩,⟨Z1579,(R Z5052 u78 78),Z1579,Z1579⟩,⟨Z2437,(R Z5548 u93 93),Z2437,Z2437⟩,⟨Z3323,Z6815,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4638,Z7774,(R u7 Z723 7)⟩,⟨Z1822,(R (R (R Z5137 u20 20) u84 84) u100 100),Z1822,Z1822⟩,⟨Z2656,(R Z5658 u100 100),Z2656,Z2656⟩,⟨Z3548,Z6900,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R Z7118 u28 28),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),Z4888,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2049,(R (R Z5254 u86 86) u100 100),Z2049,Z2049⟩,⟨Z2852,Z5779,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4050 u20 20) u78 78) u84 84),Z7269,(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),(R (R Z4989 u78 78) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5447 u100 100),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u57 Z3022 57),Z6730,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4240 u86 86),(R Z7643 u28 28),(R u107 Z526 107)⟩,⟨(R u1 Z1675 1),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),(R Z5581 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z6837,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z779 16),Z4727,Z7811,(R u16 Z779 16)⟩,⟨Z1895,(R (R Z5165 u20 20) u84 84),Z1895,Z1895⟩,⟨Z2674,(R Z5684 u100 100),Z2674,Z2674⟩,⟨Z3613,Z6930,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3840,Z7143,(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u100 100),(R Z5273 u86 86),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2874,Z5830,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),(R Z4110 u78 78),(R Z7357 u28 28),(R u71 Z361 71)⟩,⟨Z1381,(R Z5008 u78 78),Z1381,Z1381⟩,⟨Z2334,Z5500,Z2334,Z2334⟩,⟨(R (R Z3093 u28 28) u64 64),Z6750,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4432 u96 96),(R Z7695 u28 28),(R u108 Z588 108)⟩,⟨Z1729,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z1729,Z1729⟩,⟨Z2586,(R Z5600 u96 96),Z2586,Z2586⟩,⟨Z3425,Z6855,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4757 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1930,(R (R Z5182 u20 20) u84 84),Z1930,Z1930⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5701 u100 100),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3656,(R Z6995 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7010,(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4763 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1937,(R (R Z5187 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2731,(R Z5707 u100 100),Z2731,Z2731⟩⟩,⟨⟨(R Z188 u84 84),Z3861,Z7150,(R Z188 u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R Z5287 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2882,Z5836,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4132 u20 20) u84 84),Z7386,(R u71 Z370 71)⟩,⟨Z1388,(R Z5014 u78 78),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z5508,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6756,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z615,(R Z4467 u96 96),Z7715,Z615⟩,⟨Z1738,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1738,Z1738⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5609 u96 96),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3443,Z6861,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7058 u28 28),(R u65 Z25 65)⟩,⟨Z958,Z4812,Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2774 62),Z5732,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z268,Z3884,(R Z7178 u28 28),Z268⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4954 u78 78) u100 100),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2161,(R Z5308 u86 86),Z2161,Z2161⟩,⟨(R (R Z2928 u118 118) u128 128),Z6031,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4166 u20 20) u84 84),Z7546,(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5040 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2411,(R (R Z5529 u93 93) u100 100),Z2411,Z2411⟩,⟨Z3257,(R Z6796 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z665 16),Z4530,(R Z7752 u28 28),(R u16 Z665 16)⟩,⟨Z1771,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1771,Z1771⟩,⟨Z2642,(R Z5640 u96 96),Z2642,Z2642⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7100,(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z4848 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2021 71),(R (R Z5242 u86 86) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2834,Z5763,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3979 u20 20) u84 84),Z7230,(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4976 u78 78) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u107 Z2226 107),(R Z5432 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4199 u86 86) u93 93),Z7605,(R u90 Z486 90)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R (R Z5058 u20 20) u84 84) u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2451,(R Z5563 u93 93),Z2451,Z2451⟩,⟨Z3337,Z6822,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4674,Z7781,(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5143 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2661,(R Z5665 u100 100),Z2661,Z2661⟩,⟨Z3579,(R Z6907 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,Z7126,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z4899,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5261 u86 86),Z2058,Z2058⟩,⟨Z2857,Z5784,Z2857,Z2857⟩⟩,⟨⟨Z334,(R (R Z4069 u78 78) u96 96),Z7285,Z334⟩,⟨Z1368,(R (R Z4995 u78 78) u100 100),Z1368,Z1368⟩,⟨(R u108 Z2287 108),(R Z5452 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u121 Z3046 121),Z6737,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z540,Z4359,Z7654,Z540⟩,⟨(R u65 Z1698 65),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z5586 u93 93),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3384,(R Z6842 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R Z4743 u78 78),Z7822,(R u1 Z814 1)⟩,⟨Z1905,(R (R Z5170 u20 20) u84 84),Z1905,Z1905⟩,⟨(R Z2689 u20 20),(R Z5690 u100 100),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z7040,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4767 u20 20) u84 84),Z917,Z917⟩,⟨Z1950,(R (R Z5191 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2743,Z5712,Z2743,Z2743⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3866,Z7155,(R (R Z192 u84 84) u100 100)⟩,⟨Z1182,(R (R (R Z4925 u78 78) u86 86) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5291 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,Z5858,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7503,(R u1 Z392 1)⟩,⟨Z1392,(R Z5018 u78 78),Z1392,Z1392⟩,⟨(R u62 Z2354 62),(R (R Z5513 u93 93) u96 96),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6761,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,(R Z4475 u100 100),(R Z7734 u28 28),Z625⟩,⟨Z1755,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1755,Z1755⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5616 u96 96),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7063,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z4822 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5229 u86 86) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),Z5740,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z3903 u20 20) u84 84),Z7204,(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z4959 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5312 u86 86),Z2171,Z2171⟩,⟨(R u57 Z2938 57),(R Z6411 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z453,(R (R Z4172 u20 20) u84 84),(R Z7578 u28 28),Z453⟩,⟨Z1556,(R Z5045 u78 78),Z1556,Z1556⟩,⟨(R Z2427 u43 43),(R Z5538 u93 93),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6807,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4564,(R Z7760 u28 28),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1790 u43 43),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2646,(R Z5646 u96 96),Z2646,Z2646⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7105,(R u65 Z62 65)⟩,⟨Z1077,Z4866,Z1077,Z1077⟩,⟨Z2035,(R (R Z5246 u86 86) u96 96),Z2035,Z2035⟩,⟨Z2842,Z5767,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4010,(R Z7249 u28 28),(R u71 Z321 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4981 u78 78) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u107 Z2234 107),(R Z5438 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6721 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z499,(R Z4223 u86 86),Z7615,Z499⟩,⟨(R u16 Z1614 16),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2469 16),(R Z5571 u93 93),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z761 16),Z4702,Z7798,(R u16 Z761 16)⟩,⟨(R Z1844 u44 44),(R (R Z5149 u20 20) u84 84),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2665,(R Z5669 u100 100),Z2665,Z2665⟩,⟨Z3594,Z6916,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R Z7130 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R Z5265 u86 86),Z2071,Z2071⟩,⟨Z2862,Z5818,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z338 7),(R Z4080 u78 78),Z7332,(R u7 Z338 7)⟩,⟨Z1373,(R (R Z4999 u78 78) u100 100),Z1373,Z1373⟩,⟨Z2310,Z5463,Z2310,Z2310⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6741,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4407 u93 93),Z7676,(R u16 Z551 16)⟩,⟨(R u65 Z1704 65),(R (R Z5095 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R (R Z5591 u96 96) u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3390,(R Z6847 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R Z4749 u78 78),Z7831,(R u65 Z843 65)⟩,⟨Z1920,(R (R Z5175 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2697,(R Z5694 u100 100),Z2697,Z2697⟩,⟨Z3642,Z6980,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7045,(R u1 Z16 1)⟩,⟨Z935,(R Z4777 u86 86),Z935,Z935⟩,⟨Z1963,(R (R Z5210 u86 86) u100 100),Z1963,Z1963⟩,⟨Z2758,Z5716,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,Z7160,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R Z4930 u78 78) u86 86),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5296 u86 86),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2904 u64 64),Z5866,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7515,(R u1 Z405 1)⟩,⟨Z1430,(R Z5031 u78 78),Z1430,Z1430⟩,⟨(R u62 Z2362 62),(R (R Z5519 u93 93) u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,(R Z6769 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4500 u100 100),(R Z7742 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1759 u100 100),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2623,(R Z5629 u96 96),Z2623,Z2623⟩,⟨Z3472,Z6872,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R Z7085 u28 28),(R u65 Z33 65)⟩,⟨Z1025,(R Z4834 u96 96),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z5746,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3943,Z7210,(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5423 u93 93),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u57 Z2942 57),Z6573,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4180 u20 20) u84 84),(R Z7590 u28 28),(R Z465 u26 26)⟩,⟨Z1566,(R Z5049 u78 78),Z1566,Z1566⟩,⟨(R u107 Z2432 107),(R Z5544 u93 93),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3319,Z6811,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4624,(R Z7768 u28 28),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,(R Z5655 u100 100),Z2651,Z2651⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7110,(R u65 Z66 65)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨Z2046,(R (R Z5251 u86 86) u100 100),Z2046,Z2046⟩,⟨Z2849,Z5775,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z326 71),Z4038,(R Z7255 u28 28),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z4986 u78 78) u96 96),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5443 u100 100),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3018,Z6726,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u43 43),(R Z4233 u86 86),Z7634,(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z5576 u93 93),Z2507,Z2507⟩,⟨Z3359,Z6833,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z773 16),Z4719,Z7806,(R u16 Z773 16)⟩,⟨Z1885,(R (R Z5154 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2669,(R Z5681 u100 100),Z2669,Z2669⟩,⟨Z3609,Z6924,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R Z7136 u28 28),Z141⟩,⟨(R u7 Z1149 7),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u100 100),(R Z5270 u86 86),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2868,Z5826,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4094 u78 78),Z7351,(R u16 (R u7 Z342 7) 16)⟩,⟨Z1377,(R Z5004 u78 78),Z1377,Z1377⟩,⟨Z2319,Z5487,Z2319,Z2319⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6746,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4412 u93 93),(R Z7689 u28 28),(R u108 Z581 108)⟩,⟨Z1723,(R (R Z5099 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2576,(R (R Z5596 u96 96) u100 100),Z2576,Z2576⟩,⟨Z3417,Z6851,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5179 u20 20) u84 84),Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5698 u100 100),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3649,(R Z6992 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7050,(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R Z4782 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5219 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5728,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,Z7165,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z4935 u78 78) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2141,(R Z5302 u86 86),Z2141,Z2141⟩,⟨Z2923,Z5872,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4160 u20 20) u84 84),(R Z7526 u28 28),(R u65 Z422 65)⟩,⟨Z1461,(R Z5035 u78 78),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R (R Z5525 u93 93) u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3234 u64 64),Z6777,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4508 u100 100),(R Z7747 u28 28),(R u16 Z654 16)⟩,⟨Z1763,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1763,Z1763⟩,⟨Z2633,(R Z5634 u96 96),Z2633,Z2633⟩,⟨Z3500,Z6883,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7095,(R u1 Z37 1)⟩,⟨Z1044,(R Z4842 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R (R Z5237 u86 86) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z5750,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z310 7),(R Z3973 u78 78),Z7220,(R u7 Z310 7)⟩,⟨(R u90 Z1317 90),(R (R Z4972 u78 78) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5428 u93 93),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u57 Z2947 57),Z6623,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4184 u20 20) u84 84),(R Z7595 u28 28),(R u90 Z476 90)⟩,⟨Z1597,(R Z5053 u78 78),Z1597,Z1597⟩,⟨(R u107 Z2439 107),(R Z5559 u93 93),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4642,Z7776,(R u7 Z725 7)⟩,⟨Z1824,(R (R Z5138 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2657,(R Z5659 u100 100),Z2657,Z2657⟩,⟨Z3550,Z6903,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,Z7120,(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),Z4891,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R (R Z5255 u86 86) u100 100),Z2052,Z2052⟩,⟨Z2853,Z5780,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4051 u20 20) u78 78) u84 84),Z7270,(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R (R Z4990 u78 78) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5448 u100 100),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4242 u86 86),(R Z7644 u28 28),(R u107 Z529 107)⟩,⟨(R u65 Z1689 65),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),(R Z5582 u93 93),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3376,Z6838,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4733 u20 20) u78 78) u84 84),Z7815,(R u16 Z780 16)⟩,⟨Z1897,(R (R Z5166 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2677,(R Z5685 u100 100),Z2677,Z2677⟩,⟨Z3614,(R Z6949 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7145,Z163⟩,⟨(R u71 Z1165 71),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u100 100),(R Z5275 u86 86),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2875,Z5832,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z363 71),(R Z4116 u78 78),(R Z7359 u28 28),(R u71 Z363 71)⟩,⟨Z1384,(R Z5009 u78 78),Z1384,Z1384⟩,⟨Z2336,Z5502,Z2336,Z2336⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6751,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4440 u96 96),Z7703,(R u108 Z592 108)⟩,⟨Z1731,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),Z1731,Z1731⟩,⟨Z2589,(R Z5602 u96 96),Z2589,Z2589⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩,⟨⟨Z859,(R (R Z4758 u20 20) u84 84),Z859,Z859⟩,⟨Z1931,(R (R Z5183 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2719,(R Z5702 u100 100),Z2719,Z2719⟩,⟨Z3658,(R Z6996 u28 28),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7016,(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R (R Z4764 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1945,(R (R Z5188 u20 20) u84 84),Z1945,Z1945⟩,⟨Z2735,Z5709,Z2735,Z2735⟩⟩,⟨⟨(R Z189 u100 100),Z3862,Z7151,(R Z189 u100 100)⟩,⟨(R u71 Z1174 71),(R (R Z4922 u78 78) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z5288 u86 86),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2884,Z5840,Z2884,Z2884⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7390,(R Z386 u80 80)⟩,⟨Z1389,(R Z5015 u78 78),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6757,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z618,(R Z4470 u100 100),Z7717,Z618⟩,⟨Z1743,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1743,Z1743⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5610 u96 96),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3445,Z6862,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7059,(R u65 Z26 65)⟩,⟨Z961,(R (R Z4813 u93 93) u96 96),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R Z5224 u86 86) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),Z5734,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z269,Z3885,Z7181,Z269⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z4955 u78 78),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2162 u44 44),(R Z5309 u86 86),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6149,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4168 u20 20) u84 84),Z7550,(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5041 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u43 43),(R (R Z5530 u93 93) u100 100),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6797,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),Z4532,(R Z7753 u28 28),(R Z677 u30 30)⟩,⟨(R Z1787 u43 43),(R (R (R Z5126 u20 20) u84 84) u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2643,(R Z5641 u96 96),Z2643,Z2643⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7101,(R u1 Z42 1)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4857,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2022 71),(R (R Z5243 u86 86) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,Z5764,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3980 u20 20) u84 84),Z7240,(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4978 u78 78) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u107 Z2230 107),(R Z5435 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2961 121),Z6718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4204 u86 86) u96 96),Z7607,(R Z488 u78 78)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2454,(R Z5564 u93 93),Z2454,Z2454⟩,⟨Z3339,Z6824,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),Z4691,Z7789,(R u71 Z749 71)⟩,⟨Z1834,(R (R Z5144 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2662,(R Z5666 u100 100),Z2662,Z2662⟩,⟨Z3589,Z6910,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,Z7127,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z4901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,(R Z5262 u86 86),Z2059,Z2059⟩,⟨Z2858,Z5785,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4072 u78 78) u96 96),(R Z7310 u28 28),(R u7 Z335 7)⟩,⟨Z1369,(R (R Z4996 u78 78) u100 100),Z1369,Z1369⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5453 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z546,(R (R Z4372 u93 93) u96 96),Z7665,Z546⟩,⟨(R u65 Z1700 65),(R (R Z5091 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R (R Z5587 u96 96) u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3385,(R Z6843 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),(R Z4745 u78 78),Z7824,(R u1 Z817 1)⟩,⟨Z1911,(R (R Z5171 u20 20) u84 84),Z1911,Z1911⟩,⟨(R Z2691 u20 20),(R Z5691 u100 100),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3633,(R Z6972 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7041,(R u1 Z13 1)⟩,⟨Z928,(R (R Z4770 u86 86) u93 93),Z928,Z928⟩,⟨Z1951,(R (R Z5192 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2744,Z5713,Z2744,Z2744⟩⟩,⟨⟨Z194,Z3868,Z7156,Z194⟩,⟨Z1184,(R (R Z4926 u78 78) u86 86),Z1184,Z1184⟩,⟨(R u121 Z2119 121),(R Z5292 u86 86),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2899 u64 64),Z5860,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7510,(R u1 Z398 1)⟩,⟨Z1393,(R Z5019 u78 78),Z1393,Z1393⟩,⟨(R u62 Z2356 62),(R (R Z5514 u93 93) u96 96),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3181 62),Z6762,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z638,(R Z4484 u100 100),(R Z7736 u28 28),Z638⟩,⟨Z1756,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1756,Z1756⟩,⟨Z2613,(R Z5625 u96 96),Z2613,Z2613⟩,⟨Z3469,Z6867,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7065,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z4825 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5230 u86 86) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),Z5741,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z295 u78 78),Z3915,(R Z7205 u28 28),(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4963 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2177 108),(R (R Z5418 u93 93) u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2939 57),Z6413,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4176 u20 20) u84 84),Z7581,(R Z461 u26 26)⟩,⟨Z1557,(R Z5046 u78 78),Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R Z5539 u93 93),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R Z3263 u125 125),(R Z6808 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4566,(R Z7761 u28 28),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1791 u43 43),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2647,(R Z5650 u96 96),Z2647,Z2647⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7106,(R u65 Z63 65)⟩,⟨Z1079,Z4879,Z1079,Z1079⟩,⟨Z2041,(R (R Z5247 u86 86) u100 100),Z2041,Z2041⟩,⟨Z2843,Z5769,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),Z4018,(R Z7250 u28 28),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z4983 u78 78) u96 96),Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R Z5440 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6723,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,(R Z4230 u86 86),Z7617,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5063 u20 20) u84 84) u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5573 u93 93),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3353,Z6830,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z770 16),Z4710,Z7800,(R u16 Z770 16)⟩,⟨Z1871,(R (R Z5150 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2666,(R Z5670 u100 100),Z2666,Z2666⟩,⟨Z3595,Z6920,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R Z7131 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,(R Z5266 u86 86),Z2072,Z2072⟩,⟨Z2864,Z5819,Z2864,Z2864⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4082 u78 78),Z7334,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1374,(R (R Z5000 u78 78) u100 100),Z1374,Z1374⟩,⟨Z2313,Z5481,Z2313,Z2313⟩,⟨(R u121 Z3057 121),Z6742,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u16 Z557 16),(R Z4408 u93 93),Z7680,(R u16 Z557 16)⟩,⟨Z1712,(R (R Z5096 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R (R Z5592 u96 96) u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R Z4750 u78 78),Z7834,(R u65 Z845 65)⟩,⟨Z1921,(R (R Z5176 u20 20) u84 84),Z1921,Z1921⟩,⟨Z2703,(R Z5695 u100 100),Z2703,Z2703⟩,⟨Z3644,(R Z6982 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,Z7046,(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z4778 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5214 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2761,Z5725,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,Z7161,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R Z4931 u78 78) u86 86),Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R Z5299 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,Z5868,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4146 u20 20) u84 84),Z7520,(R u65 Z415 65)⟩,⟨(R u90 Z1436 90),(R Z5032 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 Z2364 62),(R (R Z5521 u93 93) u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3231,Z6771,Z3231,Z3231⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4504 u100 100),(R Z7743 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1760 u100 100),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2629,(R Z5631 u96 96),Z2629,Z2629⟩,⟨Z3489,Z6873,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,Z7088,(R u65 Z34 65)⟩,⟨Z1032,(R Z4836 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5234 u86 86) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z5747,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3947,Z7213,(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z4968 u78 78) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5424 u93 93),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u57 Z2943 57),Z6593,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4181 u20 20) u84 84),(R Z7591 u28 28),(R Z466 u26 26)⟩,⟨Z1574,(R Z5050 u78 78),Z1574,Z1574⟩,⟨(R u107 Z2433 107),(R Z5546 u93 93),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4626,Z7769,(R u7 Z720 7)⟩,⟨Z1819,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1819,Z1819⟩,⟨Z2652,(R Z5656 u100 100),Z2652,Z2652⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,Z7111,(R u65 Z67 65)⟩,⟨Z1092,Z4885,Z1092,Z1092⟩,⟨Z2047,(R (R Z5252 u86 86) u100 100),Z2047,Z2047⟩,⟨Z2850,Z5777,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),Z4042,Z7265,(R u71 Z327 71)⟩,⟨Z1359,(R (R Z4987 u78 78) u96 96),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5444 u100 100),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u57 Z3019 57),Z6728,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4236 u86 86),Z7636,(R u107 Z523 107)⟩,⟨(R u1 Z1672 1),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z5578 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3372,Z6834,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z774 16),Z4722,Z7809,(R u16 Z774 16)⟩,⟨Z1893,(R (R Z5155 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2671,(R Z5682 u100 100),Z2671,Z2671⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z156,Z3837,Z7138,Z156⟩,⟨(R u71 Z1158 71),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u100 100),(R Z5271 u86 86),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2872,Z5828,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4096 u78 78),(R Z7354 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1378,(R Z5005 u78 78),Z1378,Z1378⟩,⟨Z2320,Z5493,Z2320,Z2320⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z582 108),(R Z4416 u93 93),(R Z7690 u28 28),(R u108 Z582 108)⟩,⟨Z1724,(R (R Z5100 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2581,(R (R Z5597 u96 96) u100 100),Z2581,Z2581⟩,⟨Z3422,Z6853,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R (R Z5180 u20 20) u84 84),Z1925,Z1925⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5699 u100 100),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3651,(R Z6993 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7051,(R u65 Z21 65)⟩,⟨Z943,(R Z4799 u93 93),Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5220 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5729,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,Z7166,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4936 u78 78) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2157 u44 44),(R Z5303 u86 86),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z5989 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4161 u20 20) u84 84),(R Z7529 u28 28),(R u65 Z424 65)⟩,⟨Z1464,(R Z5036 u78 78),Z1464,Z1464⟩,⟨Z2370,(R (R Z5526 u93 93) u100 100),Z2370,Z2370⟩,⟨(R Z3235 u64 64),Z6793,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z656 16),Z4514,(R Z7748 u28 28),(R u16 Z656 16)⟩,⟨(R Z1764 u100 100),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2634,(R Z5636 u96 96),Z2634,Z2634⟩,⟨Z3501,Z6884,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,Z7096,(R u1 Z38 1)⟩,⟨Z1046,(R Z4843 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z5239 u86 86) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,Z5751,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z314 7),(R Z3974 u78 78),Z7225,(R u7 Z314 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4973 u78 78) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5429 u93 93),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u57 Z2948 57),Z6713,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4187 u20 20) u84 84),(R Z7596 u28 28),(R u90 Z480 90)⟩,⟨Z1598,(R Z5054 u78 78),Z1598,Z1598⟩,⟨(R u107 Z2440 107),(R Z5560 u93 93),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z4644,Z7777,(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5140 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2658,(R Z5660 u100 100),Z2658,Z2658⟩,⟨Z3551,Z6904,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,Z7121,(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),Z4892,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2053,(R (R Z5256 u86 86) u100 100),Z2053,Z2053⟩,⟨Z2854,Z5781,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7271,(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R (R Z4991 u78 78) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2280 108),(R Z5449 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z3031 57),Z6732,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,(R Z4244 u86 86),(R Z7645 u28 28),Z531⟩,⟨(R u65 Z1692 65),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z5583 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3378,(R Z6839 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4734 u78 78) u86 86),Z7817,(R u16 Z782 16)⟩,⟨Z1898,(R (R Z5167 u20 20) u84 84),Z1898,Z1898⟩,⟨Z2678,(R Z5687 u100 100),Z2678,Z2678⟩,⟨Z3615,Z6950,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,Z7146,(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5276 u86 86),Z2083,Z2083⟩,⟨Z2876,Z5833,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4124 u20 20) u84 84) u86 86),(R Z7360 u28 28),(R u71 Z364 71)⟩,⟨Z1385,(R Z5010 u78 78),Z1385,Z1385⟩,⟨Z2339,Z5503,Z2339,Z2339⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6752,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4450 u96 96),Z7705,(R Z593 u80 80)⟩,⟨Z1734,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1734,Z1734⟩,⟨Z2590,(R Z5604 u96 96),Z2590,Z2590⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨Z864,(R (R Z4760 u20 20) u84 84),Z864,Z864⟩,⟨Z1933,(R (R Z5184 u20 20) u84 84),Z1933,Z1933⟩,⟨Z2722,(R Z5703 u100 100),Z2722,Z2722⟩,⟨Z3661,(R Z6998 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7025,(R u1 Z6 1)⟩,⟨(R u90 Z910 90),(R (R Z4765 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1948,(R (R Z5189 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2740,Z5710,Z2740,Z2740⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3863,Z7152,(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1175 71),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5289 u86 86),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2885,Z5850,Z2885,Z2885⟩⟩,⟨⟨Z387,(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7491 u28 28),Z387⟩,⟨Z1390,(R Z5016 u78 78),Z1390,Z1390⟩,⟨(R Z2347 u125 125),(R (R Z5510 u93 93) u96 96),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6758,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z620,(R Z4472 u100 100),Z7732,Z620⟩,⟨Z1744,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1744,Z1744⟩,⟨(R Z2610 u122 122),(R Z5612 u96 96),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,Z7060,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z4814 u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5225 u86 86) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),Z5736,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z270,Z3886,Z7202,Z270⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z4956 u78 78),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2164 108),(R Z5310 u86 86),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2933 57),Z6151,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,(R (R Z4170 u20 20) u84 84),Z7566,Z436⟩,⟨Z1553,(R Z5043 u78 78),Z1553,Z1553⟩,⟨Z2425,(R (R Z5531 u93 93) u100 100),Z2425,Z2425⟩,⟨(R (R Z3259 u125 125) u128 128),Z6801,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4540,(R Z7754 u28 28),Z705⟩,⟨Z1788,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1788,Z1788⟩,⟨Z2644,(R Z5642 u96 96),Z2644,Z2644⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7102,(R u1 Z43 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4858,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5244 u86 86) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,Z5765,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R Z3984 u86 86),Z7241,(R u71 Z319 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u107 Z2232 107),(R Z5436 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R (R Z4208 u86 86) u100 100),Z7610,Z493⟩,⟨(R Z1604 u96 96),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u16 Z2458 16),(R Z5565 u93 93),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3341,Z6827,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4698,Z7796,(R u71 Z751 71)⟩,⟨Z1837,(R (R Z5146 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2663,(R Z5667 u100 100),Z2663,Z2663⟩,⟨Z3591,Z6912,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7128 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,(R Z5263 u86 86),Z2064,Z2064⟩,⟨Z2859,Z5786,Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4076 u78 78) u100 100),(R Z7322 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1370,(R (R Z4997 u78 78) u100 100),Z1370,Z1370⟩,⟨Z2295,Z5454,Z2295,Z2295⟩,⟨(R u121 Z3048 121),Z6739,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4376 u93 93) u100 100),Z7667,(R u16 Z547 16)⟩,⟨(R u65 Z1701 65),(R (R Z5092 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R (R Z5588 u96 96) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3386,(R Z6845 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R Z4746 u78 78),Z7825,(R u1 Z823 1)⟩,⟨Z1914,(R (R Z5173 u20 20) u84 84),Z1914,Z1914⟩,⟨Z2693,(R Z5692 u100 100),Z2693,Z2693⟩,⟨Z3635,Z6973,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7042,(R u1 Z14 1)⟩,⟨Z930,(R (R Z4771 u86 86) u96 96),Z930,Z930⟩,⟨Z1954,(R (R Z5208 u86 86) u93 93),Z1954,Z1954⟩,⟨Z2745,Z5714,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7157,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,(R (R Z4927 u78 78) u86 86),Z1191,Z1191⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5294 u86 86),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2900 u64 64),Z5863,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7512 u28 28),(R u1 Z401 1)⟩,⟨(R u90 Z1423 90),(R Z5020 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2358 62),(R (R Z5515 u93 93) u96 96),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3191 62),Z6763,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4488 u100 100),(R Z7739 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1757,Z1757⟩,⟨Z2619,(R Z5626 u96 96),Z2619,Z2619⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7083,(R u65 Z31 65)⟩,⟨Z969,(R (R Z4826 u96 96) u100 100),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z5231 u86 86) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z5742,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3931,Z7207,(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4965 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5419 u93 93) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2940 57),(R Z6549 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,(R (R Z4177 u20 20) u84 84),(R Z7588 u28 28),Z462⟩,⟨Z1560,(R Z5047 u78 78),Z1560,Z1560⟩,⟨Z2429,(R Z5541 u93 93),Z2429,Z2429⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4570,(R Z7762 u28 28),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u107 Z1805 107),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2648,(R Z5652 u96 96),Z2648,Z2648⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,Z7107,(R u65 Z64 65)⟩,⟨Z1080,Z4881,Z1080,Z1080⟩,⟨Z2042,(R (R Z5248 u86 86) u100 100),Z2042,Z2042⟩,⟨Z2847,Z5770,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z324 71),Z4022,(R Z7252 u28 28),(R u71 Z324 71)⟩,⟨Z1352,(R (R Z4984 u78 78) u96 96),Z1352,Z1352⟩,⟨(R u107 Z2241 107),(R Z5441 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6724,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4231 u86 86),Z7625,(R Z515 u43 43)⟩,⟨Z1659,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1659,Z1659⟩,⟨(R u108 Z2485 108),(R Z5574 u93 93),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3355,Z6831,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z771 16),Z4712,Z7801,(R u16 Z771 16)⟩,⟨Z1873,(R (R Z5151 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2667,(R Z5671 u100 100),Z2667,Z2667⟩,⟨Z3596,(R Z6922 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R Z7132 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4909 u20 20) u78 78) u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,(R Z5267 u86 86),Z2076,Z2076⟩,⟨Z2865,Z5820,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z340 7),(R Z4084 u78 78),Z7337,(R u7 Z340 7)⟩,⟨Z1375,(R (R Z5001 u78 78) u100 100),Z1375,Z1375⟩,⟨Z2316,Z5482,Z2316,Z2316⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6743,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4410 u93 93),Z7687,(R u108 Z576 108)⟩,⟨Z1717,(R (R Z5097 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2556,(R (R Z5593 u96 96) u100 100),Z2556,Z2556⟩,⟨Z3413,Z6849,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4751 u20 20) u84 84) u86 86),Z7846,(R u65 Z847 65)⟩,⟨Z1922,(R (R Z5177 u20 20) u84 84),Z1922,Z1922⟩,⟨(R Z2713 u100 100),(R Z5696 u100 100),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3645,Z6983,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,Z7047,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4780 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5215 u86 86),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2764,Z5726,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z7162,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z4933 u78 78) u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5300 u86 86),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z5869,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u20 20) u84 84),(R Z7523 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5033 u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2365 62),(R (R Z5522 u93 93) u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3232 u64 64),Z6772,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4505 u100 100),(R Z7745 u28 28),(R Z651 u93 93)⟩,⟨(R Z1761 u100 100),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2630,(R Z5632 u96 96),Z2630,Z2630⟩,⟨Z3491,Z6876,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3753,Z7090,Z35⟩,⟨Z1038,(R Z4837 u96 96),Z1038,Z1038⟩,⟨(R u71 Z2010 71),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z5748,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z3955,(R Z7217 u28 28),(R u7 Z306 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4969 u78 78) u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5425 u93 93),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z2945 57),Z6609,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4182 u20 20) u84 84),(R Z7592 u28 28),(R u90 Z469 90)⟩,⟨Z1578,(R Z5051 u78 78),Z1578,Z1578⟩,⟨(R u107 Z2434 107),(R Z5547 u93 93),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4630,Z7771,(R u7 Z722 7)⟩,⟨Z1821,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1821,Z1821⟩,⟨Z2655,(R Z5657 u100 100),Z2655,Z2655⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,Z7116,(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z4887,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2048,(R (R Z5253 u86 86) u100 100),Z2048,Z2048⟩,⟨Z2851,Z5778,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),Z4046,Z7267,(R u71 Z328 71)⟩,⟨Z1361,(R (R Z4988 u78 78) u96 96),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5446 u100 100),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u57 Z3020 57),Z6729,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,(R Z4238 u86 86),Z7641,Z525⟩,⟨(R u1 Z1674 1),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z5580 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3373,Z6836,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z777 16),Z4726,Z7810,(R u16 Z777 16)⟩,⟨Z1894,(R (R Z5156 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2672,(R Z5683 u100 100),Z2672,Z2672⟩,⟨Z3611,Z6927,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z159,Z3839,Z7140,Z159⟩,⟨(R u71 Z1161 71),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2080,(R Z5272 u86 86),Z2080,Z2080⟩,⟨Z2873,Z5829,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z344 7),(R Z4102 u78 78),(R Z7355 u28 28),(R u7 Z344 7)⟩,⟨Z1379,(R Z5006 u78 78),Z1379,Z1379⟩,⟨Z2332,Z5498,Z2332,Z2332⟩,⟨(R (R Z3092 u44 44) u64 64),Z6748,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4428 u96 96),(R Z7692 u28 28),(R u108 Z587 108)⟩,⟨Z1726,(R (R Z5101 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2582,(R Z5598 u96 96),Z2582,Z2582⟩,⟨Z3424,Z6854,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R (R Z5181 u20 20) u84 84),Z1928,Z1928⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5700 u100 100),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3653,(R Z6994 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7052,(R u65 Z22 65)⟩,⟨Z954,(R Z4800 u96 96),Z954,Z954⟩,⟨Z1977,(R Z5221 u86 86),Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),Z5730,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z3881,Z7170,Z247⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4952 u78 78) u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2159 u44 44),(R Z5304 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z5991 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4162 u20 20) u84 84),Z7537,(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5037 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R (R Z5527 u93 93) u100 100),Z2401,Z2401⟩,⟨Z3254,Z6794,Z3254,Z3254⟩⟩,⟨⟨Z657,Z4516,(R Z7749 u28 28),Z657⟩,⟨Z1765,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1765,Z1765⟩,⟨Z2635,(R Z5637 u96 96),Z2635,Z2635⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨Z1049,(R Z4844 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R Z5240 u86 86) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z5761,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3977 u20 20) u84 84),Z7227,(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4974 u78 78) u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5430 u93 93),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z2955 121),Z6714,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,(R (R Z4188 u20 20) u84 84),Z7598,Z481⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5055 u78 78),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u107 Z2444 107),(R Z5561 u93 93),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3333,Z6818,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4654,Z7779,(R u71 Z745 71)⟩,⟨Z1828,(R (R Z5141 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2659,(R Z5661 u100 100),Z2659,Z2659⟩,⟨Z3572,Z6905,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3818,Z7122,Z87⟩,⟨Z1129,Z4893,Z1129,Z1129⟩,⟨Z2054,(R Z5258 u86 86),Z2054,Z2054⟩,⟨Z2855,Z5782,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R Z4061 u78 78),Z7275,(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R (R Z4992 u78 78) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2281 108),(R Z5450 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u57 Z3033 57),Z6734,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4248 u86 86),(R Z7647 u28 28),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R Z5584 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3380,(R Z6840 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4739 u78 78) u100 100),Z7818,(R u16 Z783 16)⟩,⟨Z1902,(R (R Z5168 u20 20) u84 84),Z1902,Z1902⟩,⟨Z2680,(R Z5688 u100 100),Z2680,Z2680⟩,⟨Z3616,Z6957,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,Z7147,(R Z165 u20 20)⟩,⟨(R u71 Z1169 71),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z5285 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,Z5834,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4130 u20 20) u84 84),Z7375,(R u71 Z366 71)⟩,⟨Z1386,(R Z5011 u78 78),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z5506,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u108 Z3107 108),Z6753,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,(R Z4456 u96 96),Z7710,Z599⟩,⟨Z1735,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1735,Z1735⟩,⟨Z2596,(R Z5605 u96 96),Z2596,Z2596⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4761 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1934,(R (R Z5185 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2723,(R Z5705 u100 100),Z2723,Z2723⟩,⟨Z3663,(R Z6999 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39949 ok39949)
