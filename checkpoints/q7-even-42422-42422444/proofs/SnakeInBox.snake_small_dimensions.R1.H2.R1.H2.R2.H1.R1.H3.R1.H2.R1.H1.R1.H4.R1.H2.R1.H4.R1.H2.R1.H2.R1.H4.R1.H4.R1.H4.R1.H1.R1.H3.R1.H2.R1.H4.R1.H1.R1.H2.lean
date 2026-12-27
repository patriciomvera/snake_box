import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s28397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892084880637963) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 1144016568389681192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 9371981940512506298464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091))) (node (node (lf 900799099506311300) (lf 123155772080156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 7231862342004387381256) (lf 112713499443340) (lf 112713499443340)) (node (lf 3260681) (lf 7305793443383040573466) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 14362001472) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9150539923744552026166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 7231799293808627335180) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522869) (lf 7969885242734605287460) (lf 3522869) (lf 3522869))) (node (node (lf 10537361549) (lf 8633895967397272535068) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 1053968763756265536) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 6789095454835348815892) (lf 7181492323) (lf 7181492323)) (node (lf 3359083) (lf 7453367412465659838520) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204359) (lf 139646432772107) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1117009263874179112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477229061188665412) (lf 6272523563778688778248) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8523800631) (lf 738672808569372694) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 15033172008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 1116991671687970868) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758963857) (lf 6789167505832317108232) (lf 13758963857) (lf 13758963857)) (node (lf 3195157) (lf 7305676353091263610912) (lf 3195157) (lf 3195157))) (node (node (lf 117110136348821) (lf 139651399532616) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 9150485882748046737466) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 7010483400919983849484) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211591) (lf 7010591501604692099110) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 9150566955237920948296) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 738671705970737172) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375481) (lf 972881979425620030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 102258876825611) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 7896017206044386557996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646789) (lf 7969660047360073564168) (lf 1646789) (lf 1646789)) (node (lf 16712130777) (lf 7305739397988488773654) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 8412724202890844700724) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 828737104535552008) (lf 14430134419) (lf 14430134419)) (node (lf 3522845) (lf 972865486751203360) (lf 3522845) (lf 3522845))) (node (node (lf 819742003734659206) (lf 136353804124246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 1144024264971190336) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570708) (lf 7453232280287582666764) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490125) (lf 828755793683021866) (lf 3490125) (lf 3490125))) (node (node (lf 123156108132508) (lf 8634112140179386712092) (lf 123156108132508) (lf 123156108132508)) (node (lf 15235375299) (lf 9371972922318135263308) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 765693303735009300) (lf 15503777959) (lf 15503777959)) (lf 10470121500))) (node (node (node (lf 73735) (lf 1144037459110920203) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1144008871808335916) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 7231817306008113594376) (lf 129206375243971) (lf 129206375243971)) (node (lf 1040449) (lf 6272613645666841002010) (lf 1040449) (lf 1040449))) (node (node (lf 3288473613) (lf 12214337590) (lf 3288473613) (lf 3288473613)) (node (lf 12148056213) (lf 918834384642506806) (lf 12148056213) (lf 12148056213)) (node (lf 972894631594852500) (lf 6124985642184786214924) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260715) (lf 909817289648767012) (lf 3260715) (lf 3260715))) (node (node (lf 8043492070650799079562) (lf 139654620758136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532077) (lf 1026938369496236096) (lf 1532077) (lf 1532077)) (node (lf 69825498701915) (lf 972854491634925580) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162463) (lf 101162452189232) (lf 3162463) (lf 3162463))) (node (node (lf 15235113123) (lf 819754091852234792) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 9371981933915436531796) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 7305793440084505690132) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 13422878792)))) (node (node (node (node (lf 155659) (lf 4295294987) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 117653516058664) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 9150621013826612281444) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 720658406972850198) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 136349911810076) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 7527091336166825705524) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 738665111987978248) (lf 7449731147) (lf 7449731147)) (node (lf 3195149) (lf 972862189290061850) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 15435874368) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 9371954895824997842998) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270018969750) (lf 675616916227932172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3522871) (lf 972867685774458916) (lf 3522871) (lf 3522871))) (node (node (lf 10537312397) (lf 900805692213428252) (lf 10537312397) (lf 10537312397)) (node (lf 140200551866527) (lf 1144050653250650176) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789603) (lf 693635712783958036) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 7453376419664914595896) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335435) (lf 954857688062918700) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144031961552699432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061188648968) (lf 7305541231908302716936) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16712130791) (lf 7305658333195195957270) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 16643981352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 9150485879449511854132) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843345) (lf 855758700152225800) (lf 1843345) (lf 1843345)) (node (lf 3227927) (lf 7010591498306157215776) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519248530) (lf 136353133035596) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542185) (lf 9150611983537613340730) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 7969714092754625363980) (lf 123709622509781) (lf 123709622509781)) (node (lf 3342663) (lf 7969822193439333613606) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 9150548916650155622428) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 9371972920119112007752) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 7305649324896429572116) (lf 15369543845) (lf 15369543845)) (node (lf 3506553) (lf 7969903275824812474438) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 117653516058635) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 9371756731943835041836) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777865) (lf 5903633718300100444168) (lf 1777865) (lf 1777865)) (node (lf 2089087) (lf 828744802190688278) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 100067638165556) (lf 1433739) (lf 1433739)) (node (lf 1387139475112869908) (lf 9150611980239078457396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 7969849198544423469064) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089))) (node (node (lf 7896026205551422750854) (lf 139652607492186) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 1035940071326974016) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 828739301008605196) (lf 1794139) (lf 1794139)) (node (lf 3424597) (lf 7231952432688632627242) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 810742494416699432) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 9371999943915899535436) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999717) (lf 891794094777827348) (lf 16711999717) (lf 16711999717)) (lf 11543830572))) (node (node (node (lf 1122439) (lf 1117019160754192486) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8412670155297269645356) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 6125039683181291503624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930775) (lf 1026920777310011446) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440941) (lf 7231952429390097743908) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 1116978477548240924) (lf 18143888236565) (lf 18143888236565)) (node (lf 1417373) (lf 1026940568519524416) (lf 1417373) (lf 1417373)) (node (lf 105784551419033653416149022) (lf 6272568606372032331796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342687) (lf 891820483057057840) (lf 3342687) (lf 3342687))) (node (node (lf 55528357437477) (lf 1008905279020367912) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 9150566962934502342742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772434602) (lf 882786898207604756) (lf 15772434602) (lf 15772434602)) (lf 14362402902)))) (node (node (node (node (lf 548883) (lf 119855827861544) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 136347495432232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 9372063007504822370404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 12214255656) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 918833285130879028) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 6789149491433807593480) (lf 1695947) (lf 1695947)) (node (lf 3326221) (lf 6789140497428692369440) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 112163608428616) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9150639002936354357302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 6789095450437302304780) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473723) (lf 7010528451209908797478) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 1026906483658850332) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196298414) (lf 8634031099575349706824) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772442819) (lf 720657307461222420) (lf 15772442819) (lf 15772442819)) (node (lf 3342703) (lf 909828286107435064) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 1144037459110920232) (lf 31339370061863) (lf 31339370061863)) (node (lf 110514274869385) (lf 5903624711100845686792) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114783959) (lf 7453250300183650320406) (lf 17114783959) (lf 17114783959))) (node (node (lf 385041) (lf 11543248940) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 7896161325630509187124) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 972852292208689160) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 828750298675085344) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856606773254) (lf 126458065109076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 9372062984415078187066) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930391) (lf 7010501415318493364236) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162443) (lf 7453340380972290916390) (lf 3162443) (lf 3162443))) (node (node (lf 35736342749213) (lf 8412724189696705167388) (lf 35736342749213) (lf 35736342749213)) (node (lf 13356277955) (lf 9371900864724097204300) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 747678905225494548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 972888577569128522) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 125351036977163) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 918828887084367916) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 7305793441184017317910) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 117659824472116) (lf 1695879) (lf 1695879)) (node (lf 101716973740197) (lf 9371999930721760002100) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 891787499318853640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 136354475212896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824107) (lf 963886874261880896) (lf 12550824107) (lf 12550824107)) (node (lf 1558295504352788506) (lf 7010591487311040937996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178841) (lf 972870984309342250) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 954857684640038952) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 9150548947436481200212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040037) (lf 7010591491709087449108) (lf 2040037) (lf 2040037)) (lf 12214919222))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 8412679162496524402732) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227907) (lf 7305658335394219212826) (lf 3227907) (lf 3227907))) (node (node (lf 1187977) (lf 12482773050) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 7822320307239519846454) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7969660049559096819724) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 828752497698340900) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635348) (lf 8412490002516081475612) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956091) (lf 1035951066443415616) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 7453160227091591118868) (lf 1843297) (lf 1843297)) (node (lf 3424613) (lf 972888576092618800) (lf 3424613) (lf 3424613))) (node (node (lf 125905692565667) (lf 100059853537320) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 9372062999808240975958) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 891794097462362132) (lf 69826438324327) (lf 69826438324327)) (lf 15301959780)))) (node (node (node (node (lf 1138821) (lf 128651921014824) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 1117002666804314152) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 5534653800828964536328) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 738672805482364950) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 104465350082726) (lf 1008905279020466228) (lf 104465350082726) (lf 104465350082726)) (node (lf 1695949) (lf 7453232278088559411208) (lf 1695949) (lf 1695949)) (node (lf 3260687) (lf 738678307201253408) (lf 3260687) (lf 3260687))) (node (node (lf 10182981059645553156100) (lf 123158724870216) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 1026922976333267002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 6051252709085342334988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 891803990382477350) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1144000075715313692) (lf 4228112411) (lf 4228112411)) (node (lf 9371806279240076607646) (lf 8634040106774604464200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 195719848542276) (lf 7305631310497920057364) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473779) (lf 7969876249829001691198) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1117021358502264872) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270279) (lf 6789068426640514777096) (lf 14564270279) (lf 14564270279)) (node (lf 16577650871) (lf 972859988790083606) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 9371900851529957670964) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 7231952413996934955016) (lf 14295916739) (lf 14295916739)) (node (lf 3326235) (lf 882793495277371424) (lf 3326235) (lf 3326235))) (node (node (lf 84023517546408279781031942) (lf 119861129461846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136351858475188) (lf 1026930672914726976) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762026697) (lf 738667311011233804) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293515) (lf 7969876236634862157862) (lf 3293515) (lf 3293515))) (node (node (lf 10625756950164884652048) (lf 9371954881531346681884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 7453232284685629177876) (lf 15504007367) (lf 15504007367)) (lf 117656804573195))) (node (node (node (lf 13221666949) (lf 1035945571099918422) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1026915279751872556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 7969669054559328321544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2089150) (lf 891795195900248086) (lf 2089150) (lf 2089150))) (node (node (lf 7600842271574581133446) (lf 128654940913716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517816152213) (lf 8412553067204515938358) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457321) (lf 828752495148138532) (lf 3457321) (lf 3457321))) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 1053958868151468096) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698561690) (lf 7969849200743446724620) (lf 14698561690) (lf 14698561690)) (node (lf 3359067) (lf 891813885987192880) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 1035922479140667432) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 8634103163766457532500) (lf 125908377182403) (lf 125908377182403)) (node (lf 136354878750920) (lf 828743701605318676) (lf 136354878750920) (lf 136354878750920)) (lf 12483387450))) (node (node (node (lf 9740205138888510980100) (lf 10469507100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 9371954890327439704108) (lf 11611185293) (lf 11611185293)) (node (lf 13758980293) (lf 6125057697579801018376) (lf 13758980293) (lf 13758980293)) (node (lf 3547567) (lf 891797393312710682) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 8633995060882726027318) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 5903633720499123699724) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391797) (lf 855774095462613028) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 8412526031313100505116) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148511) (lf 1035953265466703936) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101264032) (lf 6051225691885624573972) (lf 15101264032) (lf 15101264032)) (node (lf 3359079) (lf 7305766438277950718008) (lf 3359079) (lf 3359079))) (node (node (lf 125906229436549) (lf 1144014369366392872) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 9372063002007264231514) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 972858890755178516) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 16643981323))))) (node (node (node (node (node (lf 155653) (lf 1144000075715018763) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 109955995140136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9150639026026098540640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 693636812295585814) (lf 811059) (lf 811059))) (node (node (lf 900799099506311300) (lf 125354795368476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 9371999926323713490988) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 7453376403172240179226) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 14630469696) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 7305586270103599759372) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3359031) (lf 891802892481642532) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 1144040757645852736) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 7010456383720266088468) (lf 15504023779) (lf 15504023779)) (node (lf 3391851) (lf 7969876246530466807864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 810742494416699403) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1008923970718318632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477220814650114056) (lf 630578717843881992) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986798679) (lf 747680004737122326) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 15301640232) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 1144013269854847028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843405) (lf 7231889363602151653384) (lf 1843405) (lf 1843405)) (node (lf 3227925) (lf 828750296124882976) (lf 3227925) (lf 3227925))) (node (node (lf 117110136283269) (lf 116561923440716) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 9150539925943575281722) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 7231844329804901122060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227975) (lf 7231952430489609371686) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 9371864809538799108124) (lf 10805829787) (lf 10805829787)) (node (lf 35737953509409) (lf 9371927884122838220872) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789637) (lf 6789140490831622602772) (lf 15369789637) (lf 15369789637)) (node (lf 3408249) (lf 972881980499361854) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 900822189384204346) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218129416) (lf 8264952087519248678956) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 666607517949919240) (lf 13490495625) (lf 13490495625)) (node (lf 16712130745) (lf 7453313350578433622038) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433745) (lf 128654404042796) (lf 1433745) (lf 1433745)) (node (lf 6863008549520194945170) (lf 9150593965840568942644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 828737105609293832) (lf 14698569923) (lf 14698569923)) (node (lf 3178785) (lf 747687701318516772) (lf 3178785) (lf 3178785))) (node (node (lf 963857191810515078) (lf 139652339056726) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629418) (lf 954875276826345536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117012018962530504) (lf 6789167508031340363788) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3539277) (lf 855777391849898026) (lf 3539277) (lf 3539277))) (node (node (lf 1008894837821505680) (lf 9371981903129110954012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 8634112166567665778764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7231889370199221420052) (lf 127008828350631) (lf 127008828350631)) (lf 1105960))) (node (node (node (lf 188423) (lf 1117018059967332363) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9371846803936382615596) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 7305604282303086018568) (lf 129207314784459) (lf 129207314784459)) (node (lf 991329) (lf 6789122479731647971354) (lf 991329) (lf 991329))) (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (node (lf 828761849185206420) (lf 954863182198341686) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112082825364) (lf 6272559594774731063308) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309867) (lf 972867685371478052) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 774704900767809564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532061) (lf 1035945568885194816) (lf 1532061) (lf 1532061)) (node (lf 69825498701911) (lf 972854492708667404) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211615) (lf 891817184522125360) (lf 3211615) (lf 3211615))) (node (node (lf 8338730055520019054755) (lf 98960341893160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 9150639019429028773972) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 7453367392674450538516) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 13422362635)))) (node (node (node (node (lf 286731) (lf 109960223064104) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 123151745286184) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 9371981942711529554020) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023635) (lf 6789122477532624715798) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 139648446742556) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 9150404814656219037748) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 738665113061720072) (lf 6375989319) (lf 6375989319)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 15704342592) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 9150611981338590085174) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 6051225687487578062860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359035) (lf 972867686848200740) (lf 3359035) (lf 3359035))) (node (node (lf 720662262378037388) (lf 918820090991345692) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833775) (lf 9150503904843137646664) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 6051252713483388846100) (lf 15772475619) (lf 15772475619)) (node (lf 3260783) (lf 7969885253729721565240) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597579) (lf 963864887317676076) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 1117012562409111592) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 7453115184498247565320) (lf 13490512069) (lf 13490512069)) (node (lf 16712130775) (lf 7969741119849947774998) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980976582794) (lf 17046683688) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 8633995059783214399540) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 882780298319101960) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3277079) (lf 7231952427191074488352) (lf 3277079) (lf 3277079))) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 9371972912422530613306) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441764553) (lf 6125057699778824273932) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408201) (lf 828753597209968678) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 9371909845535072895004) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 9371981927318366765128) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 7969732111551181389844) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539321) (lf 972886377472131142) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 119852807749643) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270217) (lf 6051207670890045292552) (lf 14564270217) (lf 14564270217)) (node (lf 8523735135) (lf 7305766419586253045782) (lf 8523735135) (lf 8523735135))) (node (node (lf 1695883) (lf 12080119860) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 9371972909123995729972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 855758702299824136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227941) (lf 7453232293481722200100) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (node (lf 12819325107) (lf 1053954470104891456) (lf 12819325107) (lf 12819325107)) (node (lf 52232909840411) (lf 855760899175481356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473749) (lf 7453340383171314171946) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 819749693805658152) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 9372062994310682837068) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023753) (lf 909808493555744788) (lf 15504023753) (lf 15504023753)) (lf 11543085067))) (node (node (node (lf 1237127) (lf 1117021359777448042) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 8634031084182186917932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058123378647646346) (lf 720650710391455752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3187075) (lf 6789140494130157486106) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1035927976698970166) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 7305739405685070168100) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 6641602571436743295004) (lf 18143888236557) (lf 18143888236557)) (node (lf 102266662387868) (lf 1117012562409111616) (lf 102266662387868) (lf 102266662387868)) (node (lf 105785658228184424664121374) (lf 6789077440436839301140) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 972885277557686320) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 1116991671687872552) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 9150593984532266614870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772237994) (lf 7453376399873705295892) (lf 15772237994) (lf 15772237994)) (lf 15033491552)))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 139646432968744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 9371999958209550696550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 12482723880) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 954862082686713908) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 7010510420318724866056) (lf 1695943) (lf 1695943)) (node (lf 3162383) (lf 7305649331493499338784) (lf 3162383) (lf 3162383))) (node (node (lf 10182836931262867980292) (lf 116561655005256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 9372062982216054931510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 7010456379322219577356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3506491) (lf 7453250308979743342630) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 1035913683047809052) (lf 4228128799) (lf 4228128799)) (node (lf 1144019321196298398) (lf 9371900862525073948744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15772442787) (lf 6789122476433113088020) (lf 15772442787) (lf 15772442787)) (node (lf 3482023) (lf 972878680890736696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 98960341893131) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1117018059967332392) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 6051198663690790535176) (lf 14564270279) (lf 14564270279)) (node (lf 17114783927) (lf 828744798566744086) (lf 17114783927) (lf 17114783927))) (node (node (lf 647185) (lf 109962706092076) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8412670159695316156468) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 74773099315208) (lf 6107619411) (lf 6107619411)) (node (lf 3195163) (lf 7305766425083811184672) (lf 3195163) (lf 3195163))) (node (node (lf 10256777031044682629126) (lf 128657088397396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416630964) (lf 954873077803057216) (lf 12416630964) (lf 12416630964)) (node (lf 136903762043081) (lf 7305649320498383061004) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195211) (lf 7969849215037097885734) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777233) (lf 8486511165991677591580) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 6789149498030877360148) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3383707) (lf 118754638544984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 136347495432203) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 954857684640202796) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 7231799291609604079624) (lf 58829979623499) (lf 58829979623499)) (node (lf 2089206) (lf 7969876227838769135638) (lf 2089206) (lf 2089206))) (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (node (lf 101716973740181) (lf 9372062981116543303732) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522401300) (lf 891787500392595464) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 139653010145376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824091) (lf 1008922871206674496) (lf 12550824091) (lf 12550824091)) (node (lf 12765570287405265141786) (lf 7231952416195958210572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227993) (lf 972870985383084074) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 963864884028997672) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 9150566961834990714964) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876169) (lf 7231952420594004721684) (lf 1876169) (lf 1876169)) (lf 12214255627))) (node (node (node (lf 40134925950981) (lf 98966515908636) (lf 40134925950981) (lf 40134925950981)) (node (lf 11611234469) (lf 9371909854331165917228) (lf 11611234469) (lf 11611234469)) (node (lf 182524098199620) (lf 7453205256490795139080) (lf 182524098199620) (lf 182524098199620)) (node (lf 3252619) (lf 7305676349792728727578) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 116560715481146) (lf 1319057) (lf 1319057)) (node (lf 65425170161703) (lf 8265042165009354391606) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 666609716973174796) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211569) (lf 828752498772082724) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635340) (lf 8633850931400998748188) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956087) (lf 1053965465221333056) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 7969669061156398088212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457381) (lf 118753564753968) (lf 3457381) (lf 3457381))) (node (node (lf 125906229436579) (lf 1026920777309929512) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 909808494898135060) (lf 61030076833839) (lf 61030076833839)) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 136348502523944) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 1144024264971190312) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 6789140491931134230550) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 14227767336) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365801) (lf 1026919677798383668) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843407) (lf 7969741112153366380552) (lf 1843407) (lf 1843407)) (node (lf 3293455) (lf 6789149504627947126816) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1035930175722225722) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 6125039685380314759180) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 909818389160394790) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228145) (lf 9150548940839411433544) (lf 35738356228145) (lf 35738356228145)) (node (lf 195719848542244) (lf 7453205263087864905748) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506547) (lf 7969885257028256448574) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 1144013269854748683) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1144050653250650152) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 7231790284410349322248) (lf 119310502125705) (lf 119310502125705)) (node (lf 9372063017957162926262) (lf 82469680709654) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 81605370723245044590002182) (lf 119858310889516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 8412679166894570913844) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7305739390291907379208) (lf 14295916691) (lf 14295916691)) (node (lf 3375389) (lf 7453376406470775062560) (lf 3375389) (lf 3375389))) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644513974) (lf 1035937872303685696) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 738667312084975628) (lf 136904298930377) (lf 136904298930377)) (node (lf 3342667) (lf 7969885243834116915238) (lf 3342667) (lf 3342667))) (node (node (lf 10625756967207516225552) (lf 8634103132980131954716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 9371954907919625748556) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 7969741118750436147220) (lf 15504007335) (lf 15504007335)) (lf 123154362793995))) (node (node (node (lf 13221798021) (lf 1117010364392734806) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 1035922479140831276) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 675614717204676616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114775742) (lf 972859990266806294) (lf 17114775742) (lf 17114775742))) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 8486340043499488362550) (lf 12416622757) (lf 12416622757)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522857) (lf 855774093315014692) (lf 3522857) (lf 3522857))) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 1117009263874179136) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698496154) (lf 7453376395475658784780) (lf 14698496154) (lf 14698496154)) (node (lf 3440987) (lf 909828284765110320) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 1053936877918584872) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 9150611997831264501844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 7231979442191768993812) (lf 1925227) (lf 1925227)) (lf 1105984))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119165653132) (lf 9150611975841031946284) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980237) (lf 6272631650169745866760) (lf 13758980237) (lf 13758980237)) (node (lf 3178761) (lf 7231952423892539605018) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 13422362688) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 6124994649384040972300) (lf 135804250415255) (lf 135804250415255)) (node (lf 3424565) (lf 7305793448880598712356) (lf 3424565) (lf 3424565))) (node (node (lf 10805813403) (lf 9150395794262824747036) (lf 10805813403) (lf 10805813403)) (node (lf 69823216705591) (lf 1053967664244621376) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (node (lf 3408231) (lf 7969849224932702535736) (lf 3408231) (lf 3408231))) (node (node (lf 810742502000967812) (lf 102258876825640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151028807) (lf 9150612004428334268512) (lf 56630151028807) (lf 56630151028807)) (node (lf 110621361574202983892762670) (lf 5903651740395191353366) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 17046683659))))) (node (node (node (node (node (lf 286725) (lf 98959536488459) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 112155286831144) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768226848774) (lf 9371999954911015813216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 6051252714582900473878) (lf 679987) (lf 679987))) (node (node (lf 109960357789828) (lf 126454307012636) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449485359) (lf 9372062976718496792620) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (node (lf 3326217) (lf 7969885237237047148570) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 15033172032) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 9150566945342316298294) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068054) (lf 7453160222693544607756) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3408183) (lf 891802893555384356) (lf 3408183) (lf 3408183))) (node (node (lf 10805813397) (lf 7379535384781250838556) (lf 10805813397) (lf 10805813397)) (node (lf 140200551866551) (lf 1117021358502264896) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772459235) (lf 7231817312605183361044) (lf 15772459235) (lf 15772459235)) (node (lf 3457387) (lf 882806688343162936) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597575) (lf 94562295316491) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1026938369496236072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 6789032397843495747592) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798647) (lf 6789149499130388987926) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 15435874344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 7822320306140008218676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1679505) (lf 7305676339897124077576) (lf 1679505) (lf 1679505)) (node (lf 3162391) (lf 891800691847594016) (lf 3162391) (lf 3162391))) (node (node (lf 810733704834072708) (lf 117661435084876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 9150593969139103825978) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495457864) (lf 7305631306099873546252) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260743) (lf 7305739406784581795878) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 9150539909450900865052) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 7010501419716539875348) (lf 15369789605) (lf 15369789605)) (node (lf 3449251) (lf 891820484667686980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 1116994970222805003) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8633886968994110799916) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 666607519023661064) (lf 14564270277) (lf 14564270277)) (node (lf 16711884985) (lf 7969822184643240591382) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695889) (lf 136350985551916) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 7231979435594699227144) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 6789149506826970382372) (lf 3211553) (lf 3211553))) (node (node (lf 963870385950048390) (lf 123159932829786) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 1008918473160097856) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570696) (lf 7010528436916257636364) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3375445) (lf 891806189405732906) (lf 3375445) (lf 3375445))) (node (node (lf 123156108132496) (lf 9371999917527620468764) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 828743699055116308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 327691))) (node (node (node (lf 319495) (lf 1144039658134208523) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 7453178234893030866952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991297) (lf 7010483408616565243930) (lf 991297) (lf 991297))) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 963870381587300406) (lf 1499191) (lf 1499191)) (node (lf 118761551593620) (lf 666609713886167052) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326251) (lf 90166262104100) (lf 3326251) (lf 3326251))) (node (node (lf 8043618172539877081226) (lf 810733698323644444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482925) (lf 1117010363385823296) (lf 1482925) (lf 1482925)) (node (lf 52232909938767) (lf 5682272796012252938260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277151) (lf 972881979022753840) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 954862082686615592) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9371999948313946046548) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207851638955) (lf 7969876226739257507860) (lf 129207851638955) (lf 129207851638955)) (lf 13691314252)))) (node (node (node (node (lf 548875) (lf 112159246352424) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 125351036977192) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 9150639028225121796196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023603) (lf 7010483406417541988374) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 11543085096) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 837768491032854580) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (node (lf 3260685) (lf 6272631663363885400096) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 16643981376) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 9371972910223507357750) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 765703199339659302) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 954848888547180572) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 9371864833728054919240) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 6125039689778361270292) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 891813887597920312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 1026943867054456872) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 5534689829625983565832) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712130743) (lf 747680007824130070) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980775231620) (lf 98967589650476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 9150503893848021368884) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 891787497708060680) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 7305739403486046912544) (lf 3293463) (lf 3293463))) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 9371981919621785370682) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043093) (lf 6272631652368769122316) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457353) (lf 828753598283710502) (lf 3457353) (lf 3457353))) (node (node (lf 12819095703) (lf 9150566931048665137180) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 9150639012831959007304) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 738671709057744916) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 972886378545872966) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 123151745286151) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 7896026213243641315372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646729) (lf 6124994647185017716744) (lf 1646729) (lf 1646729)) (node (lf 8523735103) (lf 7969849206241004863510) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 8634112153373526245428) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522516036) (lf 7305793433487435923464) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325099) (lf 1117004865827602496) (lf 12819325099) (lf 12819325099)) (node (lf 1558297154224275530) (lf 891789696731316236) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490133) (lf 7969849217236121141290) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 94562295316520) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8265105231896812109908) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040039) (lf 972858889278455828) (lf 2040039) (lf 2040039)) (lf 12080701492))) (node (node (node (lf 1368199) (lf 1144050653250650123) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 9150539918246993887276) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 6789122469836043321352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3195139) (lf 7305649328194964455450) (lf 3195139) (lf 3195139))) (node (node (lf 1187981) (lf 136351656640566) (lf 1187981) (lf 1187981)) (node (lf 34638307680295) (lf 1116992771199598646) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506477) (lf 7453313358275015016484) (lf 3506477) (lf 3506477))) (node (node (lf 15944730714125) (lf 774704902110019612) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1144034160575987776) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 7231799298206673846292) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375461) (lf 972886377069330480) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 1144013269854748712) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9371981935014948159574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129207784521898) (lf 7969885233938512265236) (lf 129207784521898) (lf 129207784521898)) (lf 15033171979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745089547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1026930672914726952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 9372063010803357253738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135255098540210) (lf 720658410059857942) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1400971) (lf 524328) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 963869282075672628) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 7231871349203642138632) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 7453223284083444187168) (lf 3211535) (lf 3211535))) (node (node (lf 10182981046450943836164) (lf 117661166649416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 900822184887844922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 7231817308207136849932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162431) (lf 828753594659766310) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 1053928081825726492) (lf 6375612447) (lf 6375612447)) (node (lf 1144019321196232862) (lf 8043744296414825070664) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8634112179769926238370) (lf 7010483405318030360596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359091) (lf 972878681964478520) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 900818890580885556) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1144039658134208552) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646791) (lf 6124985639985762959368) (lf 1646791) (lf 1646791)) (node (lf 16577781975) (lf 882787994900496406) (lf 16577781975) (lf 16577781975))) (node (node (lf 253963) (lf 112161729380396) (lf 253963) (lf 253963)) (node (lf 12282405043) (lf 8634031088580233429044) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 74774173057032) (lf 14430150867) (lf 14430150867)) (node (lf 3244315) (lf 7969849211738563002400) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044238822162438) (lf 136353669906516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 963880277192015936) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709622493385) (lf 7453223273088327909388) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244363) (lf 855775194974240806) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293661) (lf 8634085118581622439964) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 7231871355800711905300) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1105931))) (node (node (node (lf 13221601413) (lf 139646432968715) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 963864884029161516) (lf 129205167022243) (lf 129205167022243)) (node (lf 99739700883462732043010058) (lf 7305586267904576503816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114775742) (lf 882787996645490710) (lf 17114775742) (lf 17114775742))) (node (node (lf 1695903) (lf 125356405981236) (lf 1695903) (lf 1695903)) (node (lf 12148170917) (lf 837769590544482358) (lf 12148170917) (lf 12148170917)) (node (lf 119311307530437) (lf 972852292611670024) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 120407194837147) (lf 136354743648356) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550758555) (lf 1026937269984591936) (lf 12550758555) (lf 12550758555)) (node (lf 120410684874907) (lf 7305739392490930634764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277145) (lf 855785088431358000) (lf 3277145) (lf 3277145))) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711983305) (lf 7305739396888977145876) (lf 16711983305) (lf 16711983305)) (lf 12214951990))) (node (node (node (lf 40134926016521) (lf 100066027552796) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 8412724198492798189612) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 7969714090555602108424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3260675) (lf 7453250302382673575962) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 9150485880549023481910) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 666609718046916620) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309873) (lf 7305766427282834440228) (lf 3309873) (lf 3309873))) (node (node (lf 1279038238836817932) (lf 9371720694350722990108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956079) (lf 1117015860944044096) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338081) (lf 675621314274443284) (lf 6510338081) (lf 6510338081)) (node (lf 3506533) (lf 118754638495792) (lf 3506533) (lf 3506533))) (node (node (lf 125906229502117) (lf 1053942375476805672) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 9150612001129799385178) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 909808495971876884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 15435874315)))) (node (node (node (node (lf 1335429) (lf 136347495235595) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1117004865827602472) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 5903588682303826657288) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147447) (lf 7305649325995941199894) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 14362001448) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622121) (lf 1035926877187342388) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101173961) (lf 747672312316477448) (lf 15101173961) (lf 15101173961)) (node (lf 3326223) (lf 7305658338692754096160) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1116994970222854202) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 6272613637970259607564) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195205) (lf 972868784883105830) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 9371846795140289593372) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228129) (lf 9371909869724328706120) (lf 35738356228129) (lf 35738356228129)) (node (lf 1603336999258325028) (lf 720657310548230164) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539315) (lf 891817186132803646) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 100059853537291) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 810742495222071340) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512009) (lf 7305577260705321746440) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 7010591492808599076886) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 123156845821996) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 9150548929844295155764) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 7453313342881852227592) (lf 14698602707) (lf 14698602707)) (node (lf 3440925) (lf 7969885240535582031904) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513972) (lf 1053952271081603136) (lf 16644513972) (lf 16644513972)) (node (lf 9150593986187843240136) (lf 6789149493632830849036) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3440973) (lf 972868785286086694) (lf 3440973) (lf 3440973))) (node (node (lf 88521290514576) (lf 9150611967044938924060) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235342531) (lf 8634103159368411021388) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 747678908312502292) (lf 16577781959) (lf 16577781959)) (lf 10469212167))) (node (node (node (lf 7231862348606289805445) (lf 1117010364661170262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 1053936877918748716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 5903651732698609958920) (lf 120410416455883) (lf 120410416455883)) (node (lf 1040505) (lf 6051252716781923729434) (lf 1040505) (lf 1040505))) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (node (lf 12416622741) (lf 9150422830154240180278) (lf 12416622741) (lf 12416622741)) (node (lf 118761551708356) (lf 5903624713299868942348) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162411) (lf 882795691481890852) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 1144030862041055296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 7969885229540465754124) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473755) (lf 972878680487821360) (lf 3473755) (lf 3473755))) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 9371972926716181774420) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 7305766418486741418004) (lf 61030076604459) (lf 61030076604459)) (lf 524299))) (node (node (node (lf 9740205152083120300038) (lf 116558702215196) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 9371972904725949218860) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 738665108900970504) (lf 112713566560397) (lf 112713566560397)) (node (lf 3211529) (lf 7305739400187512029210) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 13690830912) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8265096208204882935862) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 675616913140924428) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473717) (lf 7969876235535350530084) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 9371756723147742019612) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 1117018059967332416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 6272586620770541846548) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 855785090578890808) (lf 3457383) (lf 3457383))) (node (node (lf 1026919682631049378) (lf 1053944574500093992) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 6789095455934860443670) (lf 974931) (lf 974931)) (lf 810733698323546123))))) (node (node (node (node (node (lf 548869) (lf 100059182333963) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 116553870213160) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 9372063005305799114848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 6125039690877872898070) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 109960827576454) (lf 128653330300956) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154468903) (lf 819754092523339828) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 7969732104954111623176) (lf 6375989323) (lf 6375989323)) (node (lf 3178765) (lf 972862188216320026) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 15301640256) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 7969669056758351577100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473719) (lf 7969903257133114802212) (lf 3473719) (lf 3473719))) (node (node (lf 10805813389) (lf 9150422815860589019164) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866543) (lf 1144042956669141056) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (node (lf 3162479) (lf 882806689416904760) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204363) (lf 900814492802809900) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1117010363385823272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477229061188665352) (lf 7231754255613330292744) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 17114800375) (lf 7231871356900223533078) (lf 17114800375) (lf 17114800375))) (node (node (lf 7526974222789667537028) (lf 15704342568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 7896107282434980642868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843401) (lf 828737101985349640) (lf 1843401) (lf 1843401)) (node (lf 3211543) (lf 972865486348222496) (lf 3211543) (lf 3211543))) (node (node (lf 954848892909928580) (lf 123158993305676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 9371954898024021098554) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498056) (lf 7453205258689818394636) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293511) (lf 7453313359374526644262) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 9371900838335818137628) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9371954905720602493000) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7231862348601457147924) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473785) (lf 972885277960503364) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 116553870213131) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 9150395803058917769260) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 5682272789415183171592) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905708208312) (lf 828744801116946454) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302667) (lf 139649520484396) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869924) (lf 8634103146174271488052) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 7305766411889671651336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244321) (lf 7231871364596804927524) (lf 3244321) (lf 3244321))) (node (node (lf 963870386419851398) (lf 136354072559706) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371814563866) (lf 1026932871938015296) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454554312) (lf 7969759128750899150860) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391829) (lf 972870983906361386) (lf 3391829) (lf 3391829))) (node (node (lf 123156108116112) (lf 9372062967922403770396) (lf 123156108116112) (lf 123156108116112)) (node (lf 46734143692867) (lf 9150639015030982262860) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892581) (lf 882786895388868628) (lf 1892581) (lf 1892581)) (lf 1138728))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 9371864818334892130348) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 6051252706886319079432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 794689) (lf 7231844337501482516506) (lf 794689) (lf 794689))) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1008906378532094006) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 6789068428839538032652) (lf 1761367) (lf 1761367)) (node (lf 3375405) (lf 7010591500505180471332) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 1026906483658653724) (lf 1286173) (lf 1286173)) (node (lf 1482909) (lf 1008926169741606976) (lf 1482909) (lf 1482909)) (node (lf 69825364451415) (lf 6124994653782087483412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3318163) (lf 104459913379888) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 963869282075574312) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9372062998708729348180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772434634) (lf 882786897133862932) (lf 15772434634) (lf 15772434634)) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 117656804573224) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 126450682822696) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9371999957110039068772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 12080021544) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 900818886352961588) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 747672308155727880) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 738678303040503840) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 17046683712) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 6272586616372495335436) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440955) (lf 6789167522324991524902) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 1008892084880932892) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 8265096218100487585864) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 6272613642368306118676) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 891813888671662136) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 1053936879865249836) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 5682263782215928414216) (lf 13490512069) (lf 13490512069)) (node (lf 17114783975) (lf 6789167513528898502678) (lf 17114783975) (lf 17114783975))) (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 9371864822732938641460) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 909801896485978120) (lf 5839167571) (lf 5839167571)) (node (lf 3326231) (lf 7969822190140798730272) (lf 3326231) (lf 3326231))) (node (node (lf 954862087519248516) (lf 125358553464916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023593) (lf 9150639005135377612858) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509769) (lf 6789140486433576091660) (lf 123709622509769) (lf 123709622509769)) (node (lf 3490121) (lf 7305766428382346068006) (lf 3490121) (lf 3490121))) (node (node (lf 1318945) (lf 9371927859933582409756) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 9372062992111659581512) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365607) (lf 6272640663966070390804) (lf 61029808365607) (lf 61029808365607)) (node (lf 3219847) (lf 972888576495386698) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 123151745286155) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 900814488306450476) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270217) (lf 675614714117668872) (lf 14564270217) (lf 14564270217)) (node (lf 8523604031) (lf 855766398881218582) (lf 8523604031) (lf 8523604031))) (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (node (lf 12416622771) (lf 9371981916323250487348) (lf 12416622771) (lf 12416622771)) (node (lf 1531272257522515988) (lf 7969885227341442498568) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227943) (lf 6789167521225479897124) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 128657893703776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325083) (lf 1144026463994478656) (lf 12819325083) (lf 12819325083)) (node (lf 1558297154224275482) (lf 972854491231944716) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3539285) (lf 7969885246033140170794) (lf 3539285) (lf 3539285))) (node (node (lf 3422871587) (lf 900814488306286632) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 8634040113371674230868) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892553) (lf 81371242823700) (lf 1892553) (lf 1892553)) (lf 12080734260))) (node (node (node (lf 1630343) (lf 10469310492) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 9371900847131911159852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 7231844327605877866504) (lf 1679437) (lf 1679437)) (node (lf 3219847) (lf 6789149501329412243482) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 139650191573046) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 1144014369366474806) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 7453151215494289850380) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522861) (lf 7969822192339821985828) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 7379472334386467536924) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1026943867054456896) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 7305586274501646270484) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391845) (lf 108857959956528) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 837769590141796392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9150639020528540401750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207784521898) (lf 891794096388620308) (lf 129207784521898) (lf 129207784521898)) (lf 15301640203)))) (node (node (node (node (lf 1106053) (lf 125351036780555) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1053952271081603112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 5460866824533992112136) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 13422362664) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 981883680853590068) (lf 12819226791) (lf 12819226791)) (node (lf 13893214409) (lf 7305658325498614562824) (lf 13893214409) (lf 13893214409)) (node (lf 3244303) (lf 7969732118148251156512) (lf 3244303) (lf 3244303))) (node (node (lf 10182981059645083369476) (lf 119860189937736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 1008908577555349562) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 7305604284502109274124) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309887) (lf 882796790993518630) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 1116978477548437532) (lf 2080595991) (lf 2080595991)) (node (lf 1144019320927797406) (lf 8265105225299742343240) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 7231844334202947633172) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 7305793463174249873470) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 1026919677798285323) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 1144040757645852712) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 666607514862911496) (lf 13490512009) (lf 13490512009)) (node (lf 16577781943) (lf 891795194289455126) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 9150539922645040398388) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 7010591485112017682440) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 7305793446681575456800) (lf 3277083) (lf 3277083))) (node (node (lf 10256777044239291965446) (lf 139652204838996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136351858475188) (lf 1008916274136809536) (lf 136351858475188) (lf 136351858475188)) (node (lf 136904298930389) (lf 7969732107153134878732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260747) (lf 7305793449980110340134) (lf 3260747) (lf 3260747))) (node (node (lf 10625612834976808796176) (lf 9150593952646429409308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7305658332095684329492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 112159246352395))) (node (node (node (lf 11074183301) (lf 1117002668079775816) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1008900880973955116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 7453160220494521352200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114775742) (lf 7969885235038023893014) (lf 17114775742) (lf 17114775742))) (node (node (lf 1695919) (lf 126455917625396) (lf 1695919) (lf 1695919)) (node (lf 12148170901) (lf 8264979114614571089974) (lf 12148170901) (lf 12148170901)) (node (lf 119311307530389) (lf 972852293685411848) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408169) (lf 7969759141945038684196) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1035944469373550656) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698561738) (lf 7305766414088694906892) (lf 14698561738) (lf 14698561738)) (node (lf 3342681) (lf 882806686598234160) (lf 3342681) (lf 3342681))) (node (node (lf 15235063971) (lf 1026915279751708712) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 9371954912317672259668) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040009) (lf 7969822183543728963604) (lf 2040009) (lf 2040009)) (lf 12482723851))) (node (node (node (lf 9740061023700435124228) (lf 102265050841116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234445) (lf 9150593961442522431532) (lf 11611234445) (lf 11611234445)) (node (lf 182524098150412) (lf 720650714552205320) (lf 182524098150412) (lf 182524098150412)) (node (lf 3318163) (lf 828746997589999642) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 8412634131997808754742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 5682272791614206427148) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375413) (lf 7969849213937586257956) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 810733699129049116) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 1144037459110920256) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272225) (lf 675621315348185108) (lf 15101272225) (lf 15101272225)) (node (lf 3539301) (lf 7231979461982978293816) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565637) (lf 1116992771199516712) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 9150621008329054142554) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503584176538449985582) (lf 972858889681436692) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 16644104312)))) (node (node (node (node (lf 1597573) (lf 136348770959400) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1026937269984591912) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 6051162634893771505672) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800679) (lf 7969732112650693017622) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 14630469672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 1053941275965259828) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679561) (lf 765686706665242632) (lf 1679561) (lf 1679561)) (node (lf 3178773) (lf 7969741125347505913888) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 1144016568389730362) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 6789122472035066576908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162439) (lf 91266847473702) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 8633995046589074866204) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 8265123239698251857992) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 720657311621971988) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 7969903271426765963326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1144014369366392843) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 7822230229749414133804) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270277) (lf 7453151213295266594824) (lf 14564270277) (lf 14564270277)) (node (lf 1693419988264353848) (lf 7231952421693516349462) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1187975) (lf 125355869110316) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 9371909858729212428340) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 7969822176946659196936) (lf 14430134467) (lf 14430134467)) (node (lf 3490077) (lf 891800694532128800) (lf 3490077) (lf 3490077))) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 1117002666804314176) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638600) (lf 7305658327697637818380) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3457357) (lf 972868786359828518) (lf 3457357) (lf 3457357))) (node (node (lf 1008894837821505680) (lf 9371972895929856196636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 747678909386244116) (lf 16577781927) (lf 16577781927)) (lf 10470088732))) (node (node (node (lf 1105927) (lf 1117015860944044043) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 1116987273641459756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 6789095448238279049224) (lf 120410282221763) (lf 120410282221763)) (node (lf 1040481) (lf 6125039693076896153626) (lf 1040481) (lf 1040481))) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 900819985864589366) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761551708308) (lf 6051198665889813790732) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195179) (lf 891802890870849572) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 139653681234026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532085) (lf 1008923970718318656) (lf 1532085) (lf 1532085)) (node (lf 53332690034775) (lf 891789698342109196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490139) (lf 101161378447408) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 1144008871808172072) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8634112170965712289876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 7969849205141493235732) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1138752))) (node (node (node (lf 79174032212100) (lf 119857237147676) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 9371981911925203976236) (lf 3288719403) (lf 3288719403)) (node (lf 13758931085) (lf 6789140484234552836104) (lf 13758931085) (lf 13758931085)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 14227767360) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8634031089679745056822) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 6789077436038792790028) (lf 135804116066455) (lf 135804116066455)) (node (lf 3506485) (lf 882795693226885156) (lf 3506485) (lf 3506485))) (node (node (lf 10537361557) (lf 819740898383806492) (lf 10537361557) (lf 10537361557)) (node (lf 96114251527134608588390430) (lf 1144039658134208576) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 693635709696950292) (lf 7181475939) (lf 7181475939)) (node (lf 3539303) (lf 7305793459875714990136) (lf 3539303) (lf 3539303))) (node (node (lf 1026915284114751620) (lf 1116994970222805032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 9150621011627589025888) (lf 56630687883331) (lf 56630687883331)) (node (lf 974899) (lf 7231817313704694988822) (lf 974899) (lf 974899)) (lf 85766202163211))))))
set_option maxRecDepth 524288 in
private def p28397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21a053c091014d029604880a481570244055414580d605120a1c06b0285020e03480829f87024c7e14161812605820afc09302bd058e0498162882301bc208441380de104a206c06f08193fc61dc8ff0a0eb03c483a4fe7809e3f9a7dfc06d1f7d43c60d2904d80d641320a7c08b01f205a40a750ef8b2200ca876c6fd0dd71e4c375508381ca420a875c06b034a0502151c28301ce0e7c15150e98aee070220ac06f0829439e32285448e2f1d9c38b50e5846208d4657503b8c16195a39dc7190e751ac63d686b08da70a04070903b04ca1b4a871c0f7026143860e881fea1bf01a402680828d33197c4cc408180d2020205dc699017502062978080a0c7418c05050dd887a020a86dc71f0cf543663598720a19b01b421a90cca1af0eac8635067a0ce02ea86ac7210e671ebc3994469812e11a2349c06101761a4c3d6867b00f600143d850d38ca215ba834c0bb20d204ca236c09708d94346178904aa19f00dc050469b81761a6c3b3878f0bf11a5e05d86970cfe01ea866c5c108251a7634e80baa197136c2a350c980c204ca863c5dd08b5431634980baa07b098415247b1a07a084a3cbc7b10f2e181a369c09d0d1f1a3c36949ef86e227ba7f7c0571fdd430e030822f007601da860c0e304660a0482550bf8cce06e285ec39f055141de32885f8a097018483b87670da608440078005209541de03086830d5a41da833d067042942ee328837ea17341ac35a46e38ece1b8a394c7190e5142de8109096a0c7418c05d50b580a609d4859c1d303f51a5634a80baa163074482e50af80c2037404e8079215b19fc345424b8682092a855c4b30abe153a854c08d04951c363d8870ca14f01840718191036e04c4852d06b0d8d40ae034804b2055428e322833c8d1f1d9c34750a185be0cf284fc371211524ce46c89330222221a36cc7930db130163338c04a13b1a6c05d47478f621d1a84dc2af059142661578344a12f0abc1634c158cca3052350c6a10f5e19f233bc0e90ced40ce06080c7206542560a6908b855e422a36ec7ad0db9424e3328a60a00b0134802509180d203c422680868d9f1e7c367508f8d8e19fe3cf867ea10701941199082a11b018c05d90690271422e163901b06891c2e3d9870aa11303cc843c577038942165c2865d170d420e01c80768d131ebc3445037a06e0a92840c59b2083181c820876c8dbf1ebc36f5067a0ce1b3a83cc06520f141fe0c7816b20fb02ec04f90638d261eb434346cd81c209a4152467781220124052466b8d9a1b4c33586770cf61c9c831507b8d2e02ea831d06300f51c8e3cf8722a0f3073410946a9875613c4203467380c6039411e80bb0d261a5c33586730cf61aa483bc077000604c283ac04d1fc101fe025807ea0e7012c7fc5071812e41be24880d8a0db41a405d5065a0ca02ea835c79f0d5141a635490678f3e1a5a832c6991fea04c237ac6770de9418e00384028d4b1eb4352466f80c619ba830c0630076038c82fc077206b02ec81a867aa0bb0a5c03682fd04411ade3c686b6a0b710ac1f55047a08e1b3282cc1970261415e14b8314a0ab1eb436646b38f5e1aca38fc7ad0e3d414e05d86b30f5e1a52828c6b70f1a1cda827c6c3037119be07d80bb0d261a5434b866b0cde19cc36186b30d5206e40a8855f0265413607e81408d571aac3c686d0a09704c403b90498d4a411e3d6867aa08b1b14821c7af0d4141063d98794840b0254102503f8cee1b4a3c1c7b10f0540f636980bb0cee1a6a102c29504b507f60fe801d0409111e223808482cb024c0b2503b839a08420b2c10502c940e6151903781761bc481ac7ad0d2540ce02880a4a06301b414b81d1044102160348084a05f01b414b81d1044540b600f803103f53f560278fd4a05703bc03f4393812605921c8c39301a60e42814c0d507291c261ed84dc8cf319e4384501ba0361c2a813c52d0c8d40960ed81dd0c29408e0a68170a0431e8c37cc7b10df1407e07981c2a03b075401947038f661c0a80dc7b30ded406625884ce8d7b1af43a4c7a50e91405e3138654a02b1d7c3b587128eb31ecc3ac50138d7a1bee3d286faa0230a5412b500f85260962310c62106e60bda806c511201712bc2665009803600bc1f4500783a609cc12b500580d2113c0424fdd87723f72801c097092a0ee4236500181fa04922dcc5b90c293ffe092802d04011c563d687149ffb031406a81be9ff701bc207863508193fe603480ef01013fde3928ff58f1a1aaa7f9c40f03af16e42de861483ab07540eb86148a0718d4281806f092a103a7f8c06f092a10327f7c2df02493fb632285469fd701a4079844b01013fa6304860f0a093f9e0778069088e02023b0c7ad0ec13f9607e8126838f02fc06681c28383071c06081c09fc7297c1b08b1c9fc301a422680829fbf189c3234fd380d23f4a7eec097092a1192284c5090c16140a7edc5050a0618d47ec4fd1812e0ecc7e84fd989263f5e037842b0762103a7eac06901e23f4e22180809fa311e424884649f9f124c21b840c9f9b07e40f980329f97076412b4fc98f461dbe3d8876e9f8f184c30581a903560c4a7e2c4530aa13f0e08681609f8312e425d80329f7f076414982289f7b157c259854c9f773eec28b8519166d3eee59a852116bd3ee65b28b750a2a2cfa7dbc20b064608fa7dac3fd0841) (q (ReplayFast.packedGroup 6 0x77c0f08614a3e7023413f909ca3e3074411151ada35a0da4053466980ca072433451ef89120eac2d88406a3db16c420251eb81f641a28f4c08f090e1daa8f3c0e101ce30720f7c22f039207ba8f2c1ab06b2057a8f1c5db04b147860e9825687ff03ec0cb80630d2a41ec846866d0d9e0ffc10b51d980d647628efc57f0b3d477602d830aa3b7149c3ab8684a3b301bc28451d785020a146df51d58a9611528e9c057025543e602290f88bef17742fb51d1812a0a5406c46a1883e132c3508078a39f03dc07d8cda8d431a8408a51cd84f207ea834c06320d1472e13281cd2151472602d8032a38f16348e2c6370c29470e13f81cb04c609328e0c1a9020a05221f8c49507e141b60c8906d026d46fe0d58359052a0e3a8dec359202146ee31683310c8d46e6294852f07d10ba679482e91c5546de2be859aa36b1de43b650818afa42028d9c4bd0ab104be07f815e825304bc00d81288e1312dc38451b1896e13728d7c53723510fc61dc840e87cf0f9c00f83f0a35b03b405451ab8e020b1a8d4c4b709bd469e3a3876f0b32180426645538ace154a8d2c4b709c50d1e1b88346a34718e428551a18c720c4a8cfc4b509c1467625a84dea3370ad4171519987be16aa8cbd01b21351c3e3a4870ea32b16142f35193852a0e528c8c5890b0e00ca8c7c4b70aad46363058556a31704440ba51898e161aea8c3c2530bd11cfe39f875ca30b0abc1a45183811602240b9c1b502e546062588550a2ff01943938723207e41ec0058212a2fb023c244876aa2f7006c0fd517980aa029a8bbc2df00ae08028bac1970336066472751738806436c03d517180c613c43548ff7027145be01f806301be45ac3c9916d8d4a1a1a8b5c16f01390df6141839f06f945a62c585e6a2cf0a0c1cf909d0e2e0df27b4c0e108e2010c8314d2798e63db420f8f6898e7106c20e8f6a985730ac63980dd1a4d30ae07180df1855459602480a6a2c706a4082815ea22f027488b81b89fa7013c7e9516189ea155a8afc1a9028145760ce82f10261456e2d483eb07de111426f5159897a155a8abc0ff034605dc0af515586ce07f28a9c44b010d43be2c990eea2a318cc329514f877a0eec30a514d86ce049a8a5c493081d45262268086a28f12d426e51458866104a8a1c4eb0265411e0e490c3208e08428a0c027028144fe0168124a27b18c432b513b80f244e6856809ea26f174419e513585ca0d841c75133830a06f2898c01b1fc1413e352904ea25f034c0de512d81ae12aa895c54902a544a60d381bca24f0e9c200512589ce050a891c0fd0291448683c911f8daa447638c85f4a237050c017840ca23306e404f91178d121b12185d0c707d90c0e18583030c2944562c285eca2271a8c3455111a11e06e2887c2af0685443633381b6a217191419d510980620802883c493081942fe85f81b685a30b441005105892612aa881c2e50669440601883eaa1ff07540ff50fd89e204e287dc76b209d43e62658114a1ef062405250b9826642e40a850f589fa3fca871c3b1081d43761d8842f07d9435e2d483eca1a70cfc1c750cf81da11fc05450c987620fb283bd0770d05431e1db83b50c29431603b904920b143063188652a17b012c7f050af887a437a83fc0f309550c5e18b8142a0ef1bd41524fef81fa3fba18bc63906210c3e187860d062d419e24790768cdf066c33746d381121b4a831c08920c51ec603287b0a0c301948334fff81be41fa7f9c06f1fe519ae033866a9f73064483045038a061412125c08d04951ece14190bc8f5f023c86347ad811e435a3d2c48f21a51aa624386a88f3f0224857479d80ae3ffa3cdcfbb1f711e4e0c890e28f2301bc86e478f832243223c6c19121811e1e04490ce80f7018403d407780c201da03cc06100f101f6030807c8423019410840a181120282126c08d04990546045815082a7022c0a9440380ce100a04ec0890139115e04784568803019c200440780ce101a202c0670809085e032821684270194109421580ca085209cc063027104ce0318132826b018c09a413780c604da098c06302611156047845488b3023c22c409f8112027a22dc08f08b501fe035807e8ee31e943b846718f3e19c23a9c79f0ea51b2e3cf86ca8d471e7c351476b8f5a4312334c7ad0cd11cc63d687868e371eb439847018e361c02377c71b0ddd1b6e38d86da8d831c6c360475f8ed61d7a3a6c76b0e991d063b587408e5f1dac39746bf8ed61afa3c2c7930f091df63c9877c8e7f1e4c39f472d8f261cb23b9c7930ee519d63d986748f031ecc3c047798f661de238cc7190f211da638c87688eaf1c643ab47678ece1e3a3b2c78d0ec91d563c687548d931e34364466d8f5e19b238ec7af0e39181e3ce86068f331e6c30347958f32181a33ac7950c0d005633a80148ce319c400a466d8cda0052334c669002943ce1a0819905120df282cc0fb00c641620a7c18f029d433624990cca04f18ac813500f812a403a808c0952021401e04a90069f9f01bc7e74465812e1192056c091015902a604880a8844301b41104467812e119a235c09708d508a60368228844b01b4112422380da088a113c06d044d097e04a825e84af025412b4259812a096212dc09504b53f2e04a8fca84bb025412e440f80de103a0a0c06b0281051e0358146829301ac0a4408780d2) (ReplayFast.packedGroup 6 0x1b4035805f004a005c9028df71b7a35d46f385772372435c6ce84791b5a038c86187b522b237cc01d81c90cfa4a4c1d58d8901f619b26cdc16b0f7d310e0348c429b2316c4147907b0e46101c00883af075a423417a82ef0c7e19d43d04d8f8e4a1c8c7fa907b001204ca6bfc2e1024a0da40fd4d7785ba0cf26b8c06d00d63c747b58f751c723b8c23c848d051e3dc40478fb89ad30a348684d678b5245da615cc2b045e08e478e4c2b9d9a20be1198ee28e7311ec676468f81a202fc255846f00da005c011882f1b6a37a46e3848d0d1e1ce46f1847b19d60d8c1b0835f0112071c6b3826903f6369a39cc06d1b6a16c4147848d01a202fc255846f019e008c1d587390bb617749288dc28d1f01b46da8de90b620a3c246846f019e008c3478de307561ce42ed85dd04be370a347c06d1b6a371c11980e51bd20a3c23780cf004611ec67580891ae2095c6e1826520f21a3c3c3482f88de11e423f8d69105e35dc6778df5011212346154d779ad2023c2428c2b9ae249bc6154d71819a02fc02f802104c20da40af81c31ace36446728dcf1afe00dc1478ffe9acf01ac02f80e504660a0481b82a50de61a243c38cdd03223362417c0cd017e01b4035805f004236c46b38db919c203948eb8485006e20bc130836920c6057c0e181970322397a417c06d1b7e36e4067802304ae17ac6d782650bba20ba6b4c0cd017e01b4035805f06c60d840e18c2b1b1a36c46b38db919c2038c0c891d7011e121401b90631ffe09946bd83551b5d30ae035805f185635dc6e78d9f1bea33d40728233050206440478485006e417a615c06b00d2017c2468d691856366c6b88dcb19de06441198089006e4a8a6b4c5b1051e1234067806b00be008c04783ab0e72176c2ee82591ad2338c6e08d8f006e03741198191254701dc33f923e855311bc037806d00d6017c20d803d1e4a39047568f59051e038c0c880770cf619f4341917d0d121bd47c482a908f606d404f8d54a1af009400b90d6a4db49ac9365259a4b2003420352a180de01b49318f24a53f0334010801702fe48e41af812ca53b022401b809f0d161a1c33f906b0ed601dc1048130a22705bc8894e69a53a39a40b68d24a53b05bc0b48d16a537118c2f3529985e20a3483652978756115294ac19723d54a4e066802102c20d8c1c95291819e03341cb528f85ba0cda62ec1eb212d307660e8c31182e05ac6174c1da51e30740b68c5ca51f05bc0b48c1aa227027c8898114a51b01a40358c51032e064462f8c6d02f6071a945c28f19854a26009800522e54a1e2be8598a4cf18b41989266a50b13b470b528380de01b40348c9725033b2411c8f18a4ff08ac1178cb0a4fb46ac8db527b80de01a466b85b1199d49e615681eb0afa46dc31290408fd71fac3f085150fd149de3168646a4eb008400b81270d570d9c0954139842e1aac09c5271a4e21faa939ce61213549c633387daa4df033405f81c48fe71fcc3f083fd0fd149b6036806919223c5411c8ec4a4d708cc1178ed8a4d308cc3e1526780da01ac15a83148f9b1f343e183290fb549960378069197608bc775526380de01a465d926184663d6292fc0170046080492ec36503fd204e28c85171016129c409525b9fc20074110437d83260df292cc28122fd495e14087b08cd719ac10952558c1e184c0f1525384be49461b08258a49f06a427c8142a49b0e9c20c8400a4970a3c10942a180920a82223c04f088d138600f8025005600c47e084e0a49317048f85247911221e41958872a48b035406281c4a48711f41d98464a48318cc32a523f850a038483d523d820612dc093473988ae17d43b38738a407152c0a9511f8782185288ec287042d117622e9158854303a4041424d80ce16c404785dd039a093488f8212849b0a84126911d0dc90a8615092030be948ee1f280570b5548e60bf812e8ebb1e143ae492f91aa220c088892ea46f01b4111802901b148d63178652a46712d4918c6390c2948be0258084a45b137c27284b907d547fe2bf85988bfb17f42ff91fea45712f42ab83f10a1548a61e58598a44f118c24052258e821dd2127c585049e17a2911c6390a0148860f4829f04e1487e02a80aca43b3e1c661841b1f1d486e6488f2308363c9290ccf0f1e4e177479652178afe48562cd91aba3561dda78fc5dd1e3d484e3178654a42307a42d0520f8a62360a906cd1104ce39aa8fec20b1cdd34866c98d8102d6339a687d1fd0dfd33de6878d21068233da905c59b24131dcc37e5207855a0b22902c5292339480e3b3909c9e97362c0b58cde99ef02440498cf71a41352e13382631a953b6e69882651db5347604b80930ab5343e04a8d0f1a3a05ac0b68d8e9a3b343c048809519c605a468e454d88a61532789c52d2339359604b80931ac938c612484531e9638c41788f12a40315fc12484530bc547fe26782c91cc31c043a74d65896e157267bce6105e235946fd816f19ed45060639140a3f700dc03b4e618122024c72f8d7b02de34326efc7730b3135f60f491b69a1f024404a80931a1e39840b78d7c9b2b15fc2cd4d218122024c689cd211a2535666ef816d1ab134868fd8d9502da3482732c70d0e09344e6898e64a3fb1d342674d838c56191a689cd8302de344a8fdc16902d633a28fcc29303b2088a8fbd049026147d602a80a883bf))) (q (q (ReplayFast.packedGroup 6 0x33b40358d6f1856038c1b58dc9046635d4868816b1bba0d3c6c347bb80de01ac6b78c2b01c6033c06683611b9208cc3c690d105ca0e3c6ee4739819e01bc02f8021002e008c6cc8ead0c8a35b474982dd1b8208bc0928dcf02ce0d8c9478d251d4a095c17286d31d410aa6347866f082e0aa439c806f24de142c6cc47398d1e01bc9378eac8553034405f841709561efc01e868f0cde310c037805f035e038c0ca8739254201dc7c782a90cf6123c14787bb0ed51ce60ca80e301a202fc255806f00be142c6158df11b92123c11980770cf647a43b58deb01121ce26bad11100ed35b632290a0987f09a405047bf80de0fec3478f7f0cde378420b850b07f61a3c037866f1efe378428684170842191439687f70f4e18fc25186650c361efc480450b8c8a142c2a2468f8836310c24583fb0cde01bc036806900be35b40cf84f10d1e3c8c90e8f570b6203941199259206d1a3e62184170cde0fec20d8c3f1ada13c4251868f0fd2142e037806b0c8a151c26b850b0c724a3a6b9c5690ed21aba6b6c06b1c7e36e46b64c3f88360fec3378c431ae636e461f4d7380d635b42788d72987f30fc20d83fb188601b40358e3f1e4636447ab4c3f88360fec62184e7187e35ce245806d00d6017c6b68db5033e378c6e38ceb011240da61fc66f082e1efe06880bf1b6212aa1fdc417004a005c61f83eb0f7e0fec20b87f287f701bc035866f082e009400b8c3f07d21354285863922160fea61fc66f1b3a30fa6b8c06b00d206540cf8c48987f128c03487bf082e0f14621806b187e13c43478c2c987f310c3df8417078a1a3c61f4c458b5207fa61fc069091601ac6168d7108f211fc0cf8c3f182e01a40368c3500be311461b91ef0e4648fa6b8c089011e305c23e8c3e9acf084416291029abb05ec0de4c2b80da01bc6db82811b911f96037806b0c1e182428547bf87f619bc20b8c2b1b3a01bc2bb80cd017e00940108017094646b41f48ced0a6e35d43f28d070f7e057c04d83610f91341e1b3833c985719bc20b83fb01a202fc2558d9d08f23fb426a855708fe4a4c9378d7487f7105c621806f004a005c61583e908f20fec6ea929f00de4a847c48e7d0ab6152c4084cd78e9e1c0416643fb80d219bc1fd8d9d18710fee1fd8c2b24e90fee20b8025002e30ac1f4847f08de310c036806b00be35ac6d98ce7033e00dc06e90d71b4608bc1fd8dc4985719bc621806f00d6136c6ea8d6b0916067c2788c2a988315dc9374c2b80da36cc0358d6b00d230e402f87b5206e371242cc7b91976107c7bf47b9883a106465c466f988601ac42c8c410cde1ee420e8c2b1b5e35ca615cc430f7213c442c8c410cde107461591d91b5e335c6e64c2b80da36bc6dd47b998862164620866f00de01b43dc8daf1b6d1ee66218859188219bc037806b0f7236bc6b747b998862164620866f00de1ee46d78dc88f7321641198c43188219bc8ec885b00de36bc6f6466fa3b2033c066806f00da01ac87b87b91bda3db472b8f3b1f5a03941198281033e123c6518ebd0f1a43441728f9b071e0d841a6834f1b9e3d3c7428d5d011a05ac33747b9882e476487b80d1017e12ac20d868f194635c4683848b23b201b403580231c563ce479f8e9f09e2359c14287b918563ee47664d0781ca106c23791d900d6017c01182331b22384c72981951ace11fc70f8d0700760fea6b8c41b00de01b40118d271d4e359c6158d70a06f039411982810ed641a433d800300ed310642c806f18864764036806b18823e2c7228f291eba36462788cd78466203a620c06f18864764036806b083a3904792926310b713ac40748599886476420b806f00d2216465d8cbf09d2106465c90f700da01a4648806f1976009400b84a307d640dc66148599882310c8ec841722661fac8ec806f00d601a46588ccf18b2122c0cf84f10f7201a40368c9b00d631640378ccf00be328c66b927b18ea216407385cd1b22216a899cdaf1883310c8ec841700de01ac0348c3d185a31042788419187643dc034806d186a01bc61e8025002e128c1f58c45206f171c81b50f7882e1faa81bc5b110b13706010801706ca37027ffc1cd0f613dd60f682cd1ee348242d04f6b850e41e26bbc5d11aed37d66f980e500de01b47648d3f007609a43c390ad00ed37ce11992829b5f15e4651c021002e0b740c281249887310c9388daf194537be6318de986c2057a6f1c0bf002e46b21fdc281039209a41fd4dcf817e005c87b43fba0c602841fd868b0d9e084a6e5c22b24ad370e0108017024936fe06780690046098412b8dbf183e098c6104dc186d204926dfc26504d231ea6dec267193d328e06680bf226615e2630c0cf00d2008400b802305ba49d409284db06d20d8c12b8ca287ff0b740e68287011a01ac0348021002e04ac09284db18a605fc9478c6105ca0ffa6dcc6451aed36c629492749b5f310c93892750a6e367e3fb86650fb5367626d9274988701bc6218dee9b3711fc8d64d7580de361c6cc818b1b3633b2621cc430836105c6ba868e9b1316a492f4d75882e310c20d841d1b3e01b4035805f1bee36f46ba8de70aee36740718db108de11e46d78df31b1212141d592930a92155c22a84d50e6a435c33f90c31b5936c6012801707d61fce2e387f29b5f03ec0c880e308de11e423f8df319e612140b5929c9b3f) (ReplayFast.packedGroup 6 0x356c0cf91e8822f005c01190d70b52080426482c5022d1b4e072803900de105c036806b002e008c714823300ee19f434186890dea1b2c68186d308de02841308269188a3872369c06b00de01b47148281004a005c1f585a9054a09a470e46cb817e005c6cd41ef84d2072414085af0d161b2c3678d6703dd16be134809c8acb01bc0358e1d1dea03dc8ae41139882044a17ac113049a0bd402043c78c8a367a17ac06f019e0334036806b00be310469380e505ea395c79d80f721060a0433d86a50d6245747cd85af1f563a140cd808b20b21dac09982e50aca0e3c19f815285eb01bc036806b083e394479b80f7210619ec352806f00d639440368f3722ba3e5c2d78fa51d02066c8a1411380de0bd4752804100de01ac17a8e1101ee01b474e824d019a008484182810cf61b74352915d1d66044c0b383c71a4a39a48f2815f1d420cfc8e543c78082093417a806f0226059c0368e9d21061a0c37a82810466039405f8017207a0292089c06f00d6384407b806d1d3a420c33d867d20861a240728039082e017c08a811309920b143dd8eb707920f1c04f86d31a4a3a8485a8e930cd2023c3db847b1d751eee0378025002e0fa4237847f013e34923cbc4c902290a1e037802105020a341438f6323ca3d12285d083050240d21ffc0cd017e008400b81811bd2029217ac06f00d60bd40c881951cb10bd620b80d1017e0ffc255846f049a01040718039019e0334037806d00d6017c00b802305ea142c3cb8e291e4a34fc78c816f0d6a37d40db868b05b60e7c83581fb1e5e44d43c9479780de01ac3dd92a1046608bc39c8d4d1c6e1e5c92f82db04c21744881916e8f77038c01c80cf019a01bc035805f00ee19ec33e86830d4a1ac434486f50d6a340c6a687930f660b946ab838f069e0cfc0a78d168f2f01bc3958ede85eb09343e192a105ea1ce66f9806f250613be1178ede87ff02fc00b84ef07fe142e126804101c600e4363867f00ee1b14344806f0a1645ac13092a10e5637cc94190c31dbd1cae00b802305b607ea285c06f00da34fc8418d4c89df15c4126804101c603340378021037206ec0b3816f09de39a40af834f1aae0e7c6a644ef82ce02fc00b80a708fe11ec05f8167002e02940b480e300720334037806d00d6017c010827704f20d840af8e831cda39cc7408e711c020ea486180f70da619f2126c06f00d2010405f8017197609342858c7124e213bc06f83ff185113be2b884ee8d6b05bc35a46d3811a073433646b581be027a285c06f00d21ad42858cce8d6b01bc035850d0d1f14243f4466f8d461ad22d7c0cd004205ec1a7815e8a17191406680bf1a0e06f2277c06900de01ac62a819101ee01b464b80cf019a017c27781b90d8e1b1483586b30f2645741728cc7071e0cfc1a7814f18c513be037806902de30a406680bf00de01a4010801702ce05a46f780a4884f05bc88c42f5802e008c16d91cc85df00fc06f9112849b0104034806f00d63154126866f18e215c40368c971976043c2518cad19a6142c17282ef05e20bd4663868f0a1a19142138cd10e561cb427792910f2e1e9c91a85af0c7e219a347c4a300d201bc20b8017199e146428887f70fce1744916466f80d201bc0358c550aee33442758cce8a1701a4037806b18aa02fc02f80170322039c3c9906b0d8e06e40b3816f014e30a2126c06900de093465d43fb8c1e138a126c4e700d201bc20b87eb21ce333a020c66f07f6010412684170c8a142c154c5470a8a12d4271424d81a2010405f841709560aa41fd8c4300de01b4035806900be30e465d8c9118a232e4245819f09e20e9c945921d194e16c420387290f92309423d8cbd1b9e093413b8ca080830aa41fd866f188601bc034868f00821b4c39c8c71194630f239cc0690e7230ec6518c6e8e7301a42bb8c6b00d201ac2bb8c4909e230c46b8848b050235b43dd873923ce1efa3e4c0890502038434e46d380820aa433780690aee31b2020c68f05520fec621806f00d206540208c39197632e424583a70da61f243dd8c248f9301a402f808901be4a2c34e46d380d201bc65d806b18a213c42458729080e16c466140418d1e0aa41fd866f019e01bc034805f004601046668c3d0c8a1eec614804305ba37046b68dc31906059c1b1928f195a095c172822b0da632923ddcdc11b9d0106621866f07f60aa4347806b00d201046dc8c2c8083010416d90a2808313c42458195017e005c02083ff894646b2020c6450082033c0348023186e32ac63e8c2305ba370c6e083630f76095c6de404180d2039c14087390f7e30ec6138c8118c201041ff47bf819a01a401087bb06d20d841b28dc302be305c617808923d51eee41587e50a5216ac41483cd10591ce60348dbf06be0d8c6e18c3304d2305a347c2a90cde310c037806d00d601a40108017192e32446268c3509e20b7493a8dc11ada04942948dcf06c620ac6df8c8e855319bc037806d0d1e0aa47928db700da01bc6e08d6d1b9e1f247648d3f04d23c62154c7bf007a1a3c3378c43019a01bc15485710aee1ce407181950f7637546158dc305c20d7c1b292652472373c6ba8e7d02d63552615c0e3002e008c0b3836906ce35d40fd92648f77038c2b880cf019a01bc0358db91ade30ac3dd8dc904661e346ba90d11bba0b940b3838f06be01bc05f8017014a)) (q (ReplayFast.packedGroup 6 0x38c0dc4c1b833e45c260cc23524d525e60cd920292e312348f6496b807e45aa2a9c4b30aa5092e144824a8f67039c3d947af89121eba3d6c4850f591e960d087a48d53019c354479f806e1e7a3f2c1db0fc91ad601f86b492cb06940a14963820a493a433c0ed2359216e082915e8f0f03743c34565852a1592416c2931f9520ae2348467096e20a61d984e28cd716c4335481b811602348c24819903232141198ee0903308ac1178cae84df07b4137415982b2109a408c1d104411ba613788110dd1204e29b864690231dc42cd480fa44643c2406c52b09b91fde1b692408fe707a43f5c241236e1fa63b786d68fcf00b400d82008fcb0be411247c983a208923dfc61306291eee82480788f7303b405542a384c60a8a335d2890cd51ed60e6911c8f2718c425e85008e73015c096472b879e477a365cd591cfd1a3e08888cd0a3e236a2d7c44b0541142e074916489df012c7f24427896e15620f7c58f0065071e1d89106822f07648074113a50208cc27740b781c601da034c39522a20e3a02fc59108c2179a020c04100be25ac0f5897080bf079c0f489788083258c4b381ed12c9008e2d8924a802f01ac00b806d022e044c011841d1c5649a471c402380d601a40368c59189a10646298c4f23b2316c2748d89189608ac4074017a4e2045c0e381130082008c20d80390aee033c066806d00d6005c05b80af00be063c0c981951caa380c7278e2d1b120d3c1c78e3b1c420b94119904680bf02bc03580cd00da00847078e071c2a1b2c3228d890336068467c8e091c0a37ec7068233069e057c0b381ee802f106c01c857700d601b402f80171c1e381c70a86cb091633e4704808901ba0ffe119828120bd005e20d841700da01ac02f80e3084e005c2858e551c4e340424583ff1c6a37fc1409083011640d2285c06b00da017c365847919f63424682848b011e142c67e4017817e01ac0128017235a1a3c680442781c600e42b8806b00da05bc21381b9222e11bc36382610cfe01dc39585af046608e470b45af8836105c0358025002e1a3c71a40238aee01ac0348117022601046248c5b1ae21ce401185af18311ce6245806b00d202fc00b86cb235a0ffc629846f08f6311c1d38c5701f205a42a5845520a205422d7c06b00d2045c08981c70aee316c6b8848b1892010401f80df02de01a4035806d189a017c62782810d2a1a242d7809d1896098439543c782f2029a08bc1c7078e045a398c4b109991a3e1f591b90fe519b601f84268cd307246e54565869a401a1fac19101ce41a217ac1fb0b55008e0458089011a033c06680690042008c17a8c1b18420d5412b836902bd0bd6045808f017e01a400b83ff235a11ec632425985ca46fa126c089011e350208bc4170226093402080f7021e476412c87bb0d961fa4278811684b347641268113083610740368f391f4e364463941178226010401c841d082e01b479e8d611f5e3dcc04483ab210619ec33e86692086045c784424d849a044c276806f00d61a3a126c11300d2476417a8cd4841b182c3098318838f08341fa81c70d5e1ca4089806919720e9c0358c5100da3244037921d091a16c41268406838f01a4106811307ea1ee465f841701a202fc12c85770956044c034806f07ea08343dc8cbf04b215dc90e848d017e329c0368c912516010465c8045019a017c23781c7184a0224070928d03861dac0b38687013d0966034820d008201ac62880f718da064409984e704b1071e2bb8187038d0fd6938856508de0104034820d0d96309401f806b18a203dc1fa8c6d04b2064435a84e70d1641ac09943f5841a044c0348577197e47641fa45658082043c20b80d1017e009400b84ab07d2481412c43f5998213a43f4425980d201ac1068c5102261fa4126c4f11981083610680750f850836020820d0226106c036824d1e46420c7ab424d808200e410680771b1249b2106c24d041a19f4344867b0e62010401c8113083a105c06880cf017e01b403580230d960fd47128e4519fe15dc255846f08f239240508e431c6612342d882850bea177413085db04b238ba1fac113083a310408991d91f260bd627887e8841b49c434086c9008201ac2b8820d1c16391c0ca81b902de05a467f83ff1bf9083602087b50cf61a9408980f7041a3ac4143c19f09e204ca106c04101ee19ec352867d0072044c036805f0f1e1e4c0c883f509e20fe43368f2b041a1daa126c113083601b479186830dea19ec3989055019e01bc0348023243a3d5c24685b1050a08cc15290790bea09848f18f4882270934020810f082e034405f806f00d6009400b82f5022615947b68e37050e12ac1f483eb240a16a47b7873910b50a1e03786cb1a9a03740368f1908de0a1c33e90c31b123b7a143c0dd00de01ac71b80f700da3c6401c80210d12410c04f80a1022e059c0b687391dbe39e413382871e8a411c8f282f11ec5159608982f50082093436585648f2f059c3cb47bb804a005c3dbc4791fa21b4e8d483e88acb1b4c20b810f01a202fc0378025002e159425583e907d648142e891a90b52168c7e887390bce203c406881b1022206440984531f5115962b28d890e71159623c846f01ee039401c80770cf619f435286892086045c6fa82810f6e01bc011809f014205b461f826104ca159473691bd1da51ede037805f1abe) (ReplayFast.packedGroup 6 0x2d2c52e83cf0e7b026c39e464b8cca2dea1e0c36104060e840888db11b3a114432583c1135629141e789bf0dfa1d2c26984d10a1a18142578793059607b452a4a4599a22d324d5cdb11b3a26ac1e789bf0dfa1d2c26984d10a1a1814257879305920b2c18e81ed149926fe3b991fe935715fc6d89235135607b46688afb178a0ab418e8625058e1bdc33a84af21822eca4d5c9a714c90f062288203246a36c41b083a10c9626ac4df809b069604446f58c091616160431282ad0782481a4dfccd114f526ae6688bbe8c97044491a86650c9615fc4d583cf0e7a026c5258c63241247fa4d5cae114a2318c0f6920a8c9704445748a59168e2de4156861d18c6026c2c083c18dee1bfc33a86bf1be10e8691a845107422aac5228ac7159a0f3c04d857d1b750e86228864b078226ac1e789bf01360e824dfc9a7148d26ae55689a78922405c23383bf131b0d3c2ac43c195920d2e2488627202e119c1df83c106961852325c66515222a6c51e809b079e0e8623a922523fd080e1b183a10406269c330898c84070e844d183a10c962f941018ab48c970e8432589a38ba2311a325c3a10e56080c325474380a602b2101c66106c60d84529849116862d54233809b03da00c400f83bf015a080c2ac8d39069e193c698464b874211441b0864b0e562ec45f38a6f17ba026c0f685d717260f2c6e191de8e5731bc55c464b8c7a311a2efc1ed055a0c8490a43a186c60e842ef89c50cc226522efc3611bc60d841b183a10e8629244ba8451134626ac33089910afe07b41e784910e56119c3b68031003e0ecc3c082031dfe192c2ef49ab934636744e389bf133212440f683cf0cce119c39589b90062007c1df83b30eea080c6808efb1dfe1d344d584af09d213324d1c9a30cc2262a4bac9750cc225b2524c363199d25f60f682ad064246ac3954749855a0c84163474392fa19844bb43a187421d0c2e88c148e870d841d087430222059c22887491492026c541866114ce2dea541cc0f14cf0f3c39e4a499506198452e474986c2299c5de8749179127561df911e8e872b443308a9e87430d846f18a490e8619841d084510222059c4ea809b1b8e1cf41e48ca5094e2ce24eac661168e1d260f68db906c212442338031003e0efc09682030ab236b41a7864f1b491d0e1d0845106c229246f6811102ce36e43a1809b1b8e1cf41e48ba9094e32923a1cd9d17962f040f68b4f0922199c2338bbb0062007c1df83b31a0204b41018bb51b4e36a46d683cd09d22e3429d8daa8d7b07ac4ea43a186c229242288ded14ce04440b383a10cc229641e78db90922119c00f83bf076604b42ac8de7069e193c6ed43a19b720d84533811102ce36745428a7d079e29843338a790922119c00f83bf076604b42ac8d011bc2379c0a5834f14e613a46ed83a10d791cf608884750e7a1d0c3a486c109a237c68c584ad02961562533ca670cc229426f6c6650cba37b45a7809b16fe371e0f683cf1b8d37be3b9859a9bdb19748494deb96160c745be4a4986c229246f1cdb505eb00c400f82f4955f16042f885de94930d842288de30afe2abc1e78a49013636ea524ca490cc228f2557caaf0cc22a426f1ca9b0cc22b2a6ddc4751b761cf24dac65f136926c64df865f136137763a0847485eb0f041d982f49b9f16ac2e983e89b9b198c332898e9b7f36fc667c665199d372e3ba87770e021d34165860509a1372607680a69b8f1cac6e1d22508e92c263308c65161137061e085949a4b0c7c5084c599a4a198c62c4dbf938e19844cb4dbd969a19845e54dbb8ee216626dcc4c502ba15626dbc1eb236d36d624884669b630e149204daf879e402a6cec3b9092a119a6cdc5d11a953646333865f10a936268c591891035203e40785089aeb18c430a494b836a252a6b8c49108d920a604b8033024a20a26b7c0d5072d221e0da88869adb007c1d98d6789c6357e07f81249ab7455c2bc4d599ab2198432e8b6a9ab32db43328bf898b740541a44c4798b619846234c5b96ba19945f34b5b96b6316a60ad0850cc230526a5cd4b1aaf198c332865d16ed352e6a586610cce301a6a5cb890cbe2dd26a0c5d1194934fe2eb8ba69a4b2e143338c029a2f345c3328c349a2f2b4c3308aa09a0f341c684c6630cca2a62683cac30cce2a82682c02f003e04aa681c01f0401128625080d881a30094068846c9a0314c4315850099ff1d343ba4cfd835204140b04cfb8f461be43a382c90c0a133a67cc64518d9335e088888a99a7130430a4cd18c4e194a667c65d13313336260813d234532be0888878994b3294330866717f932965bf865f16dd328e3308665166131ce58f865f162d31c68c2901b212d2d4e5a986610cce2f5a5a9cb530cbe2d72637c6611525310e1fe85b2958b310c5628661153131ae1e6900c970f2e1c602c66118092e1e5c38b7298cb0c749034b878cbe2e1a631c321240d31860d180d898b72f543328b5298b319945b94c5780c641b262ac90107fa2422629c321065a224235ec11109a61af40b84c4999ae134a5adc6670cc62d6a623c65d16b5311632e8b7e9887199c32f8aa298830764149825e9737146c28e850f173530fe28d850f122930f628b892a986b197455141bf834606fa618c05b22b530be06f91168cdb037c3364c2d81de021a615cd4b1db530a6044923e984f)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5638d86869697144c49d4b47a412477a39fc7770db63eda239c73f08e52d0e05d87650ad12c2602b90e0927315842b189389493292418e832911212bfe2bf85e08ddf1bbc3bb45b583d2223a250c20b0b69125e24b84a0898f00c42634afd88a611ca57dc1ed07812be667f85a095a32d143308bba925724ac4894ab5956a2462566c0d509552b1e25f8fcc957312fc30a4721a0861c8255ac511127524ae28a892a95570f248064a9f8962153a549c01d00620fa2541c58323892a0628e851f123127864f08325119527864f0832f150d29e65eb8521172529be583851b15e929ae57e851f15e5299e195832d112929964a8891f0a3624d252ec329115129563ad88c911960c9446d4a5386560ca451747e1802e1f82414c8291736145c49a482994aa20a45294a55979a2f5428c8b8e9053144c28f8b968eb7314c414875a94a72e942888bea93db151426e491595460cbc4f645178a2e148448a4a4b9232146449d4a4991c20c7c44a4a478c3a186c572482986560c74476475b9a4a2bb235ec3330c8d177e08a9045037111ae1d984668743079c1634159896a14b426e40d1876611aa020c0510149009601280d10081009602083a1096e36e40ac84a300490e862ef8041096e15641d0834f202e2e1a2efcc59074301041d080d181a20d8c24885df08d90e8602084b70ab20e840ac8d6d1b690e861d085cd008205641d084b70ab217441a98db90eb6185441483e10d7920a625b864109b91d6e6e0801d08f2359a35ec641024a46a223ac1ed0d790e861d0846908e9181e5088667145d177e1df801f005e00c441444759a0e352c23a859f8c16194a23ac3a10bbe01046a5836108ea29142288db10f2a15fc19f86070cce2bb47f182ad03da167c3ad86531f7a18c45b2460796ea29dc3038b06948b2fcc3338b6a934700bc00f81248b1f18dc2c786148bbf177c1d084691a0d1bee307860b0df51dc619789e68df708742e245df874211a437d857f1a9636c41b086650cc6295c2ef8ae68df70e841b0846908ea0d2a2cfc6fb0ee20b2c4d1859e943f3f2431f4175821e05d2503c4b709ba46a41d989c580b20faa4e0c667136d26fe5a7809b14c126ee33389508e5718d430a43a193761cac1d049bb808212dc0ac8db9004926e633288ca804b12442338031004a007c41449a3878a043c27147e9896e133602d805709c5080e3f4823e8083268c020820308d212442668b52936b0af431686149367079c50f460783da181c6ca49b1857a0d724d7c7731af926ae2578be8933b07b40f589cc8f2b2fec3338b7c8083080c02089a30922133606880970cb20e1c1c484a501b10d2e331866516dd0106101846900820d2c2668363136913361b189c48083080c23489ab0696080c228836306c217444d8857f0bae01042cd87750e9a133432f8794899b26e44d7899d0962146c1e684cc93570d2c1b18dbe935330443308b7c8f27016c1f6473d879e469a302c10f05990d2e1a58203170e11a624884a308d10d2e1b08203069611d617a8d708697268c1b0834b022211d4330865f094632946a58a570afe07b43c982cb0c0a0ab43168ae688eb268c1b0834b0946127c65289a90e7a07b423a8995079a2d024d4ca610cce29e21a5c34b1345269e31586149347080c4d0c49108d1267e2788cf28c0f482430349958222372c8ef498d879e16624c5c09b1bb9080e395820293031bf43b991b68e571964329860b1319080e10189a30e5525d63be85810be2310a395c20306c21144623872b12fa2d745298b5512ea2d624bec661126d25d60f68d950eda17343c08aaf16ad0f0615682c68407080c25183c092e718dc18a43c19b360f024afcd0f240d0f061b083c106c625cc4c88ccf12ea257c4bb497387820d8c330888a8d3325b434c898e92db198433389b892bf07b44ca84511b2a1db43c089971332173455789928f2b15fc2e6859b13661db43c08aae87830f04485866112bd0f061b0820306960f0439e8475116207b425181110f260b2c1568aef0cbe2b9a23ac6610cce11d40f684a30cce19840888d4b16121bf43b991df079a34fa39ec57f02221cf445881ed074218b49058605859a0b2c18d86050c8e14342678cff0b351e4e2bf920a8e7b19843338475094607b45188329059a1bf43b991df1afa0f3460085cf174d192e3308960895b0ca451d4475894629e21e0c4a319490e862518d4a8697128c562420386c2080c6f183a11b6248d41e0834b14d62f7c57f8bd916b207b42be920b0c0d0d2e6d8834b16aa294c57181ed055a12b437e82c7063e281a1a5cdb10cca0d2c23a81ed095a1bf430389a71601181e156831d058d12b62bf8dee88eb269c536434b86962f6a1e0c3610406378c1d08a930cca0d2c55b43a186c2080c1b18db1246a0e841e08475133e25cc4e08981137626541e781ed0afa0ab418e91ab0b3d11d66d8836308ea181c2bf84ad079e26fc32986170c4e18c44c189a9055a12bc3ca460786c6269c4de44ad99a2268223ac665132225b44c5897d12fd0f061b189770cca269c4bd43a1840648d41b0845107420f042568b4b14ba2dec5c083cf03da026c2be8475244a167a256c4510c9604443c984ad079e1cf44d38a80895b36c491a8af917862f1c1568c650c4a15f480b87010c0e12b44c64793934e3032325c64b0cca) (ReplayFast.packedGroup 6 0x3a602480e8a02b12d48ce84dd00b24002807d2050a52403602c84dc9f970dec15983428a9b12cc2a64e638b1617a2688cfcb1a2205b47314fed81fe040c2ac480d896a20327e5c16f1a2134360b781691a193f2632e890e9ccf2e0c58d837b15d519ae246866a9c8718941058e429b1b124c2094d2381e615e268acd1502da05a46914d159a2a05bc7334d879b0e33b26bdcd7b19c1361e6cc816b1b0d35ee6bd816b1b19344668f81691a213e9601d8fa485bf0b7c3ce4fc584661b427dec02b07d53ede07d81329f5b310c09243a18a32186c196863f20420e827d5c54902c13ea62dd86149f4f0fac01781249f4b08e403b4f9389da148a7b8c42b038d3dbe1d5848508053db601b80789ec704240a4446b892211aa7a7c15f1e8f006c7a34f4985660d127a3c02f07d53d1607891529e7f076414982209e77030c7f04f399d62089c08480d302813cde11380d3028d37ee0828dfa9e5f12541dc84149e33003400987b09e0f123c2fd4eff88c6157277ac0fd02892a26248855686573bd4570832b15113bd6192832115213b86072907700f53b6e30785589daf184c30685049d9315a40a886b30ec53b0624885e68d7713042834173856605cc1b786bb0e160d1275dd0150a9d3ade0d1809301e641ba023c1a302bd00561d4804700293ad60be81608d2f018434b4eb386be0092758d025044907ee0fd835f20213a9601c80f902d2038c0a88a6f00f13a86245924c9d3f12141d584009d3b03e40c7815084b7107c238913a83c3096c12b81e10bcd309e2b98195184d1a8601c86a09d0b067c87e4e8381da124423d80a7003e1192740c5850bd139e61788f7a9ce7039403d4e718b16461a736d03f042d39660a690aa9caf3c9472ac4f11e55394e036806b0c22182418a4e51855e19d2724cc910b6232ea723d1b50b6d390e159836f05ed38fe1fd85aa8147028c240496b81be25aa71dc0fd12c938e614890669c6f019494c4e3580c64192717c19322cd363e0318d8e9c5b06446f746d18da21a0403b8005042538ae04592949c53016480481269c4f012c0414e218ede168270fc5350af13876088909a9c2f01641f44e158122025c2404e138126025c2ae4e11827a1412707c13d062903a607480a89a7f34fc7b283a31d6938363088609062529be359867c91bf0dc446f4a6b94d629ba705c4b709760e4a6f3c0590255377616083929b9f37745c44d0f8b12373a55cc6391571297652e8a679bce299c6874e09912a0c9c4704e07856a471a136c24904d938168d9817b0af12cce59985130a3e2cd2701c65d149537c61fe8bf09a9f0f6425c84e299a718d46694d439e823b3c1348d429a8b30ac7a18d4504d23b426a3c0971be134de5ec8f471a9e099c7714bd997b2098c1348d4697b334dc1328ed682af055c5ec4e01897a48c26ffc2f508cd37f60278084959b03045664dfb8352050a6facf551aa209a47734df3818644b25f4c02d22f52f065f48bc117dd37c61d980329b9f00740188dce9bdf03dc0994dab852a097a1dfc3bf08c92bc618a8311035a050a535ca6b0a422bc2563cbd31b562b1a6f6ccbf1eba08cc7944deb852e088a6f3ca6711953776598836f16252f4e15a9230971f0d044494af5865e22aa18bc317061d27e6197832513f12bce7608fa1073e3dca4d5cb8f13562f4a0aac1550ab12bc65788af30a3a2bd26d4ca191442146c5174c538c6e2f7430a4a9998a62a62692c03900f1306660c865d0cc2243260cc961149719944874a0187620aea4f8c9f914020dbc50949ef9b5227bc4f84a099a4a31fc60c8ec48a2f145c52547718ee22a541968a089bb73d9477b82631e99371e0f390969b870c546e0c1090c2936ee06180c1072936ae31c8cd285770ae415d803297bb0afc6d540cf80da033c5ee4dad80aa433a17dc2fb0c2935b627d84f50c2934966b68d249b570b040194da986e60dec4fd4da59226147448c4d9b80ca40da3b8c32b0ee135c67958cc11ebe391c3c68eb095332c741bd8aec94a7294c54c4d6d847208ac6484a798c7213041608614922b35c46b68a78895b243c48a84ad15a52456195891494df29bc5804d71975e2f9c28d8c069adb147c28e8ba69acf3dec7ae839f1d5d34fe1cd839d1d4d30fe1b788f8927324e44a28567127524ae61f892a9a732524698c55f1285349678a8c19194d297646d8a5d1219343e197888e9a032434637c8ed064622a2631c325065e2242629c37306e22b72621c10102061852608c1a707293026194890e95af0abc1568ad697cb041c2834ac386522282529ca5316ea0cb45054a99958627a41978a9897bf28bc1058bfe97bb01ac0668395061d2f662628558979f2a1c1bd8a8c93c3314c4f04b998986119a5c8cbd912692d465a8851f0a262e625a8cb910a322f3a599cb330a322d425ecc91f0a2225025eacf71058d2f462bf9228979b19845694bcb818603041cb4bc99dae3c1c2ee8f0a978f3b3c77985dd1dd92f0e1d884109783114c5d94bbd8f4618fa4e8c1eb13a12eee52f866115092ed65d78bb18cc22cfa377c333241d09c63778270974b35f4377922097370f2c9084b93870e19525c7c4b109662f423aec75d1f892d1e5a382c68b1b18d430a81ef8b1a07ba5c6c3d509c52e0625a919d09c614ac02d83eb16df00c40ff44ad895a2e225acc759153d)) (q (ReplayFast.packedGroup 6 0x163e15f86fb0b1d47ae8f891eaa40f12342d884029ce708cc73951ff99c247de8bb8ce4a39f00f41d3848d083216b420187290d0a33940728078a293038c03c512ba3f23382862c0f1010d1eee2e08ce0851b3f5c67540cd819a452460b40cd819a3384032818d051a33a40d381ad0356337466c8cdb239e33cc071808b0f764314676913322563fd43c784e7038e33946758281046647be01e905ea2570a346748cf30356069c66e80e32266336c04580cd19c201940c6912b017544ce2478cf4a2570334670828119c943161468ce90356336c0458cf3035a33640668ce1031a122c2788d9b19c91eee20b8441086a33ac676803d0f760a1a146cce5218a33640d28cdd01c606a466d808b19e603346708233019a33841468065031a1ecc67a91330de143160668ce1218a08cc67250c5819a33840c68d691f7303946724e3983be097a5c7c25f08da0cfc895439d81ce039466e80ef182d04ee0728fa4819b47bc5c781ad034a33a466e80cd182e04ec90340cd819a2e3c0d28cdd01c606b467491ef01a601dc34186f5073a088479f81d119c6337c1518ce4873b2e3c0d28cdd035a33a48f7813b8602339c1ce8894819b2e3c06980cd018e00ec01e8cdf19d6074411182210c6e0c1409d9188971f452466c8fb919ba069c6748cf30346336c0698b8f044608842d682e519ea416435687671c712e3e66e81a719d2068c66d91ef03b607645c78ce29f7333d460b80e323de06348eb8fb9218a000400191fea18b47bc7dc80e3031a431403b800923ed431603091ef031a038c7dc90c520be336c14881ab19d1481e06080d324b547be8a491ee880b1abc3948404a29303048a451ef81a6305c8f791f1240547be60b8061031a16b42e08cf519da12348f78cd9035a06a40d28ce919b633cc66e82910ca2022c071869aa3df33d42e08ced091a305c90391ef19e5481e60b80d304420744901ccdf047233928f7cced09e233d42d6818d05ca04dc357872923de101c03a800d002247fe71a91f3850a33925c7c35d171d47be27884049f730b9479f8ce305160234069822103a2337c00e822701823f8460b8fb9091a170467651ed801a338c20385ad23f147ae7d28cdea3cf3cfc0468ce2a3c70b9411051df803a088a09cc5ad0526338c6728cf500c609f48f987670bf21944679400f833a018c178813920f64234367800f042d04e6004800b0271437e04681cd0cd2495c66f823321be305a8ecccf523af123c67949cf84f6098c11c89cea36b0e7c3b586c3213a1c5c172830106fa43cc66c833f19b638d48ae80f52369064e0c88193239b33641838ce89b83041c6e051cb82823362854c27f04c6434c85446f389ce13c437951c98bb6097a8e2c00f042546e619f91b582ce057a8d6c19305061daa8d5c08d051241ea7e7c3b91f9d469e11e8ce4a313431c8e4518780da3e9403b8cdf006a074401e8033218e33aa7fcc39b033a339c1808cd88e330e8c0dd46f382923362372c48b19e517de19f839881df03bc8a4437780363fe2153c5dd04fe02348e182630dca1b7c38c86f30d2a17dc1bb82a6a30b204466f4fff811a3ffa8bdd1bf19b545de115823319be41d460b446b88f211aa8b8c2810f6219a40e68cdf0aca338a8b7c1a119e545ae11c8cdea2cf041466d9165833633ca6d2c36303812a062d883a7091a101a532ca651b4a2a04290892ca07b2544733c66712193486331903c8f2b0d2c3ca4d119a223482596ce67165a0dbc5874b0d961a2dfc1b78b2a95b32b64574837b16312b661b9837115b12b6e733837306e22b6a61fc8df187e243a46fc8df11dd373e54c8dcea2bf15f42db515d81c606da8adc0c11fc1454e8888936a2872f748d0513b827e18e42825135916e21c408888ac9acf34fc6b34d87811a361a899c48f0ed50fbe02d83ee825b0144096512d80b204b288fc1a521114476447889b022221ba88bc33d234117de14585f6a22b41a46c791138022100246fc8df11c1444666b88dca21328dc3308a0ea207199c32f8a12a203228444a81b510dd43f650590f78cc228c2873c4cb0832244a86dc9e3133a28327a5c9210cc223ea734ce691682199c5d34e698cc2197c59b4e5d803a00c41f64dc7896a1caa406c3df1c290f761ee880c9b0f0a2471a4d799e9635e268ccd191cba05b46c54d1b9b8e43b41364c2382da346a610ce691b0d307e61090db183e098c61150db84ca099c63e4c9d812e02542f64c8d991a177464e50d982d606e286bc4db07d9434635490d912f130866108c7b04d2327a161c031005e0b0a1fdc3df07f64662856c4c30aad2b0604a809722291e1e856878694eb03bc86f4a43919223940888874945b03dc0cf8132839f03dc09a41c98392073c16349e993d22b040f48a428eff016c88483ec88eb11d453a81e7145911de23b92250b4119e633c877ea19f1c7c3a84a3f83d228fa861d0db1d3d42d634486b48a4b1d5429186630a4942ae23f9178a1471a2404f4b338cca2cca849c8db03da2552842c51d1299420e3338aeca0f319845f850778cce2faa837c667142134e649c8d3912a541b631b831889431894250506783d60c7c1569216a0cb0e340a1505186220c540d68dc32466050a823c01d2201411602880aca07b1994482503787be1372810c4bd077d0bde10582b305ed177e07b81910bbd) (ReplayFast.packedGroup 6 0x16c406683970c9217e2176c11705da33b2179c11719da12340838ce10b62004c66c8197011647cc07a82e51c6a092e08b8ced0026336407a8021004e033406d80d9092233cc60d8cee820f03bc12583af005a041c17943af822e0e663728cec8497045c676802d04960a5c077822105ca0e62125c0ef19d216ec125811719da0e6667a82ed891a0bb2179c11719da0bb60098cd90116065c07a91f3133e4232125c11719da33d4246801319b2065c045806323e603d4017802d05ca33941ce82211e7e1a5406b8ce30d660d040a985490bd211b41768cee822f004c66c81350732338467291f3073a476412585ad05e6305c1198fff19c6004c66c811705e233a41729171011645ea1d6c29519ca338c1ce82331ffd0e662e0824a85e710f400d8084851b33a48e88ce2849700bc10bc4930731045e249801b086a045c0428c16822f33941ce802f086a103c2d6840d23e6045c7fa8fc50f7504d60cf8cf2822f004c66c80f509ce04d2083c2e50449004e67a8ce5020a336c08b801319c20a5c674829319c60d0410b8c17005a041c084824b06ba0a34673839b13f50a360838109005a0c049128224849708f46738301044a16fc7d44217822e030c8984013a2ee0e748b3811701ae041466d808b005e33cc2478013182e008c67682170b5a10f42074217804633b41ce80c30cd242bc66f4023873a16c4334907519bd004e8b38065020a336c04591f320f61c8c84e903f019a085c67685b10046418400982e5080e139c0a34217a2ce041466d808b23e6045c06b8109020e00bc10b84171fe5085e34986970b5a00f41464117804e0084066824b01b2045c0d9c0f319b9045e67a91d7020a336c0c78217075a33bc67a82f3004e0084066824b01b2036c08b8ce100ca022c8f980f5005e00b405d909d0d6e1d9c0d98fff0bf6338c2ed8b8e842f085c676824b005e0eba0d9c10519b6063c125821719da00bc32481b3075f16b41ccc435081d06ce08b8ce100ca041466d808b23e6009c01080cd0496036406d80bb0d6e085c67683ad19de0bcc0d98ce90212041c07a802f20c23ffc1728ce307320cfc0a9854908da179430a84ff0b7a105210bc3ad19de33d417980270042033412580d901b606cc674811719c201940828cdb011604248f980f5005e16c424680f319ba063c05d909d20c245fc3d886b70ece33cc10b82e50026176c20385fb0ace19242fb8152875b33d417980270042033412580d901b6045c6708065020a336c04591f301ea00b424483ad0c920ebc67685b101e633740c780bb213a3ffc35b876719e6338c4bc91c90bf50ebe1d6824b0212041c01783af082a18bc2dc43af875a192467a8489004e0084066824b01b2036c08b8ce100ca041466d808b23e6139c679819b0a9602ec3b2856e875b33d424480270042033412580d901b606cc674811719c201940828cdb011647cc07a83ad027a0e64679833f0336414c4bc43ad875e33b467a848905e6009c01080cd0496036406d81b319d2045c670810519b647cc07a802f082a16b41d643af99ea045c67085b105e6009c01080cd0496036406d81b319d2045c670810519b647cc07a8485075b33cc032808b0336418405d82e50d6e0e6419f8978869b10d47f942f3822e47fa125c11719c247dc077824b19c6120c08b8ce1020a336c8f9849319da33d467985b103363ffa077c0ef1f72305a077c0ef19ba039c672424b820a336c8b28483036633a408b8ce100ca041466d808b23e642743b38cf50496125467685b105e6176c2fa42f3805a0d3412f424b820a336c04591f30906045c670806501761adc07a802d19de092c12f833f05db25e4679424b99de120c04591f300ca1a7439d85db232a092c2a58cf28497120c017801b08b611641d583a908de33b482d8cea842f156423641b3820a336c0cc811719c247cc07a8021004e00b40668cf5042e036c06c8493092233b46798cef0b6219442a581b30f161cdc78387ad0bb6494c67141b399e61244677854b01661adc3b281510ad6059c2b881b31ffa337210bccf5020a336c0cc811719c2019404591f30496475c84e80bb20f640fc3b287230b86139c24b8ced0b622a044b8840719d6105c00983af075a085c17382f305da37f46738675182e1e8420e863f19e219144ac449789ce041466d802f0042009c0668cf30f4a15242a58cef2296125c7ee45c3820a336c04591f30332045c670806523ae42743b3903f005e33cc2e185b10df633b22e1c651022e33848f9802d019a3c1c2ed925319c61ed417281468497033412586350c6e051a125c5ad19ea041466d819906da045c67080650212041c8f9801b005a18542c5858324a6338c1ae81cd0682170c125826123ae3ffc0ff8cdf03d233cc32d86511655170e04591f301ea1b8436f86b70d2a054c24684890a9233b48018cee822f041466d808b0212041c8f9921d05ca0c3418383010c2a33a467381990b8633b403392230b1633d408b8c41091a338c1a0922d213a1c5c879839b19c948b66208ce30036008401380cd01b603647f08491182e33bc8d385dd13f9170e90e810702120c3430a802d0b86088a8e4c33f2391489606681470c6a3ea28f9d1f319e9488e0168222a43b00b41104117858204141838361022e0d7290bc653242b18242f3520b819a050a37dc435220d))) (q (q (ReplayFast.packedGroup 6 0x6ec673839f19d20bfc5e58649226615b2010cce5001e338417d84e719e60a048488c170466001c2458021032a06ca010c00701b60bb2007cce505f6001c06d80bd2122305c00680cd028218e4180830519ce08f4007867b230d003e6728715019a00340a0830119ce0c1c674839b05060b94679824b06fe194467a4007800e33b48488c1719ca00846708233073a08542d68fd919d600f400787350cfe01da007c0ef000e33b424982150b5a103c1d2800f19de33d4066806f0326041c8e88ce3001a1ebc2a48cf3032a066c66e8cdb02f6058210ac00f19de33d40038ced092603340378193020e474467185dd004233848ec8ce50502424460b82332241064e0078cef011e001c676849323b201bc672802119c20a048488c1704660e7406682151ffe064c146421599ca00846708281073a003c677808f2122305c03091d9000e33b411985ad1fb247bc6754193a3b233940108ce10502424460b8233073a0034066906105ca0eb2083d16f19d103be0038192801f001c67680ef000e33b42d68435004203340038ced00de41c46728cf5020e0a6467483b9012e124c8ec8ce105020e740068ff11ff6139c0078cd909fa077c32d8033006a041c67491d919ca0e740108ce1050233cc32881a12122305c11980611042417a083c00719da0ee424991d900de424460b8ce500423384119839d019a474467184350df60fc42d684031ed6437c6759055007a19ec739841f19e213e410b40ef886a0fc2011c4351fe1001e00680cd000e02e40114007801a033400382e5239604d40774007804233840839091182e33941198281042a415433d86d50e5203bc1ce800d019a01dc003840709ce050c10bc13519b103be00680cd004703bc89286e519ca00846708281073a008c67a40ef99ea33940108ce119b20a041ce848d133e008a03dd0e106ca0802010c2170526338c67a8ce5073a424460b8021082e01ec66f821b047a339c21a8449088233b46788ceb239e03ba10dc4170526338c046829719d233d413e839d2122305c21a844119da33ac246803d22de1a5a0c9c43519d901ee01d823900f61a0c37a83968043085c1498ce3011a0a5c6748cf504fa33948488c17004233b42e090cd22960fc41de8cef0bde12242ee81930f920b9455c87e5060a339c66c819d0ce5064e6719091182e337c13d8239075d008610b829319c6023414b8ce919ea09f4672839d2122305c030848d03260084677846b076611e42ed8e8107d645bc02d909d19be1b8c8e14021842e0a4c6718cf503260084246829719d20324672839d2122305c030800d04360a9c66f421b80da074402d85a90f9200cc2ec8201076e0ed431682b50c29064e8488c1719d6106c01082170526338c67281930f92273c66f4193a122305c675841b007a008410b8cf5091a0a4c671808d052e33a413e8ce50326337410d8239047a337c67380ef0c8a15dc154421b873a424460b86971ff2280a010c21719ea12341498ce3011a0a5c674827d019201b4672839d2122305c2d685bf0b76087c10d837919de100c675803d074e106c01091728807398c235437999ea1234671808d2122305c22885dd075617bc01089f5142e106c675837919be09ec1d7c26313b50de61ce9091182e0184006805b0b524624168820103fe0adc673826113fa0e6c1bc9038804316b4246839d2122305c030800d019a08e411e8cdf19ce0b44675841b239e100c6788723004241ec0ce8cd885a3016c2d482d12311085e03680cd20e233bc10b83af19d9085e03680cd0926036401585c1042d0ebe6798ce5001a033467a83af050a0eac242808f073a424460b8061001a033483d909d0e461c5c21e86a9080e33643798301060e0b946738ce9073642ea21ec285073a424460b806122fa19ec2d691ea875f092c0cf91ca872f09fc1cb43ad85e2472a1d1d02504450e5e13182a486fb0a1483d42f385e6057a1acc39d0e310bee006920a85130134042424b833e06848e6419399ca0a24046819301c60184066824b23b246d2179c33f06f9092e6728ce7074608f444a413984660e7433f807c81df12346788285073a10740778ce3011a04e467091770cd504e6678841d21621f24674830119b213b40ce911481df0a141ce80ef23f245dc6704117886a0fc48a583bd0bcd043620e841f19da3f64675410b8b0a16aa077c41d0cd644aa010c143028213d427d82fa802706548f4400d822e33b43728cf3005a0bcc67080ef052e478c1798ce101de0a5c0098cd9033e045c67684f10042336c086810b23e603d40168e850d5e1ca409c908d011a023c0068ce319de101c1ac85ad188208a42f283090c2904e6016824b0b5a088a077cce9022e33b407a801319b204e474286af0e5241ac1798ce1033e13c403191f301de42348d591ec82730bcc6708ce5073a0b940098cd9033e00b4112813904410bce6728cf5073a004c66c819f022e33b427891f3004716c48bb802285db008c083c5b119e9008e8bf8f19080d008667a810719c2004c66c81970116045c67691f30b6212340108ce5073a008c1768c1705e20eb46744021822e33b40838ce10b62004c66c80f50042009c06682f3072e036c12580d905e212446748cf319de434c8684397802633640838ce105da0bc4674811719da12340cb91f30116018c84e876705e6) (ReplayFast.packedGroup 6 0x564789852d07ca0f642ab90010a05134e2698e6109f51eb673082ca8f4b0f2406647a191460ca446a478da2c646ca3c5cad916191d966ad91b286e30dc484c47538c1a184c71c4209831e082239bc18f1d490aa601e82a888bf117c856472b8646390a38cc485252d1b4621986d08e2f03747b6471589d23a82387c1691d39092e0c1824a8de7112c917425982ee0962372c4b5201d05960d481648dc703b485546e18582370a36fcb3317211b566318c6e8da3124c2a646cf972a2e8c2b18b9e8d5b35cc6f740eb81d645e2354c42b22090f1e07583c688173fc42798ff2841f015c80e420981be436205cc125025201648d84077832e3eda032c4f100ca01dc05c820b041e417a03bc7291b1e1a141048076861b00bc018830d02820514069840b04510c36182830d229d1a8669482691d2d1a6e2198fdd077246cc20646978c161efa349c1a10ca21a6a33cc6090c22086a339c297044d17d62be85130be919ae1d8905a8cd3221c485465b8a5a11ca17bc62505ed17d62fa900a8bf73d8c89184de8bef17441f345f59bbe1d2a2f7c11109a505c608881708b37166c90484fa8bcb2fe40a689c68b8718cc1889065062916fe2a084a70a8516e62318557098a049c02c8051244d15ae4958ab5125915a60c281c0873b136c1ce454d8aee41fa28ec05921ad143e5f4873889ff160c39542c38586453a095c05909b6402409544fb855e0b2a26bc661149d12861898315052e0e8a24bc60b09ae0b743234473896a467426e805907d60ec4280443d856a2b1a201c32311950ffe3879098876f06440dc43b5855e2f521d7c585001e042c913805304ea0032037c06f14010eb62ab8162873b016468283ec873702641328d428733238c19188fa872f453c206437f803a00b4093437d818644ba1bdc05906150de644289310222235a1acc111189102e624584f1080d02ce29187510ea61c7c3638401017202cc0dc42fb891615cc2748401219e148a179c49108c90bc621a910485db121c2b985688553107c613908f22910a9e07c86a08547121c8ea429380c20ffa146c2f70cf21282141c0ff02c109c60288dc884b303fc0d18160849703ac110c051014d086e8a78410842f13142618fcc80bf00c402f825c82f707ac0bd82cc842b18bc31385d88427118c2f5421188c6485a0ecc02d003607fa0d9c2710b35064e1f084e282f748242ce4139a10a24c2098c13112a224d42878940826b0af46ee413182622d2c49641318a3a30f2086c60b0c260c4a083c0d3044503be22984730a9900860368020819b044493984d2817f09ac87682c6816b03ec85c40ab84923f2a03ec5131b5d003e23185ec801b03b4052400b8c221824188400981fe3ad2003c0e706f9001646f8c3f06e60dec478400388f602aa000d1f3000e000c0798000800733948488c17046600146704001800242440058cef19ba1b94676800f19b2305c0048ce1000619ec3529055086a3fc41f884e70b5a47143c7400b890e33ca001ccdd001233840078cd92122305c0038ce500021b9467680db00ee002c21a800319d63f640e385ad09ce3f147fa878e8013002400380c3230a424460b8ce50012001c06d80c3019a3e9433d86830dba1bd403e8ce305460034674407d801200043728ced0b823efa002cce50002424460b800522d5002600082e5001233840078cd9000e424460b80f319ba1e34672400985ca1b9467680b9001e336400380db2122305c0028cdf19ca3e9433d86a5026e139c8664005800e030c92483988003424460b8001000a3384004807d05fa469c673407da122305c8189202801301f4004400d839642a2004c001000a3384004800f19b2001c06d9091182e018482f8003007638d466f82e5017d0026006808d0116338c66d81d923ca0da48de4005a3ee00040078cd9001204d4002407d801e085a002cce523ee003c66c800701b603148488c1700c21dac83d905f1b3619ec367800509ce01f4109841707fa16b42098cec8013003c66c800701b6424460b808d011602d46718cdb04b2412a000cce50012424460b8001047208cc0838cdf03a23382000c00701b6424460b800f19b233a40ce80011ad23382000c0092122305c000803b19be02fe0e8800701860882000c00f19b233a40ce9091182e018400380db0002417a005d091182e00f40774001801233a40078cd9000e030c04680010016338c05f8cdf03a6041c077867b20aa04344088ce0821b0bc41084107800e030c8488c170466088467040ef800e036c8488077182d02fe004800f19b233a48488c17047202fc67082f1100d02fe8f3800999d2339405f808b19b60024172800f19b206740039091182e003406680f319ba0e7c09890a70d5a059c38b82f2817f0b940078cd9033a001c06d9091182e01843b5907b0d8641ac0078cd9033a001c06d9091182e018400680cd01e633746729059073e38bc66d91b922b900860e89188801f0bec8488c1719ca003c6708233004233b427c84fd09fe33c4077867b000e036c05f80bd2122305c006807d1f4a01dc0868cdf006a102c80e40ef85f6008467684f919e233940078ce10502424460b8233000e036c08380ef021a1b242d686d0820f424460b8ce5001e338409c86c701df1d8417d802119da33cc27c8cf119ca139c00380db01e633740ca857306b2)) (q (ReplayFast.packedGroup 6 0x10243778261128a1a3c47a8881125a053427384b102222b0c4458e1d03621bdc37f87590e161afc3a691810a9e0dc48c584d1090e11c402184d30ada1d843434409802a241420483dd120510260e7890d08120d941b4868f11fd1026377836906c2102443c811120321d143a787590d8223c42bac14d204615d454f44098dde00541b483610a1a146c4718d830636102449888868813175c2044931829a222c70e857316b21bda471c1cf1219237e73090188e572a5c4bb814d15191bbe00a83650d97232c33388d288bb1174732872a8d1f18ac25a852d11c51796632901b08b914263338b24895b0ccc813436f97ba00cc2c99232868b00647de41cf9a4200561b48365068a12b400a8665021e48148608d170cc22f9c08889c6802b00541a2868f06de0acc86084ad07ba0da41b28509179a0c7416486f70e16073c7a445098cca0d1200ac345002a12b486086610cca2c4a256c01506ca1bba0b8c36f0d95005646f8509094e128c00a850d06d20d940b886e5240a451c2e38fa682e3142491a80150a1a15e40d785090b9a0f741b2868f068a0da425686650bca2f9c4e3817115a5142600a850d06d2142409f87ae8a13005428689310a1124d6048827a9263005428686390a0a129c25f914a925747e413d466986c219a23adc02702491a3e1b28369002a14343ad868e91bf19841a2475b8af2208476b85090f5e069c46f468f86c20d148608ca2868b0d1449a893106ca0da400a850d0d1e24ac90286e5126e1d6a1a2c3610d1e24c449a896d06ca0da41ee80150a1a24ac902810f21821b9413082c90dee1c2c1a28971132e253c5b5497185921bfc35f865d13322db481181af0af125b615582ad055e48cc56a494f9712053484c8a99126f29e409249358d1e4814372836906ca400430480150a1a12d4282493186ca0da400a850d0d1e24ac55090c1186924ae25a862b11c7405428248218af206943d7468f91fe0054286857907ba0da41b28361120604a440887af034a069c2848ed711e2237c2538821029a1a3c88b8a55066e360246fc62b241e453c21a914b0b8241b4199488b829a05c670e901302e1221e2eb8b149043265c28f89888d97053425886ca8f7f07ac1da46cb9d763d22327c10d052e1a5a0e5c0c917ba072a297c05b0b5243721a2cfe30cba2c7a0e7c6610bc9072e31c9057228503ee06e91fa802b0054902836906ca1b9409280fd068a1d9200ac36506d204a4297864f068a0f7427388110af21ebc0d281a70f7e022c0e78e4d0d96018c07d80771d0609dc13c86e31fea3e7c7a68ef71f32072c00a41cf86c20d14297881106d215e43d781a5034e0d941ee864f0f7e3fa40948649000a0b940e78fb31bee05b46b08e8304ee3ebc2f38f51100f177449941cf87ba139c1b486511bf2396c0b680f7039e358c3538e8304ee1acc7d88f53068225e23dfce871cfe1944744452f8c9e0d141ee836906ca0d843df88110af21ebc0d281a7227a3b5c7f4894911f2053473f8c3f234248cc18d852f126d1efe1a2836906ca15e43d781a7227a23723d7cd23037a15e2327c3690c9d1d9625a8fdb09b914be888852e8c9f0ffc860888a87ff198443c4345868a19841a285290a620f741b283610c9e1d943d781110cca2584318865706da251c47b9019029a0ffa3d7c66512691d9633288da8c9f0d14298836906ca193c332897a8c9f0d942988369248e0d1429483dd06c2193c33289a48c9f193c33289ac8c9f193c33289868c9f14bc33287b08a5f49cc80c43458a5214c41ee836906ca0d842978879119614a447f8903022214c480c87450e9e1c2c38088f1055e053484d8345095a0db489e452f86d20d9413086490a5e311c68b8d590cba04442588fe3203205343a287590e16153c32790988a5f19246df43dd86d20d941b0826107ba43043d791b3100e20446df852f0a1a29743b291b32182311c68b87bf163e2d0406683c909462d3a3dfd0c11a2e311c28691630cba3f8c59f87bf019a18e41e6922b0b8e2df2408c3691a4615e40d181bc900f199486083dd0c951efe0948391066e2a646e887b1926a222408888da8ecb14a43b292048f5f43041ee8d4a8cd3464c13d44d381be028222ec36f1e910f761b483610c56117432983dc88bb18ac25e91b30a621eba1eec36106ca0da422e83dd16a62b1434c87bf0222175c73487b109a60c6c84d86fd0dfe1dcc3a686690bde134428d86010ba22b444c68ca48cd339a41e486690cbe2d3a269c5d71cd22b1434c8b530222360c28685d1025207041f38ca5079a134c6cb81eb220119a65a283c9166d10264c4851b131d0f7631584bd02b214b41ee86690aae11cc24a84091fad1efe63986610cce2c9a22ec36106ca0da422e46118c22128222ec45d0a621ec448787bb8cbe24123d8c6670b3719844a9445d8b9a117227dc4bd09f511766c1831b0f62175c22e845f0c5612f420786690a0e458c77f87bb158a166c5a08b7716ba2c7c4cc851b019a0f346a0459b8cbe2d4c5c38c7316e2263c50585d10b0204442cd8ca48f771eec5628661180a2d4c333896d0ba23004593811117fa16042cdc1eb0b351eee330866714611e863d089068f6b3b6c2d544fb89f6155a3d8c45f22b2127427d47afa2c61412334c62b202a141a281c669129d13ee25e91b322c6140a1eec3dd097a) (ReplayFast.packedGroup 6 0x2ae3328c3501560aec47d84a71a4102ae055866512150f060f583c0815702ac33288e086930b1c2ff863e8567160c6e340ab8cca0acc055861d069218fc3d3877d112a23ec32e890f0b8e24242c0820b0b6e0ff486089008dab32bc47f43498c7a1b5466d43259be6089a159c5d30155052e1058a9c8157187431e8cd9140a0c9431f87a30e1a337466f835f0cca264458c8c5101560acc1a1834916fe0db40a5814d16d240ec2ac4c5d84663a8a5e8c23318b9295e1198f54940b199466f861d19b618fc3d1876f1b2a198c52b84a709462cdc5028bd103d2294252bca5703d2282a66fc36519b133761b38cd899b70c9c44a4cd98cca241c30e89e10c7e1e8c3b78d95119607ac44a4a05940a2f44501499d933a436c0f48a3c95ff09242f88afe999f19745a74c35a1823f221fdd199101a30d41fd494b9106252c4834ca38776137212dc0dd04b51d962948764975343045e1475395022ea21abc3570ea52e3625c8b8c80cb122c032428d8c4a0a3232dc06120bd0a4e315865a83f7039414941d383a607ea12dc04304b532560cd8ec88d37124c34d42ed832a0bb2639c0e7235926fe32e89be85a7199454842b98c260b4c15c412fa31e119c06a812f084d2e661e683cb1245163606a8b988577146448041d181920742037c06f0b190ae65c682b916fa064c15d4c6f870e484a5bdc4e303f22dea544c1451dea12ec26f47098a6a46c438484b71512463c1e9846698c300bc23348eb92ae23ac1b9890698bb0a047704b2d804a156a56dcadb1659308e6bd8d0d1846397a30dc6190c35316e32f890e93f327e4509832715dd1a4e24786929607199432e8aee8c37186c30e8b0298a7199454e4b7b83e62a62055ca5916f602ac58c4c5194b22dec1248b1897fb199454d470380b2049a310c6f70e0618822d3c5a717f93126332866314ad30fe6218126821304241894c3d898230121c5c38b24812e5e1ec8b96986b161c2c48b7c984f035c20a4b978b060f945cb49bf8cca26fc6674c1b896a14a489d4c17a3f217a2602c6391c21300644281b512992ff626a861497f32b3480f4be9894a126406c4bdd82860c4a32bc633071a195a5eac66518892ef6018801f03fd2e8e08683a2973f00c412b41e183c217aa5ccd1a51e9e109a5cbca9915890e061c0838301b1131626184c508ce011c2ad4b958cba19945094b918cba284a5bec12316f92e3e80684de8dcb1b9429483eb228d2e1e249839696fb047401947ad81fa0c52370c6e115e1133e25781110f5a133a5bbca9f0c292db607f812696bb2cdc5da4b59805e011a5a5c529228d2cce32e8b32968b1b3c2b08567172d2cde32e8a81166719945a04b2788d6463a527ca4f22d12b66159824915b1077e0ef825c9627453c7f948cd865223323aec14d09661d72586c2ad24f92b6622984b3029a316c2a8475d8eba4802034c659034e01a256ace331c3608e46284981a41224c239fc1e91afa0a7c39f4017802e26024c6c017131925e600b897886df005c1b7420f802e083a0e5c0170395085e00b821683df005c0f7458d802e1632568c01720e12b1e00b918885a3005c1684ac5802e314a561c01723212b0600b8eb6956b005c6a3443d802e10f215dc01705752a7e00b8bdc81b3005c06c4033802e00ca54cc0171f812a066688a80952f1e0c3bd4a8191f6199448f4911879e2442537c5591732156a263c46304264a6c0f08609098d293e7f885c4946346343294a178ca627f432c860b0c6617a48df85588e7b1cf45de4a01847a325222ec14d08b9131e14a865486a300b4263400f86a2182c007435188c616142f683551dfd09561f2923b09c502b6056921f00a6042a007c01706c62b042c283af001e0f8c12a835112f127f6304865292f706d448c485b802e43ba41ac5430c6246cc42d922a90170f5426e47e181fa050a3edcdc102851f461d383d08f9b16c47ca47c3845e388a00bc01706361f842eb8d9e8317152423240cf90ce062a036c97b1c9d01ae8248076802f367c3ed806d00d61f0c93386971ca626d40678fdf002e1f3441a880b06521f823e6c53b24e1005e3e680168f87175c3ed87d10f860c8c3f049fb846231f24fac6290c8d17d61e785f493e708e464d49e992f639324e7c4b71f851d4e14a8752934b3b643228ee2884b15f4212447588ea27a24c3c9871af1267e2ee8f5a931b024c63049879a3205bc0b48d0a8d431a84753472d892a40847f8426384c634ba026c04d05111016202813683a3031c1af8394809b074402685cf0e5926067e084e292f725ec27884eb1f3525ee7ce84ed1f4125e630a84c5098600ca192c325161627cc1978ae8864b0c94519832316f90c961938325141901ee0e8807a880b1234202472d9e76088a0cec19d1b0d167639c912d0b5510963b9872d0efa1674212822f0b6d25c606a846492db0ff4610494f89b604a22c9c70f14de02da128c59304a217a249bc4eb00ed24c62be81eb0b39238e2b0855f1739222e85b863e910f00948c748819fee01da05bc039016d1d8628b891e8ddf1c6486a8e9e83670a7c0f481b28d1f13a42758e4a8adb07ac4c081b08a9f0f742be90408813031406a81bc87bb15f49144371a06e183c8cc41cf8eea1cbc7da41b18652317200ac015039e06c44a88667081106c6204866707ba00541b4836106ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f2527cc7f08363baa525ce3b0af129163ae8a6692e325c4502d1511c0527fe2a291b093fb12bc72849f781ae40a24eec3fd1383044c2048c828c23183c308412f825e46924d6c4b5233a2e3c60281248b97172c53249718c7a25c460c45fd822217f467d863e93433bbc65f82391eb904be4d1812e8f0f1e1c07d49918c622f946ba49718156042c50b874e8fb3142460c47d58c7a14245ca475d8cba1d723e0c63d0a121ed657a890e8ebb18f42848a4a8e9f3f448ca47458a3e1cc2056c0ad0cca19742848bd5172a26fc4fc8a6103d21ee419d8d2e815b197428489f90cca197428480ab172a2c0c4df80ad0b8e1d845c1820b067634f2356c19f0d591c263308a3a8e0b3d0c768822b1e211b062848d4a8c4b228c19789068c1b348481e41e38c2a078c54c4575a46a1762284d151008d12766318e0888bb3f0c67e8504808f0d7c02344098226325c1158cac87f718bc2e78a4e85cf2efc5fa84531819094e12989fc808f0d9c02341d38c4a082c7238d7c808f430402341738e0a1dbc9434047a46a0d9402341718a122c72068c66515cd011e3068047207a034450b80aa81a3011c068849d02e503461fd804701a2043c0e982e70156174c4148a4516b640643a2874f0eb21b040b88b75132e15d458e42e7a42e0b9c23c810a87f7011c068840905c20fec24e440988ba02ac3ea4047808e085e25385d883a71f04068904508ba085a023c4a30f82034482281d3042e011c2048fed0fb2387c09182e1193e1ed210bc0ab1a0224a43848217118a26844ae829f1eb63524229875c83a7161450b81d28f830b74068475d935a026c5db4217842e27720eec2251e7e07742f44171815605c20b9c45d01561c240b986670eb91176329860903a717a40e985e682e305c44e085090cce2fcc583845d17fd05c65158a2f144e157c0b84217945628e44b48a2713ee27fc56c8a1c82e328ac510896913ee05c44ff41d392e21962068c7c103a60cec17180d1142e29ba068c2170946285c0688408842f1f6410b8557132228144dbc5d30a85264650b8409093620aa3e3cc2110e91f0604980290032024405e80c7044a06f47f0833b0f8e30743e0475d94ee2fac5928bf3180626dc3ae8bb883a70cec17181d3132229be055903c93230b9c5de8cc7093b127c2ec42e783e633620e9c33b05c612745de8d4f03a602ac68085d3051216a42e985430dbe247c6c68b1883a7127419d82e3177a353c01781450b0e007c3e485e90ba6074c8f085430dbe0df4173449d94de12744c884a30156308a4c8c0ab1a020cec17181f90ba6150c36f82890822128c1f48b19123d127653780ab1322176424e8c2294df128c6634991867626441714a5f87fa247a4ddcdf1175d1f6632985790c161ebc0d185588f6b1ed42d58093158516362c68c0c82e72efc59489bd16162fec5fa8a7b013605ca3eac9bb0e1116fe3ea87c119ee1f62204ca17008e16fc2bc404788121314537855718c2011a384ca5f132e2bb45a68b65163a2dac56c8b8481a3469438480d1231d08161028654839f073c9434971a0220a541c7803112e11836306865299bb00ac70a849f07d9336666c89fd93fa17a266cd0110cb1331e32982f324292eb633288f0940f281c8c74b8b975a2e2c2298ba08453035c1144cc5970a0dcc5884a4f8b16293a444ccd9111107861f88bb103c124464898911123517ee0d285fa98a333146638c50998b3e5c662841d1f31331e20f8419198d336e3328ae08b1b2ca41248a7a81a303442c6882a98eb31b463a8eaa98ef3ae475f841b18ed2c8e06b8d6e934f12fc4d34a6d97c629b4591405f8b22017c2f64bb18b22179a59cc65d176105ce0a681728ea71d4c3308b3899b325440da890c8c97192c4864c7588363ab24bdc97b11f5078620783f101ae0782173cd6705ce2382600cc0112113146664841b1f35308e4ae88891282251c47b895512521d7446245ed88c217b22ffc5ff18ea486411e8c50983b344460e8235184532d66ce8e6307e1249e49386631251245e48b89210ac2246264fc4db1c512da65b48a389843082c44240019842307420d8d150002327c0b58d84994f0fc48ca4c9f9b2e106c6cc4c9b805e0fb24c8c1f30b5226425bdc5890b551d8679f8e808a2f145c3b0480d89ba203454c45178a2e2dea4f9c82f1a6e223242dc5e90bd6025c42d482f93e649fc4178c8693e73c744f98ecc993301641f64c7b81ba038c68f4b6f9436197450c499f8b522dba2ffc99f046208cc2ff499f98f63d044cf8f6098f708d464c42eb9bda0ba61748231046a32c2174cc9b047a3c72173c2e905ce39e472242e785d60b9c72642e985d23cca5d3cf591eae106c6534b5196a22fbc5f1851117592dbe5b783ec968b00bc00f812691c708f411d82351d8517766428c8b0bba31ea367cb450d9e238c5d34c99a1ca32d42ee8c9e991b00e401b800098eb3c3478f8f1a98a3323464c41bb81c606ea61ac50d083e107469382391df52dee4a8851512812da650e845314552c6658c8f8294db09245364b19997e106c7c54af9879a2be46354ac599f231d20f7d1c703de2b12558c2390cb52a9e6ff8a308c0314f479444d18c021342552c3d707c600ca502c3df16f526460fc80168e1b1c3428f851915611c365538513154917fe65e8cc30bba32822dbcc350575) (ReplayFast.packedGroup 6 0x458c27a84f921fe014c2f78c1d110501ee21287a1056a0c6c48d82e305120d9c084858d241e070431c864706be01ec81780532342458c27c80011105042608485c7084a1e8408485cd0a120cba084c7a106ce04243d082170c961e82084c6250f42042418d862d092e0ad43d641098c5a18943d082b506360b8c2d285c30dc240bc08444979026175424b862d056a0b8c0f981f9002e169c323432f8e620cbc28489a8865f0cbc6224731946a197451946258f42109418d81070b1b18944aa4107856a18b43c68107056a0b8c1b2873085cf26f45948bf505ce16340a68e748f4323ec3d049359bd6405a02ec05d0b5516262c481f10b5513864d184e08f4310943d0461b8c9e186a488c63912210f6631985a307b10426084861491f7174452e48d19e5e10441dd8556902718b440948cd952e1782456c05b006508b64bb822d047631a202ec05d1585226e4cc823b046e32ca2f7ca150002259a1f2c935131d0f661f284d507b22dda09fc60f056a04fc6b687ae884b291421285ef0c97142432547098e1228423a1c4b50e862e023fbc70b0fee443a439cfc71c1517be2128a5c8b37409c3168cd10b21109631685970636166c90786470a6e10942e6878c884b226c2cd831b0c5a191c29b853b0a1a483c2e689db119a0f342f7836910e6234421288d690e707ac19489e1195e372a2f7c89b0b360c6c31686470a6e276c29d88cd079a1734286920f115a48443b685ef10e60d8c47d8653128923ee47d88cb8cc2232a47dc32912122404478857d0c3e27f22f7c3cd24221dd43a681e90bde2be4468489b863618b42cd920f0c8e14dc2e6853b0a1a226c44b88a5079a4a1c3ba872f1f6a2272466c8cd11f52786194893112111e361b2878c93b7233c19488fe937f07ac51f442598d60ff431184248b37166c1b289fa928b22ac60488dc884b10943a5491991b207ac4df459b8bae166a3c6c2b506ce1eb4171873183b2170e578902f23e20c4c06981428b372784316831b13f60ad432385cd0a1a276c2cd853f123224b44a683cd236e1dd43a68731128a3804308836706be1e322cdc5970636409c2e1859b1209276e33389da8b87173415a838b0b86125c8cd45c383b247c42e149db99a2316a450c9db114127ee66889fa915b22c419488ac93f727e43338c5a93f32284482832911a521ce43c832910e5278666889e121fa07a445e49e1a20607a4333865f14c1276e3338894892f0ad431686470a7e041e083811d092e409457847ad86fe041e0838deb0f5a2bc2083c3130622041c3f049bf91b207b44ed499d8c5a2e8c18749999dca08f4644498f9b4208f4619497f98ce08f47474935846e08ec61b48e3926a238a4bbce8b046a319a471c8e313f631e249ac237045a08ec64745b58b6a24d2181c4f5060524d644681eb115924461608e0e821b04fc08691a290eb183c30986e08f8341e45b2479980a60032267c4cf138d071e7f881c709011d165d983fd17891d0e0c990fe8e5745348cd45b583da16d22ddc59713390cb6452832d11ad0e361c68be88b230ad401380c703a22f72230d02f06290f560e885bb001509d62c883d508c209d4240461b872a04322bac095126915461b480468a27165c1fdc63d093e128c6a58253842a194a108c0311a05011e129865d042218f402389f884a72784108c63d0422011c2894245848a398a108c3fb06c2094c055857504220fec2518015246a1cac331861b01562b5c3328b17131e2d9c5b88b5f029a15f425987990ebe154422892168e57094c2518d0887f70fec624857507f648d431e8d070cca198c0f68ae7161a2dc22bac63d0a27352c1fdc4a304a7165c129432b879a1d12129c25306ca18f41298509015a1d0c32e89bf13f20d7c16d8391000a3542129c25306560fec05681e519b60ab4332927d1692197491a8b4e87f70b4c129c66513c219743e080ad03ca094c0fe83fb015607f491a81e5218209442cf820100ae016c2718575055a49f45ab851316c515d6571851315c90fee0558b030aea0ab4738927d1705094e055865d015a18f45518a872182285c0fe87e7066a278c1fd8253153a1f24395816323f91f064bb87c112ee197405681e512fe2664156927d246a264a3e0c32110e901f63a6807c8f5718f43d540ad8cca02b23d5c50917a902b64b880ad120d0f3e00a836a842f19743e040ad8cba02b431e87c114b902b6056866511f902b631e80ad0a12380a056c217015a36c470142178cca02b41e7865d042e07ac8a885758cba2c7c15783b524fa0f2c50f8b82879f02b48a88b90842f454455140ad8c7a085c05689e1064e011c58140ad8cca02b410b8ccf15c218f42848a9103d60ab493e9235169102b633285750c3a085c32e80ad03d60ab41e0927d0dfa1c043b987ab0b4218fc1e283cf0796143459b89110b9e2d5c2cf84dc9223173c5c140ad8aea1874055863d015a142468390c107f624442538a8e87f7398c79f83fa815b18f432e8aa306ca02b22bac9710c7a1974577866315ce15d42538ade8aeb105c2ba42178cca18f44b8865d1426198c5059235042d287e2e78b369223199454a8a9d0a32287c1ee480f97322442406c4df171e3e9c26e41d38afa074a2f6c3df10190f0618f83c08b2316442f6480b8972202a032c19f00c91a4e14886928bfb12d440745138a26)) (q (ReplayFast.packedGroup 6 0x19f62748f2a87a3038c467803d00f219ec33e86a50e3a1f441e88f25074a0044249840d09ce13e43c78e24919f00f420b843300f23c9433e871d0fa12316130826504d23c3c1678ec4914340ac74d476b8252049408184dc89ef3f4c648445d81fa226a227cf29089e10ae0508086881703f444d8f23006e01c420b921b09f23fc48838dfb1e4e268c7378167113d075e2d485ee81e310e427b84f31625036e21c83b9081503160b7904f1c5902867968f2b1e2a0a140788c9100c203b469e8037011203cc74d80db091e065434a876b0d121b0c32d80a11b6605bc4b5829f036d02860798e9b032a03b469e808901e2324424780db1e2a0a142158f2901423c8c0308c290cfe112422e921b119e02f402b80c51c4a075c27384f309ee0fd40ea80f500660ee4450914e83af1bec6c68ff10776075c450cf2705b23da4130902c818b031406084f92235117638b8c90885702847918f15050a03c4648806101da34f401b808901e63a6c06d841f229219ec795848f032a1daa050cf15050a03c4648806101da34f401b808901e63a6c06d842b1e4a12340508f29083a452433d88ad0ed502862158f25091a3c5414280f1192201840768d3d011203cc74d80db087e231434a8689119e016c01b85a908ba2ef413080a112d611bc6d984db1141233e0448c91006e17bc32d48c581e63a6c456c1951e5511761f5851d08de1ad46d9442b9e2a0a140788c9101da34f401b808901e63a6c06d80c5017a10ac1d88f711ff6139c22e84f909e63cac712848f032a196c1fa85ef01ea0754456445d9ee210ac06283b11ff603c464880f31d363ca42738f15050a01840768d3d0112036c0608f2b0ae6123c0ca90fb1686059c0b5854908ba39ba43ec92d036a21f2461cead03223902101c2031af90e261c4865889a31d34268489d80f6239c44e83231201229e07190fa914b18f42848b32914316a41f34113822620ba036c06d13d1227e1d4847105462d5404f489b89b6379a44cc01d227d224e0e08d9291230e447904875853e21d2441ca81173a198459a487583ce346a201c8c90806223a437cc7d1dbe1074771486b8ba62d720a6cb3f17422ebc554899b1642053484f48598bde22a23f8c3330c5a0cf23efcc8d00f11f0e03d8a488f4322a4449888b111d1c1632f8a288d4341d47ea85aa8d1f174460c465180ce023c242907a893b01ec24e8d008c3716ec86d8a9b03ce29620a3c1470a66021c04280c1003605022f7c8e314111756198919a8b9729a44d98ab28b7f06b43f04409997a33042a58c5e87c32fdc582820b14550e3e472831d119d0b3e1678c1905a3159432c42cf8ba245520d8c98103610ae61a28f47208e0b4212ec0c301820e3a02ecaa500b908ae352871f09e2122c8898286828f05140a3801b22b5044e12e8113057208ac20484ed18990ae664184ed1895044e089823904664a1212ec5d509da38643e18c4e80db1a3c036425393de27c2102c6671425073e19d85cd06ce073c063835f01920e3c01381450052089405e81bd05ba16fa0e7c2db06ce094c19d81cf245e37f432284e4839f0cec32281ce83c727546da41cf84a60b7427291a91fa21b8c1af8d8d039e0cec328825d07c20ae41b284df0c16183c25d81630bce0b3c2e1820503c50b3e0e08391000a34e42e58ef9199608e47b3425d8dc636347a3904702c6089466881c10722001469c87a10b95073e12987930676194429b8a8906ca126c25187b90d420f14823822505ba0d7c26f91af0c86183c1df85e704ba0b3c4178d3713a627640e789d6859f1ee46c686530722001430d87050bde30ac1678f308d430b74272461b911a224c4488899113e38c445345ef90320b3c60f841d02250b3e45d88b508a6230a129c367218a0d943c9865104a615ac29f82cf1b1a17bc37181c10676190c185801d044a20bc88086a1111917be29f856b06be0cec30d85c30bdd094e19d864506be1e4c32884a31b1a0f9c129861a8f433be4665822f1e691e4e5408f4a8f1b280c3308a1a8e873cfc13d47318036326a370c9d508c919462e8833a8c4b198444a461b8722001462845ef905e22822eac4091dbd172e44b889d114a25b443745c38ce6405a2d3c859163116466aa8c250836354a2c6c06100ce32ea28bcdd51872106c6e944259242256c1fe894286ff145c2a281c111123aba197ca4f1dd10c5e6fa8d4306824832159d093118908b63058874842f3c94107c48b1e5504fe04b8095103e17fc435407b8f420d9c03d80bd018e083c3d08217045a14240e882b5063618dc2c882b30b062a0c1af861b1ada1f7c09f81c50b9634fa116c2170b92083a10bc2b500f6083c06580c9018e02f4013831b246e0c5c0e885d10a11083e03d84250fe101ee03d85c700f610942e6858c80f71e8403d81098ba21f6203dc1090c721e84212831b00f616342eb8647245e085c1b28109063618e43d082b5062a13d4488822d177a083a116c31b02121e84212858d241e0d9c4a581c1045a228a10bc7a1021218e418d842500f6163481382b50bae0dec1b28b09084a1e8448d922f063604242c6920f06ce2d144a581c106fe24d41118deb01ae103c63b8957114625fc44d823704761944654407b821218e43d082b5084a0c6c1b3835f05c60d942c68743177a483c2eb864703820a243c9807b062a) (ReplayFast.packedGroup 6 0x24d206dc0b51e4a00dc7948fd5192210747ea8c91076611e402186e31a7a02d479287170d021d5406d84c90882385a06dc0371e5200242b8867d0a4502d600484a31fb2016405a4037808604ac0998183006e3c8c02c84db07621c0c8648e170202071c8a5858319a500de0508009217a32440998d3d006e037404480610ae215dc74d8f2b032a036c7938487075211c40b58e6f031206ec0c887350e7619fc34880fb0d390646793804308aa152414181ab1e420e7c78a418981ba00dc238819500c21b1c36286c30cfe1a248f480fb81f6134c14d8f1482d705ac44f40f1892603c48838d8d077a0eec2de8e07246a185415b818881e303c4860819081b7002409584930306010c7f8920f09f21d94094850901b6064615b82b5031300144484183887204aa099c0a10012010c85e8c91008208840998ec5007615dc23d8e9b1e563c9c13b80e3032a121c0478f151e1e09fc55841338142010c13c8040825711240958f2300861b8c69e84db00b2002479585771d36327c5b6812708f239bc7f68f2702d6152c43f412b801215dc74d8f2b032a028485e8c9101c6085c2248f2500ce15c420d803d00f219ec340867f0e3e08ac36491271c4a06ec27380fd1dea050c2df87e30cae3c8483d83751241010e02182d680ff3f546484043808605fc7374043830a3a6c03f8c91006e03740218f2300b200240b3857104121b1c36283670cfe1a2438b809f082e11bc0958f29083a3c947ec80b58b8e19aa03fc0431faa3c8a03bcf2d050a3c52021c04301ba037c4508c908087002403b8f2900fe389402181670ae215dc74d8191185e231478a407f80ee3ca400481670ae20284795807f192215dc74d819503721b1c33f871706ce102a03bc167014201dc712817f016a39bc2868043001215c420f80f504b61c5c2378f270d02124436482091d3643c471d8639204246cc7ee8500816b01fc648407787a2010c0b380770e4a1a34035809f1e4a11bc2388f271fba15240bf8e6f032e02d203bc167001215c47fa86c900ee0edc73781771d3503d638b80dd22710026004816701ea105c0998d3d089a324478a88c50f3d04ce0c4800980120284099847b044104ce05083bf1a7a04cc79180f5082e1c5c33d871f089210d47948f2500d73cb4246867d2499002607a86a90142002403f8c911e4e03d420b84351e4a01ac69e867d11f501ae0998f230142002403f8c9100d6059c0c18e9b05523caa0bec27d01b101ae028824b1fca002679381331e4603d420b80a11c4a112421a844d1e523c9464884ed007a01ac47d8e9f1a7a1c9439482211fea1a14237807722921bbc7378e9b0a92068c004406b82663c8c01e80f5082e059c12d8d3d030605f474d8e6f00d64522099c44101e9004638f86a50802004409942d7831234f207ac2d704960fa429f84e701ea3c8c0508e27192200f427b82d91e4a1f442fec67b0e3e085c89342d98a7e389c24988970b9a174407885ef22960b6410842d784960fa429f80a11c4e13dc07a921b0b9a124c8a580f105ae34122d1c97b10f515ae050846f08e22b346f98ad11e4d141e16c873889ef0fa4125854689070ab43108c6487d33ca41258a651b060fa222cc57323b645221f4cf29049615aa0ebc46f220903d607a824b00b213da0a9c1d70bb103fe7f28e2481eb03d4792824b020603f407f90091c4a39bc0cb815309ce01dc8358ff50d8e0fa47948fe91322141c315891508b232448398e9b08fe34f40b580df0cc206da22cc681083a1c5c23f8d3c87d3054c12587310a8e18ac1edc5a31885054e12580fd1c4a03d4792805902a614fc7944153814213b4441841d07b503d602c824b21920ec41f4846f0bfa39bc3558703005a03d408080fd1c4a054c2c18cd3188618a4414860082a7065c1d883f10822103c6538f2709ce035c2418f2b00ee152c35386b30e66054c22c833f04be4862355c6ab0496016486485a3020604041d88c430b7a10446ba862b18311aae12580590d5517f6125805901fe13de355870287a313ac79543bfa17a3242125c0a107a213dc79183bf1e4e0ea412591051e56463c2fe86f32436202c3678cd10a89202e86089168bfb3cac79284c91e52106427482fb110617f474d424b877e11241e884c91e52105c793844d086a3244792824b1e550efe1e880a1092212ac1df86a988923ca21dfc3d1092213dc28691b1077e137227bc44109ed092e1d584e905f624d474d824b1a7913de1e880a10d523c9426d8f2900b22b346f98ad11e563c9c27488671a7a24d41edc08319210f46050846f07a2202c27b8f250926220423f83db00b213641ef8f711a7a3fec00a90ff01061e1e7628c911e2a17bc13487869103202c26e84b50df513de1e88f290992220474d84f71e4610641d388ce926b107447d44f788f23c9c4408e9b07a23ca426480a1126a107427b49358756233e17d8f2a91030f4444083db09b2233a48dc41d09da23ee8618716919f3ca40508fd5192210740e28a810346069449084271e563f6c49c48819e523c8c26e91b1096a096471d8f2b1cde389427588810e290f4623784c909b615a41e847d180f21c760728f1487a33c8c3798c911d36038c1e888cf2436124c7968f15050a1c7427380f1002a3cac24787d109f239bc7158e248fa30b5c0bf835306d51c762a285cd1b19))) (q (q (ReplayFast.packedGroup 6 0x8a04bc1ab0aaa068469e8f2b08f63ca404b81550346142c3718e9b19220aa479140978142068469e847b012e029c3dc801b1bd1025e0d581a11a7a3cac23d84911e52025c228817902ae3a6c0598467037632440718022837701240748251006502ce2b980091b660e941d983b91e463c94265841909d202ca0d5c1a11a7a3cac23d84911e5200246d98e8324863f7423281791e463c941d28e9b0996106417d41a183563a6c0d08f2a835711440dd81ab1e5506ee0dd81bf886e10aa0ddc009037602be0578f2283773c94794844d009e389427680091b6610640dd820f2499013e79480091b6602840d280830036013c0a18f23233e439a0ddc4cb0a4a1c920d0c451035600246d9803f1e52028406f819502de15cc88c81b908de02bc3638f230e461c547928437034106ae64880dd004506861dc84951ff60fc47f88d9d1fba12ac396858b196a46cc30a835b1c0a13ea040c495014210cc7f881650d4e1a240d081ab1d36038c06f80b5192234f42558049010106ae0d1908883431a6c23d80ff1a790646219843700473c9c79480091b66324401c80a10922008c0c884ab082e01e433d871f088202847948f230e2a0bc47924191801236cc01c80a108de11ec23c8d3d1e46107c07a816702de05b474d81bf1cdd063e26589128047324409d85711e5200246d980391e46107c26580790cf61a0438f87550e2a148c79284e7004506260048db3007212442498f271e4a107427490c300f104ee64881891d8a02842518f150bde3cb4072828502761a0c37a86cd054a34f413091f4831301842208571001236cc02d85a90936128c78a83e7068a0fac823866b1e5a0a1454c83b31e4a219c26f848d1a7a09342a68e9b1e5606540b788a683070ecc3698fdc82d710b47f84165801236cc27384f9145a3892096c44509ce00246d98165025a13e47958e25033e37bc7fa86810e2e111c64841658922053e23c804b0a9a3a6a09bcff502670a1c795412d882e12541f88ff10012028423c84ab0b8e48141f3412b811200246d980a101ee067c8348def04fa1a9c4c686890d6a3a6a093c0091b6639bc0b68c9101ba3c8c1538f290922040e224854c820302840e240cf99fa0d8c0b240a98d1a1b24886406b8142441472b4041801236cc23d80b51a7a1a2c34686890112037c83586c900d639bc02089631f9e38942738e2c80d7037c0048db302de063c886820880833c9403380091b6602847958217032a010434a8def04fa38940d48ad080973c9424880a10096033c648844b09563cac0358d3d009202a41b4850a819f012c79280091b6601c407180cf0cf61a04364810102ce05bc69e86e30f72486c795822b1c4a0d848b14101892202840808449095504062b888ad0371033e07180091b6600e403880b700f2486c1d98fd10aaa30c42f7404b9e4a06bc0048db31cde03e40b4818f0096324401c80e3019e1b1c362867f0d6601e40a8809d2435033e0d78f250096324407180091b6639bc0c78169217d012e73784910012028422584ab1e56012c69e8049019e029a05ac0091b6611bc23d86b51a7902be1d9804f08861eda04ec5491fa101ae2488571012e00246d980a1007e01ac74d85770346263413e80b5015e06840cf8f211c4a0a540828f0f1e2a0994080809d02ce057c1c090ea82033c3c79480090d161a1c39186dd0e2a3c8c1d98fd108d611e48d485db1d02470c1f78ec4816b3ca404480b501ff038478a40b589d2122c033907b16861c8c2a487151fa23c8a035c0890916019c0048db30142065406f816f21f606e413e86c715a241ac0d48e2509e237ba025c0091b6600fc044848b00ce15c407c819b02da012c79485771d36037c1048c2f21f61b14130827d0d6605440a78549067e091c1798b9f1e1d012e0048db301f2122c2748c950a923f4479180438e2a1c8487c404189ce13c46fd8e24806f10ec88d400980d63c9405a8037001203fc0208b4b09ba12e437d40418096389407e80b51e4600dc794804309de324420f804081ff01ac79284930096389405a8f23006e3ca402180090ae21a043aa810101fe10342738b4b09de324420f8527016a010c0258e25001201ac792840d169613f407e8ff30a0e128c05640ff808600dc05a806b1e4a0eec26e801f009603fa080c06b086a3c92025c06b1e4a012c01781010206036e249834c809702d479180371e5202840258417083e389c648404b9e56012c73780371e5200242b880a109d624dc3578ff50eae1a0429184c9077e010602180a10e2e34f406d8040809702d401b8043009609648ab91b10255012e795819f006e3ca4275806b1e4a02d47918043001215c40508e9b0096324401e80fb08b219ec34086a50eaa04dc29182e5099202ac095812702c616e402b80ac8097012c3c8412b86be04a207dc03d229101ae05a8f23006e3ca40048571083201ac26480fb1c4a3e4c3a8822b1e5503ee004806b016a00dc5a584c91e460e9c79484191c76233c74d40db86ca04b2035c06b09460022035c0a10086088469e83f300d6389410b80da80d700dc79480b51e46106402184ef19221c5c33d871f00d5036e0508043044234f401b8f29016a3c8c20c80090ae213b489387250e521d5434285270e2e02b483a8c90816b00dc7948043016a3c943718d3d01b63c9c7ea8c910cfa) (ReplayFast.packedGroup 6 0x1ccc2b881d708a902d61d484710d6a2d5422a40a3a20e0eec00f802f0302028a059c07700463c9c7958487032a023c03380810d29012e02180231e4e01fc79183a91e5600246d98e6f0a961c3c35c873b054611c41e48d3d0e6e012a021c0091b6601fc79180451e56008c79380431cde03e40b4854b024e0452021c04301ce3c52021c0091b66008c7938f2b032a01fc79180430ae2031469e80b1016638942d780b4818b11c433640b58ae201dc0048db300fe3c8c02280231e4e3cac2438195011e324403088a720f6059c33f8cfd00f245642ab921b0986441a059c0430ae201dc0048db300fe3c8c02280231e4e3cac2438195011e028407b85df01e241a40b38d3d09ce13c47929107005e007c1dd80a381660eb2021c07f1e46008c79380091b66010c06a81a9159a389407b80f11a7a033c0048db301ee018c237807700463c9c03f8f2307523cac2438195011e41a434a84e709e21ccc7928455220e104c2af8567171a48d45eb4043816201dc0048db300fe3c8c02280231e4e3cac2438195011e028c05a80c51a7a033c0218c9100c241ec33f906b00f2486c24981650082104a021c0c50085033e071804a818b01dc03f8f2300463c9c7958487032a023c0048db301be05bc23887bd018902d600489cf09c5028e049807f0012028c05a84e306c6382a051c167016201dc0048db300fe3c8c02280231e4e3cac2438195011e0284648806101c6196c0a7907b24361a8c8358165220a046488380a3058a40b42f740b580fe3c8c0118f27016a12641508d3d08e2248a05ac07f0046028425582a1090102c603b80231e4e01fc7918f2b090e065404780091b663ca405a8c91025a39bc058854901d2033c07d40e980463c9c047807f1e463cac243819500ee02d464880091b66132c1d48417086e0bec79240b180463c9c047807f1e463cac243819500ee3ca405a8c91001236cc265857302a21d4407484170162148a074cf29001236cc0118f271e5601fc791812d1cde023c243819500ee02d464883a901f604d417687630e6603a209ac1a90046139c27491c11e4a124c88384130776471c2ab813482a3008c793808f00fe3c8c7958487032a01dc05a8c9107521c6c074c45508de11c40748d3c825b03e40b4854b21f2049e337870e82073cac274844e816310dc2258f2509d23ca203fcf2b032a00246d9810300fe38940938e2d20d63fd4363868102a202c40db8fd5192204b405b41519e5601fc7128127001236cc07b80231e4e121c04783f51e29049e27384f1024d01fe0818fd5192205447378093035205ac794807f0a92033a0b5c0e300c2008c7938f2b090e065404780a10ae606240be88a680ff01fc7ea8c9101c6018408180231e4e3cac2438195011e055c792816b07fa01dc453909d0ac61d9c2fc8f2c82d701dc0118f2707563f5464880e300c23cac2438195011e194434a869d0e461ccc3b4840708b615bc2f88f2c82af13e47b841519922038c0048db300c2040c0118f271e56121c0ca808f0a96164c38786b70d6202ec36181b7025b0a7478a41279ee23c9203fc103025a39bc0498127035201fc0a7c0231e4e3cac2438195001236cc05080610072038c03c867b0d021c7c38d80130d9209f40dc80d909263cb479283ab1d3e3dbc2af85f308b5049e79580091b6638947ea8c910072038c03c867b0d4a08ac093412d9e56008c79380091b66152c39b807e824f38b4792810589ce3dc2081c0091b66059c0b786e31a7903ee0048db31e52132c0118f271c4a03dc15080f11a7903d66d683690dc503c623882ee818b42d434a40b580c2107c071903501f5025e3d98c730de1020606f80e31a7a012e1508c9080870a8469e40418b9a14f2011c02301023caa011c0f11a7a025c74d80091b6605bc0218f23008a008c025846f0082324490d80f48103025c74d819501e234f40048db30922037c01180a10866020427384f902ca389435380c50d1215c405a84aa81e311ec07840e98a160da407440f1812e3a6c0218f23004600246d9804b08661a6c7ee83f1234a171c40780f1030224ba04bc023012e34f4248847b020502be2a4846c812f008c7a2809709ce02640448023001236cc0508c9101ba02bc0b68e6f020a125427c898d1e56389413e80f7033e41a42478f2c820b324427380431e460024792921b0bfa1f7a057cc9101ba00246d980431e4601140118577015e486c07a84490ad502be04b80091b66010c791804500461b442378f2b013e45b40b240978086008c7a28097082e3fc490d40978012008c0218db3012e39bc0b68f4519223c8c02280f508de049a04bc089001236cc04b8e2501ee3cac0cf8ac104fa0204792821709e203fc8344081804611447f880810321029e14384f10d5e1ca48934097820a2592021c023008634f4096816b092210fc0a7404380aa028423e80a706d247d2011c009034234f401180490086025c791847d0862060a04bc0af02ce010c1dc8495012e39bc795819b001236cc07c81a11a7a3ca487c869f0d6205442a4847b08c902be0d08d3d0046012405080ae8087068469e80230092028402180af88f6029a021cf2b1e523c9401180091b66025c73780f902ce010c05740239e561144011415583da2742059c3610149025e0d08d3d08a211ec795809702ce142c011cc910e3a)) (q (ReplayFast.packedGroup 6 0x2d605a82d11d0102d62c285ab0ba21d3c50b8c188167266c5908aa9212a2e82058cb330299029e2f78708814b159c51d40a185b60cf202ec33d0b4d003e1c8849d010a442c004800f000a004652b8cb6801f0e441298cb71eee3de420d8b6e801b256451383fd1431002e1b0835f00160d8c0fe800f004a16a43cc848080170034007800d0ba60d8c1af800b0156174452e8335004a155c25e84a306fd002e008800d06be1264252805d1c2a16ac1c0913700150176006846b07ae0f8c68e8db90ab6155c019835524a90046006836306be0d84012855b0126056c0ae8557231e183c2ce85ab17d236b47ea821900b900361af80a504260094058800d02b6156a006c0a504260d841b184a3094a2fa400681c318de0d8c1af855b069e004410f8298802317340558a5d066a0acc7488ee7178e3314050400d8ab60d4c1b080a5093e2fa4053918d0ab60d8c2ec834f053200441128eb1003a12dc006830b09010046251855b069e0d84052821306c612940e1835f02ba02cc1898645212202e48d48039016a004434c40398b6a00e205ace951b163a344038e988023128c24f8503129602d42d185dd179200445a9841f132902ce2ad83010166191a05ac475036a186a059d1611bf502c600c8d6519b9029605284631d65029e10a8b92814b0d542ad40a386120e8a050cb89180e06d44e340818262375a027c07b009d004646588dd0f9e01fc04080a111b6144c46a85c711ae232419b80ab0ba6329c3b0888f04160042050c8c90b9a235c040888f0b86082c1998012813f26e446d408180f6100a03fc38b071a490203cca5f128101de32583310b92166c24b4063a40e16c4736872680770c6c031803b00d6013a01dc31b00f23cfc031807700760d7c1298ddb06ca223201dc0770636127403c8f3f00fe3d347b28ef71bb6023413f808104f60d843238d830c5208941138fa3005a00c406980d7029210547cd85d706d21234150815f199239fc01d80e522ea2ac203fc31b00f2018c129807f00ee0c6c24e80791e7e0d8c1b08081003a34dc0528647018618a411340819392272c18e89cc80ff0c6c24e89f5044901de24e831b00ed01e624e831b00f208f411d80771dc501e618d807913ea0894113801d0186175c0414079863632c411b8c8700ef27d43e4406b86be0e42031cfdf0a122952027ca490805012e66182331ec101267248cc28087174c4144041885e2f0a01fc9e703d2290201cc8bf11aa079c451403787ca368c6e282391871008e4ac832d06f204e46eb4013801210d40084009806e324400880231e4e023c0048db300723c8c00984e71e56121c01f841f1e5213e471280f7033e01dc021403f9e56004c0048db3006e3244008803f02ca3fd4340804a807f004c01c8f23001236cc794919f031d004e00980491e55004e008803f081a0eec20980391e4600dc64880131d36002420f8f290aee138c0204049801236cc01b8c910092012e38e8d248093220c0118f27090e012401c8f23075219ec38d84550ace2a044904049802200fc206801f00723c8c0118f2708de11c44338d3c807f124c00840398022041401b8011014200e409d91048073004407a8d3d1ee2002423780391c4a055c8ce852f006e1e1a01cc01101ea34f424980231e4e3cb42448f2b006e324406e80091b6600e40cf812b1bde39bc353816d214500de0df801180263a6c7928011006e3d14226804e806f004c74d8011034a3c940508c91006e10748438f28806f00fc01b80231e4e3c940098e9b11f6018a01fc01100263a6c0d280a1037900de0098e9b0022069401b85770026040474d40379e4a19f479440119e4a389472a8037002200246d98e2500463c9c79280131d36012474f804b0d4e1ccc34487190a923cac2a58e6f00d6059c0bc8d3d007e03fc04f406b80263a6c0d1841706ee0582031c1871a79012e7928e25001236cc07b8132809300246d980f7026e1c9201bc037001236cc64880111c4a03dc0118f271e4a0eac242808f1e5a3cac0cf82870d4e1abc399872908ae101c2f980438e3a41a201bce571c4900460048db31c4a03dc0118f271e4a121423780371e4611c469e80112436029c7954011801236cc07b80231e4e12140098e9b0092142c1e38feb02ce39bc7948197083213b487c80110d3d00de712846f1e4a03d469e8f2b033e03fc0098e9b008632447f38f2909da00246d980f700463c9c242808f006d010e0118f270086246c794404381ba00246d980f700463c9c24280131d36023c21f857700d63cac0cf803780ee41a2009cf2b032a008c79380091b6601fc791804500ee02c40098417089610cc6488f2501c601e433f8650802702c403b807f1e463cac0ca80231e4e00246d9804b0086018c69e80df08e21ad4062868b0d0e1a242af906b002602cc71680611e4a3894648849302ca06a401b4063816201fc0318f25010216bc90d4063809602c403b80231e4e3cac2438195011e028405184f902ca38947fa8063019e02ea040c077001236cc03f8f23008a3cac0ca80231e4e020432887230cfe03a2021c04b008602c403b80231e4e01fc79183a9001236cc0228f2b090e065405a8d3d01ce3c94040865101661c8c33f873308aa0f24074c0791d3e040c64840e780463c9c24380091b66028405184e709f2059471286a70d5a) (ReplayFast.packedGroup 6 0x3c61b480f101b903d6108841081e31e4c0f5859709460f9c5cc82c5025217340788dd31b4e191414482111bca30ec20e914b1bc103c62e6879309462e6416286d506f206c41b088f310ee0f34077c11101d103ae1da887681d307ac166817b09a21bfa073c1eb1c4103962f780dd81ba199444a40e18faa03764548cd10c4a22aa06cc331020d033e18e8482819b0ca443a40cb8f921d0a064c1a7021902f630486108017002c26340bb80f60e62001c0ed000502e602d899e816f2a043c640b197be2c1a050c1ed0afe0abc124909718e22d1c37e86f7008a1bac3c2870b04de09b42f085e3221e03840b68471052212240cc907c813f092403d909b0fee1bda04dc3310c5a0ad41bd91dd05c5009691a86530c16155c8a88cd1004a027c04d8579089220d450b84a31055027e2488a308137285c251809b0ca6182c31385570a12268c6da409b8ca6182c0bf8558804b45446688a170a1219640d386530c16155c2ac802504ba357202ec509066900064428001123900ae1578adc804f009c29c85352079009e29a8d2080130024007401798d633fc1ee400f91962372004ccd1013d001e0048007014217442e985c7001e15e48a880271069003e0508007094602e405b80bd06c200ac05e8361016e171c00785d10162026c05d807b0172128c04b80a10ba625646df801713762ce402e8744817b126c05b8007016202e42518dff0aad02de25180a10172171c00383650f72003c2e880b1013602ec03d80970ba636fc4688009016e033c2ab40b78b52013416d82e1176a31d42c8816f0a2d026e00780070162384c2e384a30172456400a849b019e37fc2d2843d0f91003e00380b11c26174c2e884a3001202e405b9159002a126c6ce846b019e15e46ff85a503f20d7c21e800e802f174425180a1012e02e400385d30b8e25646df88d1017a03241b2835f0f721c246de809b002e305204dca851712026c14f8d4c802f160406e85f1002e16cc536877b0e8e2aac3e040c98ba2171c04b8959017a128c05080b90ba636fc52e80cb06c236f402ec0dd0192311c1e487c1155614443a5897500b9032e52e87091b7a311c68b83c91776079c3e0851106b103265f18b5111b21e9459740b7816e02f604b85d10ba62ed205bc0970ba2171c4ac80b707fa1f0205bc0970ba2258405c85d1016e3052015c02b025d02de2e380970ba2256406e85810be216cc3bd8783000e02c455784510aad02c600385d10ba612f425b8543001215e2052c4d714c50286347800706ce02e4251836909362a9a04bc0b9007b2814055402b800e02e45934027800e128c05c8509110e463c235812e802f187c2f880e4800f00242bc80070ba2174c2a190c10d1d001e2e385d12122174c2518009017202c42bc8d8d08d2005c013849d000e0cec6bb803d078a16a44b8802b138228ac51c8a1d144e0f6405280ee807b028471f400780263e242c68ead19763e347c78f59011e121c0ca80070466025c33f8f79016e375426d85bf00263e2465d8f8d1eb23dfc461808f090e00f40fd40278ba2171c01340178b8e174400b8027804e306205dc63b1d61009e32986590c6619ca00bc009017211a405885c70ba242442e980170676009c05d8959001a1a3c32c849d0aca004c2ff820b162102ee00b8079817202aa013c9710bde003200bc0090b8e174c05885d100f2005c00480b10ba216940fc8255067a08b200bc0bb001202c42e880bd002e00a40138d7f09c602841164017817a169405d8009017211a42e385d3016236342e88017045a0f0c54f90510c66306200bc0bb0ba2032400b81f3067903262e890a0817b02ec00480b10b8e174484885d312e200ac5bd85ab001a2b0c00b85ef023a0cf205dc0090b8e174c05885d10b5201e64b8807912b102ce4be88fe816314a42bc4077982a36f42298d588057032401482230056032c20680bd0032020c4b8886910ba207c4ee885680d342941db405d96622f9c0668ad28013128c2e8849d0aee12a424d80770ba629d42d485c70ba202e4058800906be40b48a5806900ba21aa034c3890cb20e148178387066a02ac09f80d8801301dc2e98a75016215dc2d485d103ca02e4004836718320614272833d0ca6430403486590c2e1b7c14b82eb0f4100262d485a50b8e174c1b5850905b60b5443585a71b1a452c55c87c901560e440048dcf00221c22058c361016201dc0fa80b908d236d41b48b59017502c61b0807703ea15dc2e98a750b52171c2e881e501720da400a8d8d0162194c32c8a310c660db419a80ab0b4e02ca058c5c70ba600546c6807706c207d42bb8a750b52174419e88110b4e156c2e985d100ee079405840778ba201da072c581119a16ca06fcca11e8208e476740dd8c3e188c5f840cf9b6a11ac2c385aa8177126c2518b2d098a1562053cf611de608e46614077a12225c403b836306ce306419e865900d20a5c42c4077894625c48488577093612a42e985c701720df40de898d034e069432c8077067a029c07585ab1c1a02ea03bc4a312e242442e985c7019e0cec15a80771a1e088c384882f063218e436f4077983601da067c97101760ad4706830f234216ac1118077152502ee1138858814f0df42bb833d0176029c062c22723f226c205dc3cf06d6104c13d8c410bde0c3c5138a3b13de01b205cc5d11832)))) (q (q (q (ReplayFast.packedGroup 6 0x483c03685370c82173403d831b0f920894758801d03b60d9c1a8923d05c501b620b81870c9201ec1c8817d0636483c44e86470c1618a40c484dd15122f0c002806c831305f418d920f113a01ec0c1851100760ba205cc3650171061e03d8187009d05f63e1800902fa01ec0c3c10111dd05f632f817c830701ec472417d80f623a20bac661129104f633187a30df204f20b5c015000e15120b1c26504d23b4a0aecd430736099c76c415188f2385a040c541010104f64698ad702c502fe05f890c8233002406e833903ba04e205fc66712a2128c08c866112c2199c4a880251252192c00480bf11da0ab40038955128e185c318862f12822564259854f094e247a08cc6610ca6258205fc66122a22582047c36301fd02360038888811704a40e0888902b902263e68f8a8007000c332813d01161ffc08c800710a202fc419808f107a0544044808d04de43b457d408f80064544047415186d2209209ec00300f620f41938808823304f4001408b8006022c04680bf106604640a8816b18e221046d8808e82d702fc4198189109e001c42881eb101105460b38003008e2144003813d8cc6213a08cc00300f60c8441e40bf80060404047c65d10a9000e3ee800302321f2a001c7c50006023c05f87d2811f0024080818280071fe42e8813d0006023c0f681e7102d04f600181e50ff218b409e810106620ad42ea91bb0ba217340a88667102a14dc90787ac82a307a40a840038ff202240468003020217442e687f502a215f437441518cc22192001c00301120234402829f011e09ac2cb86ed0d7e05aa047c8050112061c3fa8ba5106d000e3fc81510b9a0b1408c81fd0ff2023c044808d0fea000c6968d3523f234ac69d85b11a66175c1f84003858a04640fe813d011e023433b80031daa47e476588190f89000e08c813d0005054633380070fd902fe18e82ad0112023414f81e7017d04663fc8cd10ff604640ba808b011e19841b0801502a22124389875f0aa505d6330884a8233064408c802502ea0d8447a417582320d840be411982ea04f43ee8119100600943338800823305d43ee87f90312065c0cc8861235e043c0c7808b0232179403d883e833300943f641978312022c0448191020200944698d89125906460ba87fa831f0d9441d41898cce1f720bac6491b221fe409e808b011219843ff884f06c20d94420883310361c4c35f918b108e05d48d7416b827a20cc0b58837000e234a0c3c5cd0ff10546420881b06ca20ca09ec13d02a21b9c385818706c621120a8c13d06d220c40a888530112001c43192211039061e429808b011a206c1a38839020221b20a8c13d10a6199c42f413d827a05420c1c6610ff503b6248847b01da175c255415199a236440a8417d8cce21020a8c84f0cc2218209ec36906ce04f441988230112001c41b85cd0fea15f40d98804827b0d8c044808d0f961f5c40d87110dd609bc00387ee8233465c40d40a186ca0762000c107237618b48138001056a2f4c53c815106060284327831523be1caa000c36706ca18b42eb90270136483c8dd811906be040403d860f017a04f427c916300021cac8cd80511cd203460e08c750b220cbc5d38269021900061b381c106ca0b8487f80530001028615a81510606118204fc04700160da4624400b9aae198c08088d303da18f4529800b0a2603441568afb0cca249c93e86fd16e21dcc50585cf17362a02005c10111a607b431e8a53001618cc3328dcd013e19546d8836d11ea425c15786f724fa1c2c5b882450685027e426884f0202234c1b18b7311ea028404f400b84c2165c0b380470cca198c6ab810108ea07f4056803d0202234c319807b0caa36c4005836d11ea42545b3417980321d6a0b5d1830ff905961d889c482b748146a5404598ea3aac6368d931d4601145e8412582b604920b1c2c711a505865088969036a28ba0aec7b11b25056e09e863902b6057421786ba82bb11140adc02f02b6326428e811d1359056e00d84c1027a0b04017863902b6072c48884ff0745056e00d813d0c72056c4a78fe91f59056e61e8331000e432a0abc8d3212e23d20a8cd6d2341053e3828a22829b00540fe413f8b524772095cdfd245e139201fc12b007e2aea095c1eb025504ee3f391d28273082c18f8012826f10442098031045104d620e8eea82673bc41178cc082632fb45878be1175628dc2578511063e257a096c9c302222f82095c1e714e1049e11c8eea80c70a3c0314119a00a48bc8cd4115896a1402086c871116206d445e410590fa23fa081c103195608d478b410384622802080ccd10a1103460688b0681ff03fc5d688f681ff03fc66888f881ff198447840fb853e07a410140f18ed61392075c79301d6165c16285cd118203740fe85b501f603c445c862b19a214c446390910c3e03fc25188b505260f9c1e58c81186a3bf207fc8c107e2124c8ac8fd7081e22ec5a5914f116e0aac258908081e30b142cb81fd0b9a139c6c683fd01e2191477540fb80f60c7c45740f18c460ff48488f011906107c4e08931040e1db43bc915e81d70b1402780f106d2165c25182930a6e17341b082c5140e2034305860f0c2612ec25c864702c60ccc06e81eb05e6179c07584e505be1dac5258271003a09ec4958dab063103ae2cb83c5138a411c15c86e301d609ec4c3837d04bd) (ReplayFast.packedGroup 6 0x7d452e81e5212e1bdc15785c712b2008c1b485a90b4a07c40fb85d3000e199c60185810cc2301c860817d0056188c0298e5109662fca029c45f13fe385454f80b90c6625e2015c50d0bda20a2011c5d1001a07d452e85c7000e1f2419a8013004602ac4ac80b12106082c837402386c2008c01580070b8e174c00681e503ea174452e866515d62c6c54e8b3b16e21874290888a808b018c4f1402b8ba600341b080230ba207d452e800703ca186409e863f0cca00547dd402386d200342d483af03ea0d842e387c90ba2297419a801303ca174c003895907c20114011805b055a00aa011c0070b8e17441b4800d0f9207d452e83350026008c2d485a50ba609d40e080530f26452c63a405b80b604e44c18a6b02062c0202dcda912d2040c51040459516082c4f54023808a0582006c5d1017601fc2e8800d011a0dc4003801506d2171c02e810114ba016c0948081004602ac08c8a42811b174c2e8816a80ff00342ba807e801b001c2e88d4b22a2174419d800c808b2564058820b15da06d44c1400d800e171c2e98325008a3f541b485d3000e25c42e885c7008a02340a9816101222ea45fc8015001a3ab2048c9710ba21c22046c5d1000e01b430340458ba6171c2c482250b56161c2e8836514ba0cd40468261000e25c41b482a100262fe48a582710bde0584022408d800e174c2c4810b04f60d846f9825e811704b409840898cca23fa03bc5d7000101960008367008d018e0a58a8680b7297419e808a8087194c003860b0c4e18c42e9804307be27b2021c0430202378c8c781010086378c31786310c1218cc313860b0ba6363419a8a5d0156001c350805b0b5227b202dc05b1dda3e2465e800d04723d6a02dc95917822e2c5b483fd1dd632ec11c8f588087010c02d91510e9e3a0432c91bf084d016e0218101232a0bd474085850b563b0485980570fd211942cf819280873a042c2810100b616ac167850f2182010a02dd0c10202465417a80430ba60542021c0430ba226da021c101000e45442e883351d02171c7df8a5d00264654797804312b2174c414808880871744003805b00863a042e3800722a23efc8ca8f2f0c7a0404533833500263e2c7ca85b10045016e4b882cf1d01014e1448dfd0b55000e001869280a3000c032403380060fd2014c0031c6d00860018c568033000c34a400b800619c2000c00106620082000c02106ca0d7c03d800b0ba21d4c05b8101005227dc6dd808700a207a400c829f0b9a00045a08b1506ce35f43b6878115fe2cf40f08033205e20b414b923723360e6c8198d2e806701ec0198012803301ec00585d10ea602dc02881e9020200a431682b505ca3b6400c83151c6640bc14b85ad0b820e547b08f59031a3d7c27884048033174403d800b0ea602dc02881e91db22ef40ec8101005227dc00c862d056a0c1c0d6801323263d047b081cd00a6016c87a839680b701ec7b082e51eb2163c0318ac7074e3d5a029c07b081e00042d88f5880a3002c08080a4806708cc02440298ba218b400582b500f60c4c188882d00524384029805706ce458c323803300b625ba019d163016e00cc028829f1312016e88f8d1080a339dc7a083411ea900ce58a8985053e39dc6a4816d1b8900a631682b5062220b4189807b001617443a980b706ce22cc8b181e91cd63b647678ee7053e0d0458a40198202024c0148095003202441af81d11086209c0ff83168043002c0808bb5114a002e00582db00160cc41b3805b0946002c19886c08017002c170802100f6036c01985a70016145c1b383650f3216448748c7502de01ec1b3836501c221c443c829f174d00ce144800ba33648bc1b283670042036c03d803300a2002c251805106ce016e05680be801707040058c7480a300cc010807b01b60d948cd83670b9a03646668159241e1cac02880d08067008403d80db0b4e0d9c2d58583017a447c63a85d10eba0232010c0210b8e026a010c09b0c6e008406d82b5020200cc02d919b00b203f41bd84d90c2a0f540f7405b8136016c2c5846b01b6008404d803306620ad431b8301218e016c2c5860f1bfa01dc1f683e706be01541b284a303be151c53289f280ef036c010809b00660d9c02d858b0af6183c31b8331078a040416e835f09be458c1b2855d03be056c2a284a3015a0b9c2cc87751b7e2eec6de80771315016e04d863701b6008418085c48067016c31b82b5218e02842c7813f0065026e08485d90662026c81381068043061c010400b91120434005894a827f016c014925c80430ad408081890c6e25cc189821d03a2008486382e306ce01645be8c3f0066160c3984021843a18dc15a8021027e2e5c0504189856a063c0c48312831f1f6405e82b50c5a0c546f5902f06ce007417191bb09b630fa06dc0db056a453c0c4c62d0fb1036e06d818786621f6206dc0db0b82452a06dd14b220e0ad44b984fd01b5060e5b2817d800e41da081c11111be0b2a05ccad317e2133c5f3406d80da0c9c05f804f020202e4036832306361734483890f0bae1e4c081920f0f75040e4848c5503a60d9445840bb800e352a05cc06d064e174405f406d893a175c05d806d030e19243e1800e80db127405c835f00d902e620b90c480db0624471841702fa06240368537030602e40be800700f6040c1e683c909462bda0c4c17d0636)) (q (ReplayFast.packedGroup 6 0x39c36b81eb00da019c001803d1de5000e03681eb0b2e000c3c983c51faa31fc7b88eeb083a3bbc00c80471a5e01d4039858d006a018470d80631eea368c83184db193212141d98eec80c301b40f58fd518fe3dc4775841d1dde01d403982c508ba368c35a816f01524462023c47f1249006603681eb0f263f5463f8f711dd61074777807500e6163401a8003058a165c1fc80471c3611746d1806100ce006434490430d6a34bc23f86e30f2e0f9a033c06d00cd018603682c50f263f5463f8f711dd61074777845d1b4601d42c680f91cd60184033c1951de1018600c86890d6a34bc0c086e2808f3dc403681eb1dd613c4778403d80da0a14147823e806b3dc43c980471faa07ac03680bf006a319c7488e930c8a107474b40359ee200d401e80ff078a01b43df403d808e02fc01e8da4808f2814006403d9faa000c3c981eb094603ac437829f11f900d60798fd50aee151429f84d5038a002e320864501a617341d185ee800701b43c981eb079616843bb80030eea1cbc214850d08de024c38087410b2e002c2ec803507ce011c0408fd1007a2bf48b4851912b9011e30291a8807b02047e88afd22d200f45f7400b8f2607ac1e58003001600d68628c8080171e4c0f583cb0b421dd439780030852143403687770db6090c12082810846019c237809301221c042cb8fd507ce31fc321804712020b3416381c9021e0aac15891a9218e3f441f58c85006a198424283ab00161e2403e85f91915011e2748c888007000c0f58793079616843bb87010ee61e9c036807f083a0d240238ee90c8a02fa023c00300e211bc2cb83e7208e011c2ec86450a6e026c2f740478b9a07ac3c983cb0b421ddc38087730f4e01b403f841d0141000e3c9807f083a01d4030807103d611bc1e585a10eea1cbc049809100da165c023882f1dc63bbc823905d1e163bdc04a85ad00063c2204ac7930b2e17641118df318aa0a7c075407f8f2601c40f5846f079616843ba872f012602442cb8efb0842411c2868edf1382029404c80950bb2088c49591f91be6058c03f88c0814b1e4c1e58476812b01b477585cd058a0cf2048c79307e636347b880910845024e0f58793079616843ba872f0b2e024c86280150129024e237879307e6024c21184210a1a02441f38165233902462e080911db9025604a81eb0f260f2c2d087730f4e1ddc38082c50b2e07f403685cd014a320461a80a0814b165c3c9846f012a173431a83e7096a14040f583cb0b421dcc3d387770e0201b428680a0812b07ac3c983cb0b421dd4397846f058a165c0fe8093012a1762050c349017d02560368095204e0f9c77440958f26191404a8046813737cc111409585260f9a049c79300da0fcc8a58fd908460ef477485d9134e3b743f2809184663b1a03fc1eb079601b41da8417058a16b403f8d8d229618ac25f83bd0d7a26d407f407f83d601b403f8eef026a31fa03fc597082e11bc0f583cb008e0f9c2d087770e021dd43a0806d058a1fc424d886f059a0b1c08782ab235e137c04086e10c1e2bf42f3807d046603ac07d890a80fb01b46458c830b621faa023c047190101967c28f810a9639ea023cefb083a3bf2021c7e1028612ec271401f82aa172a00bc01d003e1652006c025001a005c347400d804a00340218e02801b0034012c66500fa027c02380251f91011e3c9807d0102011c00b88ff0a3e0cac3a687a90cba1ed4577861d0c7d011e03e809f0f26011c055863d00ca048408f811b093a144c04985b7012a291c31f87a30df202441e5863d093a291c31f87a30ede01fa04acb4b0dca411c55a8bb08127154403e406580fa01943c9807d013e481452380470c7a0da424e82bb0a2618fc3d1876f0df202441e5807e81232b845488afb14a101fe2dd85a080fb199457487ab15360ab43c9807f14b22f54860807d16c101fe3328ae906d201fa020c4110082328a044c001039d02064818089010202fa046c3cd0f2502263328902810333440ba407f85ca1994023890680c738b48b686b480bb15f40bd405b80f60e3a015d09701fd005e329805d000e01fc015862f0202314c02e84a7005601fc080805b00c618c430b8a810e1a2ff416980170ee21cf203fc05d0202189c015807f000e2b2203fc02b0202189c02e805b155a18c455e862f12b2018c00b84a71551016e251805c80570174003802b07f6016a03ec3a11419016e02d802b00c618cc317863100fe0da405681e500f901fe02d802b00c618cc31786310202199430d807d8cca241c03e8ae115ca17d4575407d8cca0c84156874924fa1bfc5a4807d127d018e02e800700ba009408086270c6618bc318808912b226ac55b8b0117b649e4510405d8c6600ac04f86270f2a016e0158633016a02aa015c627017d008e6a1815d04c63522006c361001a00ac01e400d86d200ac2e885c712b21a3c011800d03ea29742d481e5000e43046838c590b02060c3118e6711ea055c15786f70cea12bc259892d025e2fca029cc5d18d900ae00682731d01008e0118361049e003401185a5200e17a2011c02b140a008a015c3610ba200340fa802b15422f348a880228057174400381710ba2008c1b4800d03ea29742d485a503e207dc0f285d3000e0abc84b86f70eb200ac5ba865f000e2dd44cb8b892182060c3cd8e5900a62daa015c5d1001a) (ReplayFast.packedGroup 6 0x2b6a01dc07f2122057401d817102ee00046c6805d00ae056400c860b09460f9c823836100c60e442f78253024900ee041817d02e2000403f807d02b204dc15082250c160da400e88670dc6128c26e803b00b9020e0be815d0195016e1508dad00b900ee4fc803b0176016c47f405d831e0432023c15d00ae01fc0008177008e2b3c5c1894501ba05c40ac860b02c2017414f8a7f06d20d84045839115b613747ea812480bb01fc0ac860902ee011c60580dd00022b3c0b08b0f20ce304c760811907821bf436c81eb128a3d740a580a4808f017402380d7018605dc000894501ba015c03f81710232056400c8161094608943e49047003a020c0c78096808f011c02ed09102ee03742f78001128a012c000805700fe05c407a404b8026012c02485b124c1011e0be8226803342440cb800100ae01f40ac860b02c236340c78019064a04748238b8f0402039200cc19700fa36340c781590c1605dc23c8047003200cc66080db1f19006603e81971b1a063c0ac860b02ee006426f810f08fe0f140b080570002053c04c87c903fa0d8402e4099920205dc2f791f90132032c0118125149a0dcc539414f82ee053a00cc15902c201f402b8177000200643bf8e5d044a17bc0a74127824e3d620cbc19702bb05740ac419782b2058484880dd05d61f2404b4195844a089c0188c2683270af41ca4191800e17ea0c7c18f197603647bf418f81a2036c65c40bf862a0c3c15e8c108033006405f892c830f07f406e8039030d06361b4818980ae07f403c8115007203c20c3c9c1105e036c0688c808067157c2b38952801b00cc006400b80160032076c0ed001903ae075800c828f051c0064183902600320c0c5c3001905f693b800c82f7267400641779fbe00320bac9b5001905ce907800c82e3360c006416f8a7600320b6c533001905ae298800c82cb190c00641638c8200320b0c62d0019057e315800c82bb18a4006415b8c8a00320acc6470019055e29b800c80df01cc03780fc82ab0004027415393ce054651281ed13a501b644d839d001a19041ed405d801a18a4006839100da190c00980110f162b6c02e800881270034286864501262b1406f8eaa8297036c7ac408981120002020c007008104fe4a180bf12a504f60038102826b19845e740b3801a33440594133801a03c43228ef080ef01dc0064131801a483c449412f8146047a074c06d011a03a205bc065016d047e7758ee901be31fa05ac0dd022a04ca035c491015d019605a80648003003403b8001020201ac32f806d04090006035806d0002282c000810121ed01ae08f810100d5047e006812300fe047c06e812f002604842e687c8825f037408f81230021045608a8d3112a504562b381148247003403b812e8003048c000812f82020d7c0024123800204040358001024504b603680dc824b32dc7bd80db01b23de45e18f76800300348dd853b0001048e09180dd001a01b42e687c9002600442eb8288824700342eb800106be04041c8811f0246048406e412380020404002412180da32dc77382391ea9047e042801b06be0d9c04380c102be030c00e8c2d245e0a24150800102020e441b28257000a344c6a28870823b17dc006411b82ee070205ac40901be02d208cc00d0b9a360c20941158ac224ea078cf031e12036c8488c8880af1744006405589460d941b08057001a334429b85cd0ba220348238f470c16184c54c8ac70d7a0154410892b041a36ec894857880af00341b283610a6e139407884dd09c22264525827100ae182c307807301f2173435e892b0bce09ec6d5820c821b32fc7c180df1f15041e0b980aa816b3e3473e854b1f1102860838dd280df271426e405f83463eaa003c00d000e12b42eb806f0a5a001c3158f13022a12d40ac805f21c501be0ac852d000e18ac7898115096a0474091806f2282141202fc0d5209a1412003c05f0ba2001c02fc05f000214ac8dd800c80bf046402f809580f2329202fc4b5001a056408680950af618e4012857f016a028402f88d881430254301810d021e01ec00680150c7212d42bd802505921bf43b9857f02b20f14050805f993a017a050c9190b4102560068159078a0434087801500f601e408d80a11eea02544e6411b82321b2a02fc11b00b200541b7805f07a60a4a08cc00d0a5a18e425185d708e50436789800c8213330c7c380df1f1d041e61c80df1ba9040e330890081fb01cc26f40fb8cc2256a07cc4910315001e003860c81c30fdc3c940df88361e4a06dc41d0f2501d603a879281b3107c3c940d188321e4a066c3fd0f2502fe28a87928177146c3c940b98a920e4a040c559010102de2ad8080816b016409240b180da037a056c06d15a900ee03d803a8133026433940ab80da0bda054c06d0fe5029e0368240814b01b412140a389264512050c7c302f5027e036828c802301b4008409b80da029a04cc2970145025e03689a0812b19844ef4033934a3bac6d18e1b1d223bc424580f709e200ca049cead0c8a3af2048c1d500c501fe2eb800c80fb1734006407999a2003600680be80e712dc0404025857a1852006c09700e64544006802500f2129c1a54073804a2f52033cc0f14fa2cac5bf80cd1595018e266820080c3469404040478aae020201ec427010100962cb8a05004a129c04f40198a221e4a001c035078a))) (q (q (ReplayFast.packedGroup 6 0x42014c12d0265009e09680ee80033fbc0004025825a425a010c3010001007617e800080370be4000401982ca000200bc12d0599005617f80008027015c00984a30ad1004e003808909b20614406401186660002006c12d00560022005c0fd023600f2001c15b000301e4006807b00320004001816f02e6060c02b807d0036002c0088017014204a409d8369007204ba008c01301b9002e0018173003205bc03e8413082219e4005830d0021004e006800302e600640b7807d0036058400a8dfb002e00748fc83050436128c24d801313aa078c0c585e90c1e020200ec00d00f6000c0b9801902de01f400d8057030600042f7821103fa10441b4804b06f1005e001800d003205bc0c18016802b0064001800d0306000403d817302de01f400d801d06d20de400580bd00960034001818300fa000400c817302de006c1b4837922a647e400b80150bd217c4499400b801a000c0b9801902de01f40b084130016086a00bc057002d00760008057001a07f40018173003205bc03e801b030601ec01c812f002f128c1f34011801a05840018011004a05cc06a89f70fb60c3a00ac00d00f60422001c07d000500460068019045a13d434b400380ae000c000814d001a015c0088019000601ec000801500723d1463f400b857a002a008c00301ba000402b801d029a006427a84f900e205b4003800d02c217bc01491f9060a0e8c06f8d6d1be6004423c830b0bd6005a008c00d00f6004200ec00d00ae00640b6807500e2001c273807b00020074013802d0052008406f839d0023004408f402d80020532010c07500e2003403d82e50032026c2f780ad006e47e407b80b1051600a4246819d004204840498e5d1bd500a6006807b024d007600680bd00ae00640b6800700f60b9400084f307e2452c08b817500623414108801d006e026c2f780ad016237ac07b8121033a123c2448f90804f006400680c921110076006816118820c541ab830e8027003403d80b68023003403d8cb904723d5a005c00d01ae27dc0bd400380fe0044006800b003214fc26a800102c2165c04880010012000c06e400b803214fc0058043001a01ec00d8019001637ec29f803d003a00442cb81610002034c1d18013012202d2005c00d00f6006c0b0801d09420af400c80a30a7e00442cb8001004e01840408091023605fc91c809300164402013c01d001a0064051807b003614fc008816105ca009c1d180bf022a35c2013c00d00f6058425082bd0582165c00080d30172019404880ed023e16d44958669061d007600e800d0032028c00d853f0c1e12e425d8073045a088c60b80270c9d00760068019014601ec00d853f02c200740168031057e2bc481291f904321354039885b004e05ec014806b00c900a6006834f10e5009e006807b1bf6050c03280d5015d006e0068161010e021406180c1003a006c111814315e2064c187401180ae0252006c07f0032003403e8027223e05540a3802f02be05ac79c8029028206b406e801300fa01e4029801100960d8c6004029805e057c0068019028e01f479c8057000200a2017c00d0032051c03e80570002051479b80298fce0392013c4f90822104c01780d50291008e33088e0801b01f4006802900b6008c013804701ba197c01d40478cbe01e457740278052003402d86670047009c48280dd11d2000402780231299009e06e802711d100ee000804f0076243c4848181027100ee00080451546060400940278002002403c895b027219cc3e48363000a0482011c20b06e60144009400d80323d1403e80010032008c02780290382009c0038057001a22644d184db0f3a08942088093025e004c8808c01045e0122006c05700f201f4000804f0052070406e800d00261f1c01d81e503fa0d84000800901fe00141c8908b1ba205a4754403b81ca003600c80230052070406e80010012015c03c807d009e001c28681950ce6089c3e4812104fa23ac0f5800c8047015c000804f00fe01f40148001007601e402683791486011c10580130046014633987c90241013601d80190a7e000409481311296041407480088077000409481c1223a44046c9402980fa0004027801902ae000401d802900f2454c00786610da9008e15080011f7e0134011827b226900a600c8f45000200640ab803b025200a46e88079179644a46c9817302de2c8c2098dd51ad6028461c80e3001e10943718dd9191a13c4480893f11ce033c0708050805300640b980a3000201e400c81570076011c094816f02aa05cc6b5805b1872375405085770dc637646c98c7b09e2122c00784251202239c01480ce80b73d1400c4047a2a6290c1b986d5001100ee00c8f4506c60374000804f02ce01e401d800500f20e440b9801902de000465b8f7701be3de48838163058500ee00c857700f20e44000804f02e605bc2b88f710076001465b8e3d1efa37447bc8ea900ea03dc27880690f1d00ee00c800102de01b200cc07f02e2055400c803b02aa05740b88d8d02fa05dc000805b008e033402b9091094607f402e83e7208e15e40c8822502264422023c04702e2040a02dc03b02b2182c0aa815d02e236340be800100b6018c02b909103fa02640a98eea80c705540ae81711b1a3e347c581590c1605f402384eb0ace39048e08080807705f4000804f0075004600980110096) (ReplayFast.packedGroup 5 0x5a003c0010165000e2be809e800301fc001800100360072001c00300fa0102000c00b06c6001c04480131132002c00882bd001e000c00c8015004237ec3f0900100020d741b080d300b2494c08581868033006400f801d800e0224008802b0016000c00e401f80061eba00cc0070112004c44c800b00220af400c80d307060c6403e82228027001c0448003001603f400f80130039007e00380890006002c00f836101fa008c41081888047002c003808900220e0c06982bd00320c6403e80c4803f000c07e80070112002c0de8579003b0d840c4401b8006348a009c00309be12ec07e805f0af1003e001812a801701e403f8023001601dc0038003001e137c009826106d205e402a802e8027000c00784dd000e3dc426f80130061003e011816100ee001c3098b87006e03cc00e800f037a031c02a836a801f0da40118161000e184c5c38037003a00b403e81af0972183c00190c500ee132402b84a303fa061407c84e50bce003c49f801f0052006c06e8abf006a019a014cc8b1e0a036c785400f80ae00e402b81fd01e2159c06e8067006a003a00ec02d0016008c03b81c1003a00cc02b836903fa11d401440378046000c0058077006e0dac1308579005f234c0178952806f008c0b080070c262e1c00183690063008c03b802d000e15e40c4402d804600ae0398003171e03f403b802c803b002c09e89528017000c005802300ee001c095802b003a01cc07e8b8f005b00f40bf8d5e803b15c406e811519aa3dcc1198f3d003a3e845798fb30c9a243a015c571000e197c09f400b8046000c2b88007248a002c03e8413038201dc0c64023800e004403f8088800b0014011801b800616b43248077005600c401d807f00ae42440fe811701ba003c01c801b005a320c10391f90042033406880a70bd21b5c7f480e71279006e03b81fd0032000c06c80db1df6270400d91f9218e17ac04e847900de0f9a00fc077007e00dc0a88007003d00fe01f8007137e172a01dc07f006200ac03b80030b5a015c848803903fa321c01d81171e0100ee00185ad0b62033406f8ecd1dfa47e40108dad0bd23b8c5ec8fe9117100de03b89e7000e2792018c07f04c201dc324800f005f015c330865f120e03ac482402d98f216c4641402b8be2198448540058cc200ac03f805701120d7c06e82e50c92001400388ff120e03fc0468106805701fc330802b0be2236402b8a9b05ca187c2d6864913c601140168a3d04a20d841128391026a2a3405580030e0e3ccc3be915f01b64244649402d80ae0b942d682610152074c0f481fd019a037c06d89010006001c7668efd1cba0892015c2c505ca)) (q (ReplayFast.packedGroup 3 0x243c00188e0800f048c000400580fa0014000810101f5001606e80570cc20014000810100ee23bc39f8365118d0016000810112ad000e00280028003015c03e80790002001c07d400180fa002c000807f0019000600080070012002c00781eb11fe0d8c58d80250dfa1dcc03f808d24220da452d400f80fa001c507400d800223fc04680070012283c01389928017001c03e8b78800f001c005807900ae255a005c66100ae241c003c00700f20034004800b01ba335c487856d011d003600783630022002406e81eb001a198437e89af116100461b4800f8012002c08883fe8017002406e8db7001203740f587770e02) (ReplayFast.packedGroup 0 0x14000835f020201dc02b807d000e0374483890901fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28397 : (runProg 6 (evenMask 217) (s28397,get4 s28397 0) p28397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s28397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4095,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R Z5114 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1787,Z5846,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z7181,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4744 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6798,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3355,Z7370,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5471,Z1375,Z1375⟩,⟨(R Z2236 u111 111),Z6909,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3570,Z7548,Z3570,Z3570⟩⟩,⟨⟨(R u94 Z686 94),Z4962,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1590,(R Z5643 u96 96),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z7058,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3801,Z7742,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4187 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5155 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6719,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3031 57),(R Z7212 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R (R (R Z4761 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨Z1194,(R Z5350 u96 96),Z1194,Z1194⟩,⟨(R u104 Z2069 104),Z6819,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3413,Z7427,Z3413,Z3413⟩⟩,⟨⟨Z485,(R (R Z4848 u12 12) u76 76),Z485,Z485⟩,⟨Z1398,Z5530,Z1398,Z1398⟩,⟨Z2259,Z6937,Z2259,Z2259⟩,⟨Z3644,Z7588,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1616 64),Z5685,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7084 u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3858,(R Z7791 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z994 u52 52),Z5199,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6744,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z3105 116),Z7250,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4779 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5397,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z6845 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3458,(R Z7483 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4874 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R Z5597 u96 96),Z1461,Z1461⟩,⟨(R Z2291 u76 76),Z6965,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3677,(R Z7633 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5047,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1704 65),Z5742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),(R Z7107 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4671,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5246 u96 96),Z1076,Z1076⟩,⟨Z1903,Z6771,Z1903,Z1903⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7295,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1331 94),(R Z5432 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2186 u122 122),Z6888,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3522,(R Z7516 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z647,(R (R Z4903 u12 12) u76 76),Z647,Z647⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5619 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2404,(R Z7031 u111 111),Z2404,Z2404⟩,⟨Z3750,(R (R Z7696 u88 88) u119 119),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z856 65),(R Z5073 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5782,Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),Z7145,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4139 u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z5118 u84 84) u96 96),Z922,Z922⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨(R u121 Z2955 121),(R Z7191 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5316,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z6803 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3373,(R Z7394 u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5493,Z1385,Z1385⟩,⟨(R Z2240 u111 111),(R Z6914 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3579,(R Z7561 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u94 Z695 94),(R Z4979 u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1595,(R Z5652 u96 96),Z1595,Z1595⟩,⟨(R u121 Z2542 121),(R Z7065 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,Z7748,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5164 u84 84),Z969,Z969⟩,⟨(R (R Z1844 u40 40) u52 52),Z6724,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z3046 121),Z7220,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R (R (R Z4766 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R Z1207 u56 56),Z5361,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6830 u88 88),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3425,Z7444,Z3425,Z3425⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4857 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1405,Z5575,Z1405,Z1405⟩,⟨Z2269,Z6942,Z2269,Z2269⟩,⟨Z3651,Z7593,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),Z5027,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5697,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z7088,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3863,Z7819,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4435 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5207,Z1032,Z1032⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6749,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z3211,(R Z7256 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4784 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5406,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,Z6852,Z2136,Z2136⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩,⟨⟨Z545,(R (R Z4882 u12 12) u76 76),Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5603 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z6982 u88 88),Z2295,Z2295⟩,⟨Z3710,Z7644,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),(R Z5057 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5749,Z1723,Z1723⟩,⟨(R u116 Z2694 116),(R Z7121 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4704,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5271,Z1088,Z1088⟩,⟨Z1921,Z6780,Z1921,Z1921⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4806 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1347,(R Z5437 u96 96),Z1347,Z1347⟩,⟨Z2194,Z6892,Z2194,Z2194⟩,⟨Z3530,Z7523,Z3530,Z3530⟩⟩,⟨⟨Z653,(R Z4919 u84 84),Z653,Z653⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5626 u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2423,Z7041,Z2423,Z2423⟩,⟨Z3757,(R Z7705 u88 88),Z3757,Z3757⟩⟩,⟨⟨Z877,(R Z5081 u84 84),Z877,Z877⟩,⟨Z1760,Z5794,Z1760,Z1760⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7151 u119 119),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4158 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5125 u84 84) u96 96),Z938,Z938⟩,⟨Z1815,Z5862,Z1815,Z1815⟩,⟨(R u121 Z2962 121),Z7195,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5341 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6808,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3380,Z7401,Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R Z4838 u12 12) u76 76),Z459,Z459⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨Z2244,Z6922,Z2244,Z2244⟩,⟨Z3594,Z7569,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R Z4985 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u96 96),Z5668,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2550 121),(R Z7071 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3825,(R Z7756 u111 111),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,(R Z5177 u84 84),Z975,Z975⟩,⟨Z1848,Z6733,Z1848,Z1848⟩,⟨(R u121 Z3056 121),Z7232,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),Z5373,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),(R Z6835 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,(R Z7450 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4863 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1424,Z5586,Z1424,Z1424⟩,⟨Z2274,Z6950,Z2274,Z2274⟩,⟨Z3661,Z7599,Z3661,Z3661⟩⟩,⟨⟨Z761,Z5036,Z761,Z761⟩,⟨(R u65 Z1689 65),Z5716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7096 u88 88),Z2632,Z2632⟩,⟨Z3875,(R Z7839 u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4447 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5236 u96 96),Z1056,Z1056⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨Z3231,Z7265,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4790 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1316,Z5414,Z1316,Z1316⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6866 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z4887 u12 12) u76 76),Z621,Z621⟩,⟨(R u94 Z1478 94),(R Z5608 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6992,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3725,(R Z7682 u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),(R Z5063 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7128,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4734 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z5279,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,Z5444,Z1358,Z1358⟩,⟨Z2207,Z6897,Z2207,Z2207⟩,⟨Z3545,(R Z7528 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4931,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1557,(R Z5633 u96 96),Z1557,Z1557⟩,⟨Z2454,Z7047,Z2454,Z2454⟩,⟨Z3778,(R Z7719 u88 88),Z3778,Z3778⟩⟩,⟨⟨Z897,(R (R Z5089 u84 84) u96 96),Z897,Z897⟩,⟨Z1764,Z5816,Z1764,Z1764⟩,⟨Z2836,(R Z7157 u119 119),Z2836,Z2836⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4174 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z5136 u84 84),Z954,Z954⟩,⟨Z1820,Z6714,Z1820,Z1820⟩,⟨(R u57 Z3020 57),(R Z7204 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R (R (R Z4757 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5345 u96 96),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6812,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3386,(R Z7410 u119 119),Z3386,Z3386⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4842 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1393,(R Z5515 u96 96),Z1393,Z1393⟩,⟨Z2250,Z6932,Z2250,Z2250⟩,⟨Z3613,(R Z7581 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R Z4990 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1605,Z5676,Z1605,Z1605⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7075,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3839,Z7772,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5188 u84 84),Z982,Z982⟩,⟨(R u116 Z1852 116),Z6738,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z3060 121),(R Z7244 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4775 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z5381,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6840,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3449,(R Z7467 u119 119),Z3449,Z3449⟩⟩,⟨⟨Z519,(R (R Z4868 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5592 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2282,(R Z6956 u111 111),Z2282,Z2282⟩,⟨Z3668,Z7608,Z3668,Z3668⟩⟩,⟨⟨(R Z780 u12 12),Z5041,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),Z7101,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z5241 u96 96),Z1072,Z1072⟩,⟨Z1895,Z6760,Z1895,Z1895⟩,⟨(R (R (R (R Z3261 u111 111) u119 119) u125 125) u128 128),(R Z7275 u111 111),(R (R (R (R Z3261 u111 111) u119 119) u125 125) u128 128),(R (R (R (R Z3261 u111 111) u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4795 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1322,Z5425,Z1322,Z1322⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨Z3512,(R Z7512 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z635,(R (R Z4896 u12 12) u76 76),Z635,Z635⟩,⟨Z1487,(R Z5613 u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7005,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3733,(R Z7690 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R Z5068 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5775,Z1746,Z1746⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7134 u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u94 Z1119 94),Z5297,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z1951 104),Z6793,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3339,(R Z7346 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4825 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,⟨Z3564,(R Z7536 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z680,Z4946,Z680,Z680⟩,⟨Z1565,(R Z5638 u96 96),Z1565,Z1565⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7054,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3784,Z7734,Z3784,Z3784⟩⟩,⟨⟨Z910,(R Z5101 u84 84),Z910,Z910⟩,⟨Z1770,Z5837,Z1770,Z1770⟩,⟨(R Z2850 u56 56),(R Z7169 u119 119),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z5115 u84 84) u96 96),Z915,Z915⟩,⟨Z1788,Z5848,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7185 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4745 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z5309,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨Z3357,Z7377,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨(R Z2237 u111 111),Z6910,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3572,(R Z7549 u111 111),Z3572,Z3572⟩⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨Z1591,(R Z5646 u96 96),Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z7059,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3803,Z7744,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4191,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5158 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6720 u88 88),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u57 Z3032 57),(R Z7216 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,(R (R (R Z4762 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨Z1203,(R Z5351 u96 96),Z1203,Z1203⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6821,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3415,(R Z7434 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z486,(R (R Z4849 u12 12) u76 76),Z486,Z486⟩,⟨Z1399,Z5549,Z1399,Z1399⟩,⟨(R Z2264 u12 12),Z6938,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3645,Z7589,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),Z5011,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1623,Z5686,Z1623,Z1623⟩,⟨(R u116 Z2589 116),Z7085,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3859,(R Z7793 u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4376,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z996 u52 52),Z5201,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u104 Z1857 104),(R Z6745 u111 111),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z3106 116),Z7251,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4780 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1282,Z5401,Z1282,Z1282⟩,⟨(R u121 Z2126 121),(R Z6847 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3469,(R Z7490 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4875 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5598 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),Z6972,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3679,(R Z7634 u88 88),Z3679,Z3679⟩⟩,⟨⟨(R Z808 u96 96),Z5050,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1706,Z5743,Z1706,Z1706⟩,⟨Z2655,Z7110,Z2655,Z2655⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4687,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5257,Z1077,Z1077⟩,⟨Z1905,Z6772,Z1905,Z1905⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7297,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4801 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1338 u122 122),(R Z5433 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6889,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3524,(R Z7518 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z650,(R Z4904 u84 84),Z650,Z650⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5620 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2407,(R Z7033 u119 119),Z2407,Z2407⟩,⟨Z3752,(R Z7698 u88 88),Z3752,Z3752⟩⟩,⟨⟨Z859,(R (R Z5075 u84 84) u96 96),Z859,Z859⟩,⟨Z1757,Z5784,Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),Z7146,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R (R Z5120 u84 84) u96 96),Z926,Z926⟩,⟨Z1805,Z5856,Z1805,Z1805⟩,⟨(R u121 Z2956 121),Z7192,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4750 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5325,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z6805 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5497,Z1386,Z1386⟩,⟨(R Z2241 u111 111),Z6918,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3589,(R Z7563 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R Z700 u110 110),(R Z4980 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1597,Z5661,Z1597,Z1597⟩,⟨(R u121 Z2544 121),Z7068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3822,Z7750,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4218,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5170 u84 84),Z971,Z971⟩,⟨(R u104 Z1845 104),Z6725,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3047 121),Z7223,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z297,(R (R (R Z4767 u12 12) u76 76) u84 84),Z297,Z297⟩,⟨Z1235,Z5369,Z1235,Z1235⟩,⟨(R u104 Z2078 104),(R Z6831 u88 88),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3427,Z7445,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4859 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1407,Z5576,Z1407,Z1407⟩,⟨Z2270,Z6946,Z2270,Z2270⟩,⟨Z3653,(R Z7594 u111 111),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),Z5028,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7091,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3864,(R Z7827 u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4439 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5209 u96 96),Z1044,Z1044⟩,⟨(R u104 Z1862 104),Z6750,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u64 Z3219 64),Z7258,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5407,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,(R Z6853 u111 111),Z2151,Z2151⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z4883 u12 12) u76 76),Z599,Z599⟩,⟨(R u94 Z1474 94),(R Z5604 u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2310,(R Z6983 u88 88),Z2310,Z2310⟩,⟨Z3712,Z7654,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),(R Z5058 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5752,Z1724,Z1724⟩,⟨(R u116 Z2695 116),(R Z7122 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),Z5273,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1922,(R Z6782 u88 88),Z1922,Z1922⟩,⟨Z3318,Z7310,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4807 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1349,(R Z5438 u96 96),Z1349,Z1349⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨Z3531,Z7524,Z3531,Z3531⟩⟩,⟨⟨Z654,Z4921,Z654,Z654⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5630 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2425,Z7043,Z2425,Z2425⟩,⟨Z3763,(R Z7708 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z879,(R Z5086 u84 84),Z879,Z879⟩,⟨Z1761,Z5800,Z1761,Z1761⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7152,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5126 u84 84) u96 96),Z940,Z940⟩,⟨Z1816,Z5865,Z1816,Z1816⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5342 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6809,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3382,Z7404,Z3382,Z3382⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4839 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨Z2245,Z6923,Z2245,Z2245⟩,⟨Z3595,Z7572,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R Z4986 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u96 96),Z5671,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2551 121),Z7072,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3830,(R Z7763 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4263 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5181 u84 84),Z976,Z976⟩,⟨(R u104 Z1849 104),Z6734,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3057 121),(R Z7238 u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4772 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5376,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R Z6836 u88 88) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3443,Z7454,Z3443,Z3443⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4864 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5588 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2276,Z6952,Z2276,Z2276⟩,⟨Z3663,Z7601,Z3663,Z3663⟩⟩,⟨⟨Z773,Z5037,Z773,Z773⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z7097,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3881,(R (R Z7850 u111 111) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4463 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5237 u96 96),Z1058,Z1058⟩,⟨Z1879,Z6756,Z1879,Z1879⟩,⟨(R (R (R (R Z3258 u111 111) u119 119) u125 125) u128 128),Z7268,(R (R (R (R Z3258 u111 111) u119 119) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4792 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6868 u119 119),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R Z4888 u12 12) u76 76),Z625,Z625⟩,⟨(R u94 Z1479 94),(R Z5610 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2321 u61 61),Z6993,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3727,(R Z7684 u119 119),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),(R Z5064 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7129,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨Z157,(R (R Z4735 u12 12) u76 76),Z157,Z157⟩,⟨(R u94 Z1107 94),Z5284,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6787,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3322,Z7336,Z3322,Z3322⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4816 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1359,Z5447,Z1359,Z1359⟩,⟨Z2217,(R Z6898 u111 111),Z2217,Z2217⟩,⟨Z3546,(R Z7530 u119 119),Z3546,Z3546⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4933,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1560,(R Z5634 u96 96),Z1560,Z1560⟩,⟨Z2461,Z7049,Z2461,Z2461⟩,⟨Z3780,(R (R Z7727 u88 88) u111 111),Z3780,Z3780⟩⟩,⟨⟨Z899,(R Z5096 u84 84),Z899,Z899⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2838,(R Z7160 u111 111),Z2838,Z2838⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z5137 u84 84),Z956,Z956⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,⟨(R u57 Z3021 57),Z7205,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,(R (R (R Z4758 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨Z1183,(R Z5346 u96 96),Z1183,Z1183⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6814,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3388,Z7413,Z3388,Z3388⟩⟩,⟨⟨Z473,(R (R Z4843 u12 12) u76 76),Z473,Z473⟩,⟨Z1394,(R Z5516 u96 96),Z1394,Z1394⟩,⟨Z2253,Z6933,Z2253,Z2253⟩,⟨Z3620,(R Z7582 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1611,Z5678,Z1611,Z1611⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7076,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3840,Z7778,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4311,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z5192 u84 84),Z984,Z984⟩,⟨Z1853,Z6740,Z1853,Z1853⟩,⟨Z3069,(R (R Z7245 u88 88) u111 111),Z3069,Z3069⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4776 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5384,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3451,Z7468,Z3451,Z3451⟩⟩,⟨⟨Z531,(R (R Z4869 u12 12) u76 76),Z531,Z531⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5593 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2285,(R Z6958 u119 119),Z2285,Z2285⟩,⟨Z3670,Z7614,Z3670,Z3670⟩⟩,⟨⟨(R Z783 u12 12),Z5043,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5737,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),Z7103,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1073,(R Z5242 u96 96),Z1073,Z1073⟩,⟨Z1897,(R Z6761 u111 111),Z1897,Z1897⟩,⟨(R (R (R Z3263 u111 111) u119 119) u125 125),(R Z7289 u119 119),(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z3263 u111 111) u119 119) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4797 u12 12) u76 76),Z334,Z334⟩,⟨(R u94 Z1325 94),Z5426,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨Z3515,(R Z7513 u88 88),Z3515,Z3515⟩⟩,⟨⟨Z641,(R (R Z4897 u12 12) u76 76),Z641,Z641⟩,⟨Z1490,(R Z5615 u96 96),Z1490,Z1490⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7016,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3737,(R Z7691 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z5069 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨Z2719,Z7137,Z2719,Z2719⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4739 u12 12) u76 76),Z164,Z164⟩,⟨(R (R Z1125 u88 88) u118 118),Z5301,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u104 Z1954 104),Z6794,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3351,Z7354,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4826 u12 12) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2225,Z6904,Z2225,Z2225⟩,⟨Z3566,Z7539,Z3566,Z3566⟩⟩,⟨⟨(R u94 Z681 94),Z4950,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1566,(R Z5639 u96 96),Z1566,Z1566⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,⟨Z3786,Z7737,Z3786,Z3786⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5102 u84 84) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1771,Z5841,Z1771,Z1771⟩,⟨Z2851,Z7173,Z2851,Z2851⟩,(R (R Z4047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4127 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R (R Z5116 u84 84) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1790,Z5849,Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z7188,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4746 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5312,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3359,Z7379,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨(R Z2238 u111 111),Z6911,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3574,(R Z7551 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u94 Z690 94),Z4967,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1592,(R Z5648 u96 96),Z1592,Z1592⟩,⟨(R u121 Z2538 121),Z7060,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3806,(R Z7745 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4203 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5159 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1842 u52 52),Z6721,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3033 57),Z7217,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R (R (R Z4763 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R Z1205 u56 56),Z5353,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6822,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3422,(R Z7437 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4850 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1401,Z5570,Z1401,Z1401⟩,⟨(R Z2266 u12 12),Z6939,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3647,Z7590,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),Z5019,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u116 Z2590 116),Z7086,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3861,(R Z7800 u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R u116 Z1858 116),(R Z6747 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z3117 116),Z7253,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4782 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z5402,Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,Z7491,Z3470,Z3470⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4876 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5601 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),Z6973,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3707,(R Z7636 u88 88),Z3707,Z3707⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5053,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R Z2665 u119 119),(R Z7118 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨Z1919,Z6773,Z1919,Z1919⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7298,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4803 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5434 u96 96),Z1341,Z1341⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6890 u88 88),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3525,(R (R Z7519 u88 88) u111 111),Z3525,Z3525⟩⟩,⟨⟨Z651,(R Z4905 u84 84),Z651,Z651⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5623 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2412,Z7037,Z2412,Z2412⟩,⟨Z3754,(R Z7701 u88 88),Z3754,Z3754⟩⟩,⟨⟨Z864,(R Z5078 u84 84),Z864,Z864⟩,⟨Z1758,Z5785,Z1758,Z1758⟩,⟨Z2764,Z7148,Z2764,Z2764⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4146 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,(R (R Z5121 u84 84) u96 96),Z928,Z928⟩,⟨Z1813,Z5858,Z1813,Z1813⟩,⟨(R u121 Z2957 121),Z7193,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5327 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3376,Z7399,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5498,Z1387,Z1387⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,⟨Z3591,(R Z7567 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z705,(R Z4981 u96 96),Z705,Z705⟩,⟨Z1598,Z5662,Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z7069,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z7751 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z5172 u84 84),Z972,Z972⟩,⟨Z1846,Z6731,Z1846,Z1846⟩,⟨(R u121 Z3048 121),(R Z7224 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z298,(R (R Z4768 u12 12) u76 76),Z298,Z298⟩,⟨(R u57 Z1239 57),Z5371,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z6832 u88 88),Z2083,Z2083⟩,⟨Z3428,Z7446,Z3428,Z3428⟩⟩,⟨⟨Z491,(R (R Z4861 u12 12) u76 76),Z491,Z491⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨Z2271,Z6947,Z2271,Z2271⟩,⟨Z3656,(R Z7596 u119 119),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z748 71),Z5034,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5703,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z7092 u111 111),Z2613,Z2613⟩,⟨Z3866,(R Z7829 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4441 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5213,Z1046,Z1046⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6751,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u64 Z3220 64),Z7261,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4787 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5408,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6856,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3498,Z7497,Z3498,Z3498⟩⟩,⟨⟨Z609,(R (R Z4884 u12 12) u76 76),Z609,Z609⟩,⟨(R u94 Z1475 94),(R Z5606 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6985 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3713,Z7656,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5060 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7124 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4731,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5275,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z6783,Z1923,Z1923⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4811 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1352,(R Z5441 u96 96),Z1352,Z1352⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨Z3533,Z7525,Z3533,Z3533⟩⟩,⟨⟨Z657,(R Z4924 u96 96),Z657,Z657⟩,⟨Z1553,(R Z5631 u96 96),Z1553,Z1553⟩,⟨Z2426,Z7045,Z2426,Z2426⟩,⟨Z3775,(R Z7714 u88 88),Z3775,Z3775⟩⟩,⟨⟨Z882,(R Z5087 u84 84),Z882,Z882⟩,⟨Z1762,Z5810,Z1762,Z1762⟩,⟨(R (R Z2770 u118 118) u125 125),Z7154,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4163 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5132 u84 84),Z942,Z942⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7199 u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5343 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,Z7405,Z3384,Z3384⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4840 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R Z5509 u96 96),Z1391,Z1391⟩,⟨Z2247,Z6924,Z2247,Z2247⟩,⟨Z3606,(R Z7578 u88 88),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R Z4987 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u96 96),Z5672,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2556,Z7073,Z2556,Z2556⟩,⟨Z3833,(R Z7765 u119 119),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨Z978,(R Z5182 u84 84),Z978,Z978⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6735,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z3058 121),(R Z7240 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4773 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),Z5378,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),(R (R Z6838 u88 88) u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3445,Z7457,Z3445,Z3445⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4866 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5589 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2279,Z6953,Z2279,Z2279⟩,⟨Z3665,(R Z7602 u111 111),Z3665,Z3665⟩⟩,⟨⟨Z774,Z5038,Z774,Z774⟩,⟨(R u65 Z1694 65),Z5724,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z7099,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4467 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,(R Z5238 u96 96),Z1067,Z1067⟩,⟨Z1893,Z6757,Z1893,Z1893⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7269 u111 111),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4793 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1319 94),(R Z5418 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2164,(R Z6878 u111 111),Z2164,Z2164⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨Z629,(R (R Z4892 u12 12) u76 76),Z629,Z629⟩,⟨(R u94 Z1481 94),(R Z5611 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2339,Z6994,Z2339,Z2339⟩,⟨Z3729,(R Z7688 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨(R u116 Z2706 116),Z7130,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4736 u12 12) u76 76),Z160,Z160⟩,⟨Z1108,Z5292,Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6789,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3323,Z7337,Z3323,Z3323⟩⟩,⟨⟨Z387,(R (R Z4819 u12 12) u76 76),Z387,Z387⟩,⟨Z1361,Z5452,Z1361,Z1361⟩,⟨Z2219,(R Z6900 u119 119),Z2219,Z2219⟩,⟨Z3550,Z7532,Z3550,Z3550⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4936,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1562,(R Z5636 u96 96),Z1562,Z1562⟩,⟨(R u64 Z2464 64),(R Z7050 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3782,(R (R Z7729 u88 88) u119 119),Z3782,Z3782⟩⟩,⟨⟨Z908,(R Z5098 u84 84),Z908,Z908⟩,⟨Z1767,Z5826,Z1767,Z1767⟩,⟨(R Z2848 u56 56),(R Z7162 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4183 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5146 u84 84),Z958,Z958⟩,⟨Z1827,Z6716,Z1827,Z1827⟩,⟨(R u57 Z3022 57),Z7208,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R (R (R Z4759 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨Z1187,(R Z5347 u96 96),Z1187,Z1187⟩,⟨(R u104 Z2067 104),(R Z6817 u119 119),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3390,Z7416,Z3390,Z3390⟩⟩,⟨⟨Z476,(R (R Z4844 u12 12) u76 76),Z476,Z476⟩,⟨Z1395,(R Z5519 u96 96),Z1395,Z1395⟩,⟨Z2254,Z6934,Z2254,Z2254⟩,⟨Z3633,(R Z7584 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),Z5001,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1612,Z5679,Z1612,Z1612⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7079 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3841,(R Z7779 u111 111),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,(R Z5195 u96 96),Z987,Z987⟩,⟨(R u116 Z1854 116),Z6741,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3071,Z7248,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4777 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5388,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6842,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3454,Z7470,Z3454,Z3454⟩⟩,⟨⟨Z535,(R (R Z4870 u12 12) u76 76),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5594 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2289,Z6961,Z2289,Z2289⟩,⟨Z3674,(R Z7627 u111 111),Z3674,Z3674⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5045,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1701 65),Z5739,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R Z7104 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4616,Z87,Z87⟩,⟨Z1074,(R Z5243 u96 96),Z1074,Z1074⟩,⟨Z1899,Z6764,Z1899,Z1899⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7293,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1326 94),Z5429,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6886,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3517,(R Z7514 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z644,(R (R Z4899 u12 12) u76 76),Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5616 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7018,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3738,(R Z7693 u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5778,Z1752,Z1752⟩,⟨Z2735,Z7138,Z2735,Z2735⟩,(R (R (R Z3999 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4741 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1129,Z5302,Z1129,Z1129⟩,⟨Z1957,(R Z6795 u88 88),Z1957,Z1957⟩,⟨Z3352,Z7355,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5466,Z1372,Z1372⟩,⟨Z2230,(R Z6906 u88 88),Z2230,Z2230⟩,⟨Z3568,Z7542,Z3568,Z3568⟩⟩,⟨⟨Z683,Z4951,Z683,Z683⟩,⟨Z1574,(R Z5641 u96 96),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z7056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,(R Z7738 u111 111),Z3789,Z3789⟩⟩,⟨⟨(R Z912 u84 84),(R Z5111 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨(R u57 Z2940 57),Z7178,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4131 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5117 u84 84) u96 96),Z917,Z917⟩,⟨Z1791,Z5852,Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7189,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4747 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5314 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6802,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3372,(R Z7392 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨Z2239,Z6913,Z2239,Z2239⟩,⟨Z3577,Z7553,Z3577,Z3577⟩⟩,⟨⟨(R u94 Z692 94),Z4977,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1594,(R Z5649 u96 96),Z1594,Z1594⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3818,(R Z7747 u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z5163 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6723,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z3045 121),Z7219,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z295,(R (R (R Z4764 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨(R Z1206 u56 56),Z5354,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6829 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3424,(R Z7440 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4852 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1403,Z5571,Z1403,Z1403⟩,⟨(R Z2267 u12 12),Z6940,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3649,Z7591,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),Z5020,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5692,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z7087,Z2596,Z2596⟩,⟨Z3862,(R Z7812 u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4431 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z5206,Z1025,Z1025⟩,⟨Z1859,Z6748,Z1859,Z1859⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7254 u111 111),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4783 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5404,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,Z6849,Z2131,Z2131⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4881 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5602 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),Z6978,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3708,(R Z7639 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5056,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1714,Z5748,Z1714,Z1714⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7120 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5267,Z1082,Z1082⟩,⟨Z1920,Z6779,Z1920,Z1920⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7299,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4804 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1346,(R Z5436 u96 96),Z1346,Z1346⟩,⟨Z2189,Z6891,Z2189,Z2189⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩,⟨⟨Z652,(R Z4915 u84 84),Z652,Z652⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5625 u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2413,Z7040,Z2413,Z2413⟩,⟨Z3756,(R (R Z7702 u88 88) u111 111),Z3756,Z3756⟩⟩,⟨⟨Z875,(R Z5079 u84 84),Z875,Z875⟩,⟨Z1759,Z5788,Z1759,Z1759⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7149 u111 111),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5122 u84 84) u96 96),Z935,Z935⟩,⟨Z1814,Z5859,Z1814,Z1814⟩,⟨(R u121 Z2961 121),Z7194,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5340 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6807 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R Z7400 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R (R Z4837 u12 12) u76 76) u96 96),Z440,Z440⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,⟨Z3593,Z7568,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R Z4984 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),Z5665,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2548 121),Z7070,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,(R Z7753 u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4238,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨(R u116 Z1847 116),Z6732,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z3055 121),Z7228,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4769 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z5372,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6833 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3430,Z7449,Z3430,Z3430⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4862 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1412,Z5582,Z1412,Z1412⟩,⟨Z2273,Z6949,Z2273,Z2273⟩,⟨Z3658,Z7598,Z3658,Z3658⟩⟩,⟨⟨Z758,Z5035,Z758,Z758⟩,⟨(R u1 Z1675 1),Z5707,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2626,Z7095,Z2626,Z2626⟩,⟨Z3868,(R Z7837 u111 111),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4443 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5235 u96 96),Z1053,Z1053⟩,⟨(R u116 Z1864 116),(R Z6753 u88 88),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u64 Z3221 64),(R Z7262 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4789 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1315 94),Z5411,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6865,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3501,Z7502,Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R Z4885 u12 12) u76 76),Z620,Z620⟩,⟨(R u94 Z1476 94),(R Z5607 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6988 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3715,Z7669,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z825 1),(R Z5061 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,Z5757,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7127 u88 88) u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5276,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,Z6785,Z1924,Z1924⟩,⟨Z3320,Z7322,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4812 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,(R Z5442 u96 96),Z1355,Z1355⟩,⟨Z2202,Z6895,Z2202,Z2202⟩,⟨Z3534,Z7527,Z3534,Z3534⟩⟩,⟨⟨Z663,Z4925,Z663,Z663⟩,⟨Z1554,(R Z5632 u96 96),Z1554,Z1554⟩,⟨Z2427,Z7046,Z2427,Z2427⟩,⟨Z3776,(R (R Z7715 u88 88) u111 111),Z3776,Z3776⟩⟩,⟨⟨Z885,(R Z5088 u84 84),Z885,Z885⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7155 u111 111),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4167 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5134 u84 84),Z943,Z943⟩,⟨Z1818,Z6713,Z1818,Z1818⟩,⟨Z3018,Z7202,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5344 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2057 104),Z6811,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3385,Z7407,Z3385,Z3385⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4841 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1392,(R Z5514 u96 96),Z1392,Z1392⟩,⟨Z2248,Z6925,Z2248,Z2248⟩,⟨Z3611,(R Z7580 u88 88),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z4989 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u96 96),Z5673,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2560,Z7074,Z2560,Z2560⟩,⟨Z3835,Z7769,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,(R Z5186 u84 84),Z981,Z981⟩,⟨(R u104 Z1851 104),(R Z6737 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3059 121),(R Z7241 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4774 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z5380,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6839,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,Z7461,Z3446,Z3446⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4867 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5591 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2280,Z6955,Z2280,Z2280⟩,⟨Z3666,Z7605,Z3666,Z3666⟩⟩,⟨⟨(R Z779 u12 12),Z5040,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z7100,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5240 u96 96),Z1070,Z1070⟩,⟨Z1894,Z6758,Z1894,Z1894⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7274,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4794 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1320 94),Z5424,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2166,(R Z6880 u119 119),Z2166,Z2166⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩,⟨⟨Z632,(R (R Z4893 u12 12) u76 76),Z632,Z632⟩,⟨Z1484,(R Z5612 u96 96),Z1484,Z1484⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7002,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3732,(R Z7689 u88 88),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z847 65),(R Z5067 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7133,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4737 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u94 Z1110 94),Z5296,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6792 u119 119),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3326,(R Z7343 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4824 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z5458,Z1363,Z1363⟩,⟨Z2223,Z6901,Z2223,Z2223⟩,⟨Z3563,Z7535,Z3563,Z3563⟩⟩,⟨⟨Z679,(R Z4939 u96 96),Z679,Z679⟩,⟨Z1563,(R Z5637 u96 96),Z1563,Z1563⟩,⟨(R u104 Z2498 104),(R Z7052 u119 119),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3783,Z7733,Z3783,Z3783⟩⟩,⟨⟨Z909,(R Z5100 u84 84),Z909,Z909⟩,⟨Z1768,Z5830,Z1768,Z1768⟩,⟨(R Z2849 u56 56),(R Z7167 u111 111),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4184 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5151 u84 84),Z961,Z961⟩,⟨Z1833,Z6717,Z1833,Z1833⟩,⟨(R u57 Z3029 57),Z7211,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z269,(R (R (R Z4760 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨Z1193,(R Z5348 u96 96),Z1193,Z1193⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6818 u88 88),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3412,Z7419,Z3412,Z3412⟩⟩,⟨⟨Z484,(R (R Z4847 u12 12) u76 76),Z484,Z484⟩,⟨Z1396,(R Z5520 u96 96),Z1396,Z1396⟩,⟨Z2256,Z6936,Z2256,Z2256⟩,⟨Z3642,(R (R Z7587 u88 88) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),Z5008,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5680,Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7081 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,Z7783,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4367,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u52 52),Z5198,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u104 Z1855 104),Z6742,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7249,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4778 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5389,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6844,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3456,(R Z7473 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z538,(R (R Z4871 u12 12) u76 76),Z538,Z538⟩,⟨Z1447,(R Z5596 u96 96),Z1447,Z1447⟩,⟨(R Z2290 u76 76),Z6964,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3675,(R Z7629 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R Z806 u76 76),Z5046,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),(R Z7106 u119 119),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4667,Z88,Z88⟩,⟨Z1075,(R Z5245 u96 96),Z1075,Z1075⟩,⟨Z1902,Z6769,Z1902,Z1902⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7294,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4799 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1328,(R Z5431 u96 96),Z1328,Z1328⟩,⟨(R (R Z2185 u110 110) u122 122),Z6887,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3519,(R Z7515 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z646,(R (R Z4900 u12 12) u76 76),Z646,Z646⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5618 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2402,(R Z7019 u111 111),Z2402,Z2402⟩,⟨Z3739,(R (R Z7694 u88 88) u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R Z5072 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5779,Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),Z7141,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4743 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5306,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1963 104),Z6796,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3353,Z7366,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5469,Z1373,Z1373⟩,⟨Z2235,Z6907,Z2235,Z2235⟩,⟨Z3569,(R Z7543 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u94 Z684 94),(R Z4953 u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1578,(R Z5642 u96 96),Z1578,Z1578⟩,⟨(R u57 Z2512 57),(R Z7057 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3792,Z7741,Z3792,Z3792⟩⟩,⟨⟨(R Z913 u84 84),(R Z5113 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1779,Z5845,Z1779,Z1779⟩,⟨(R u57 Z2941 57),Z7180,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4071 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28397 ok28397)
