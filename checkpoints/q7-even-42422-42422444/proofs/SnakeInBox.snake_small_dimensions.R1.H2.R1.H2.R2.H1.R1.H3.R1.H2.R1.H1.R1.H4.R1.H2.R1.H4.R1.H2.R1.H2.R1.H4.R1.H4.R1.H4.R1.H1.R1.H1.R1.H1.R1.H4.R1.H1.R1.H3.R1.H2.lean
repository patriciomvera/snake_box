import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060483136) (lf 57349) (lf 57349)) (node (lf 88521156264080) (lf 109957605818420) (lf 88521156264080) (lf 88521156264080)) (node (lf 1663051) (lf 6493974572352735019030) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 900803498022609030) (lf 7896161310237346398232) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129204361732267) (lf 1026922976333267002) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724066449) (lf 8781541976481743814682) (lf 114912724066449) (lf 114912724066449)) (lf 3326221)) (node (node (lf 11879587985) (lf 963856090218020892) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 109959216627784) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120967193) (lf 855780690787549232) (lf 8120967193) (lf 8120967193)) (lf 3293511)) (node (node (lf 101715094462601) (lf 1026915279751774252) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 6493929530858903093260) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 3449251))) (node (node (node (lf 1204359) (lf 116557561659476) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 116555749425204) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 792716002353086486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091)) (node (node (lf 81000834017453136196747268) (lf 85765396955164) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 109958679560256) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 8191210140623480274976) (lf 14698602707) (lf 14698602707)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 6442876968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 981901275053113428) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 8781695110963702595632) (lf 122060489244826) (lf 122060489244826)) (lf 3342673)) (node (node (lf 102814874558611) (lf 94566053576748) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150531) (lf 828759097855049740) (lf 55530505150531) (lf 55530505150531)) (lf 9076870068535266394278) (lf 918820090991050763))) (node (node (node (lf 2483200005) (lf 83569326489624) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 8053850164) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8191210135125922136086) (lf 5436465227) (lf 5436465227)) (lf 2023639)) (node (node (lf 385055) (lf 981870486713958428) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 116556286296128) (lf 7449468971) (lf 7449468971)) (node (lf 6376054807) (lf 828759099465662500) (lf 6376054807) (lf 6376054807)) (lf 3457321)) (node (node (lf 954848893111279748) (lf 7516717096) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9076626847213796245654) (lf 1035945568885276758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 1044957171689521246) (lf 6510223393) (lf 6510223393)) (lf 3277151)) (node (node (lf 86322065875085) (lf 1026915280557473836) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 6493929535256949604372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642313) (lf 9328656436))) (node (node (node (lf 1368199) (lf 83570937200664) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 7896161326730020814902) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 6493974574551758274586) (lf 16040714443) (lf 16040714443)) (lf 3162371)) (node (node (lf 2214731789) (lf 954848888547180572) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 126451354222656) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167561) (lf 792726997469364266) (lf 5839167561) (lf 5839167561)) (lf 3522869)) (node (node (lf 1253401) (lf 126450683084840) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 828744803935240200) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139018789) (lf 8191291226307494019142) (lf 57731139018789) (lf 57731139018789)) (lf 3162479)) (node (node (lf 6375858207) (lf 102262098051124) (lf 6375858207) (lf 6375858207)) (node (lf 4899528713) (lf 8781442893991406600212) (lf 4899528713) (lf 4899528713)) (lf 129207851638955) (lf 9329115188)))) (node (node (node (node (lf 548871) (lf 128649974513675) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 954875276826345524) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 7305631311597431685142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1076488969238724782)) (node (node (lf 352267) (lf 8043744270026546003992) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 900822186498523194) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912791199888) (lf 828759099197227040) (lf 114912791199888) (lf 114912791199888)) (lf 3260687)) (node (node (lf 1543675923) (lf 94562295316520) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 954875279242330188) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449786056728) (lf 8781505959779352690736) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3244363)) (node (node (lf 101715631349897) (lf 819749694476828716) (lf 101715631349897) (lf 101715631349897)) (node (lf 1597507) (lf 7674521151578461880332) (lf 1597507) (lf 1597507)) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 1335443) (lf 117657073287254) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1053959967663112244) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 8560081966206000955414) (lf 42336231399437) (lf 42336231399437)) (lf 2023635)) (node (node (lf 95118293049477) (lf 774704901304713244) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 981896874993221696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 999887084515262496) (lf 14698569875) (lf 14698569875)) (lf 3293467)) (node (node (lf 86321931657363) (lf 8053489704) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 116555749523540) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 111063023042628) (lf 53332690034775) (lf 53332690034775)) (lf 3211609)) (node (node (lf 837755303000948874) (lf 918828889500385324) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042086981) (lf 855785093665898508) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243941) (lf 6442778631))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 126451354222644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 909809593067536406) (lf 5302214727) (lf 5302214727)) (lf 16577650871)) (node (node (lf 1187979) (lf 1053928081825628188) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 117655797940288) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 1044936279626416164) (lf 122609976631495) (lf 122609976631495)) (lf 3244331)) (node (node (lf 84023517438318590189256710) (lf 109958679560232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 1026938370838528086) (lf 12416630936) (lf 12416630936)) (node (lf 6778806307) (lf 1071961172301348926) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 87971467575436) (lf 981884780365135924) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023109831) (lf 8781325800401094754324) (lf 127008023109831) (lf 127008023109831)) (lf 128108608659657) (lf 116553870114827))) (node (node (node (lf 79791760533807327459983364) (lf 900803493190172696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 963870382258569270) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 8191075029336124031002) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 3288473609) (lf 1026906483658850332) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 7822338331533634011208) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967255) (lf 1044936280029069354) (lf 8120967255) (lf 8120967255)) (lf 3309887)) (node (node (lf 18143619768329) (lf 125351842578472) (lf 18143619768329) (lf 18143619768329)) (node (lf 483357) (lf 828753600028393480) (lf 483357) (lf 483357)) (node (lf 1603338648727093284) (lf 8781650092559614853200) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375473)) (node (node (lf 35736342732825) (lf 116553870213172) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899512329) (lf 891794094777991188) (lf 4899512329) (lf 4899512329)) (lf 129207784521898) (lf 900822189384204346)))) (node (node (node (node (lf 548883) (lf 8053587979) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1035940071326974004) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 6493992586751244533782) (lf 129206375243971) (lf 129206375243971)) (lf 62129454063665)) (node (node (lf 1400971) (lf 8634040080386325397528) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1026922976333529146) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 7674638256163890004000) (lf 5839167571) (lf 5839167571)) (lf 3227925)) (node (node (lf 10403094675) (lf 94564442800168) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1026932873280389196) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 1044931877553078320) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440973)) (node (node (lf 828750302635278472) (lf 900814488306450476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 5570617411) (lf 6493974566855176880140) (lf 5570617411) (lf 5570617411)) (lf 131407277777063) (lf 83569326358535))) (node (node (node (lf 1089541) (lf 702645107438092312) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 1026940568519524404) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 891813891356016662) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 774704905868115996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 112158239719488) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531270608053633044) (lf 8781541979780278698016) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277089)) (node (node (lf 117108525703317) (lf 109955995140136) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841239) (lf 1026937271326900308) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393488019486) (lf 936857586492899398) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359067)) (node (node (lf 1286173) (lf 963864884700430380) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 936849886958714892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243881) (lf 918828887084204043))) (node (node (node (lf 11074183301) (lf 774702706844860440) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 954863182198341686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 7453376400973216923670) (lf 7449731143) (lf 7449731143)) (lf 2023615)) (node (node (lf 1433739) (lf 837755296893321244) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 119854284357696) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 101166210383910) (lf 135804116066455) (lf 135804116066455)) (lf 3178801)) (node (node (lf 100615582834835) (lf 1026937269984591912) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 126451354222688) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 8781587032269226901566) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 2214846487) (lf 102258876825652) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 7010483405318030360596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925227) (lf 119852807651339))) (node (node (node (lf 84122371432581) (lf 83570400428056) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940888539839889416) (lf 1053942376416755766) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62128917192781) (lf 7305676349792728727578) (lf 62128917192781) (lf 62128917192781)) (lf 3260681)) (node (node (lf 5436219409) (lf 85769960554524) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 954873078608461896) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510256201) (lf 8560181056392919564330) (lf 6510256201) (lf 6510256201)) (lf 3195205)) (node (node (lf 2214797333) (lf 8053981224) (lf 2214797333) (lf 2214797333)) (node (lf 434221) (lf 891813890416492552) (lf 434221) (lf 434221)) (lf 127558718603428) (lf 3482023)) (node (node (lf 87045020344130017658339344) (lf 125351036977204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035271) (lf 8781541973183208931348) (lf 128107132035271) (lf 128107132035271)) (lf 62129856897103) (lf 1026922976333217803)))) (node (node (node (node (lf 1138821) (lf 109958679560199) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 116554675683380) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 7674611229068567592982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13577312605488242360368)) (node (node (lf 80999653353768227677749252) (lf 1035911484024815640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 963880277192015936) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1044936279357980704) (lf 14430150867) (lf 14430150867)) (lf 3211543)) (node (node (lf 12013723795) (lf 4295393320) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 963886874932985940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 8781541988576371720240) (lf 122610245066907) (lf 122610245066907)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 94564442964012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8781370831999322030092) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 85771235524636))) (node (node (node (lf 4630585349) (lf 774702701744554008) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 125351037239348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362968260748) (lf 855766397136388118) (lf 114362968260748) (lf 114362968260748)) (lf 8121147447)) (node (node (lf 139275) (lf 900805692213329948) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1026937269984591936) (lf 4228259887) (lf 4228259887)) (node (lf 14295908500) (lf 8781695102167609573408) (lf 14295908500) (lf 14295908500)) (lf 3162407)) (node (node (lf 7822122132367603810436) (lf 6442975272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 1053958868554301524) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177982670) (lf 999910180299456586) (lf 122610177982670) (lf 122610177982670)) (lf 3490139)) (node (node (lf 18143888187405) (lf 1026915279752134700) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454227497) (lf 102258474123275))) (node (node (node (lf 319495) (lf 963853888912785432) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 7822320307239519846454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 8781559988681230073878) (lf 14966989007) (lf 14966989007)) (lf 16577847519)) (node (node (lf 1695919) (lf 8633913981795782049820) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 128649974775872) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 999900283486847014) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375413)) (node (node (lf 963853893275631750) (lf 117654187327528) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816351084699) (lf 1035953266674679908) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 1044946171204288580) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 4228112411) (lf 102261024309300) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 7010555462912068419604) (lf 57729259987013) (lf 57729259987013)) (lf 1630361895557480490) (lf 126450682724363))) (node (node (node (lf 684626317392527492) (lf 900803494800850968) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 954865381221597242) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 936849887898239002) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195149)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 963880277863219272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704851481) (lf 909828291610361904) (lf 5704851481) (lf 5704851481)) (lf 3162439)) (node (node (lf 84122774184073) (lf 954857684640104492) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732417495893667069982) (lf 1071957875511640072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029942616135) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 8053588020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127557309112518) (lf 6493947550754970746902) (lf 127557309112518) (lf 127557309112518)) (lf 13503521126143398363182) (lf 116557561364544))))) (node (node (node (node (node (lf 90117) (lf 6442975243) (lf 90117) (lf 90117)) (node (lf 10805805208) (lf 1026930672914726964) (lf 10805805208) (lf 10805805208)) (node (lf 58829174317131) (lf 828750302432985110) (lf 58829174317131) (lf 58829174317131)) (lf 16040943791)) (node (node (lf 1138699) (lf 954846690329395224) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 1035930175722225722) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912791199944) (lf 828753601639006240) (lf 114912791199944) (lf 114912791199944)) (lf 3162383)) (node (node (lf 14027071633) (lf 85769960816668) (lf 14027071633) (lf 14027071633)) (node (lf 11879694480) (lf 1026930673720262728) (lf 11879694480) (lf 11879694480)) (node (lf 8120770585) (lf 7305766433879904206896) (lf 8120770585) (lf 8120770585)) (lf 3342663)) (node (node (lf 88520954912905) (lf 1035922479140732972) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292335) (lf 675616914483101708) (lf 12819292335) (lf 12819292335)) (lf 108203214782563847118798886) (lf 3473785))) (node (node (node (lf 1597575) (lf 117654187327495) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 116556286296116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 7305703369191469744150) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 95118293082253) (lf 85766202261532) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 109959216431168) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 891800691847757856) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 1220629) (lf 125351036878888) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1026937269984690260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 1044939579503476798) (lf 122060489179290) (lf 122060489179290)) (lf 3391829)) (node (node (lf 120407060603027) (lf 900814489917128748) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 7010555458514021908492) (lf 46734412161093) (lf 46734412161093)) (lf 9076843046387410583718) (lf 954848888546885643))) (node (node (node (lf 4630683653) (lf 1026904284635398168) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 1035953265466703924) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 8560145016600784257046) (lf 5436465223) (lf 5436465223)) (lf 2023607)) (node (node (lf 647199) (lf 85768349843484) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 117654187327552) (lf 4228243495) (lf 4228243495)) (node (lf 5839052823) (lf 792723698934480932) (lf 5839052823) (lf 5839052823)) (lf 3522857)) (node (node (lf 1237015) (lf 8053588008) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1053959967663194198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 1071984267011932264) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 88521223348365) (lf 100059853537332) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497987) (lf 828744804740546580) (lf 118210990497987) (lf 118210990497987)) (lf 66528037642281) (lf 112155286732811))) (node (node (node (lf 1630343) (lf 8412535036313332006936) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 954863183003811894) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 828750302701420570) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 3288473613) (lf 963856087936139292) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 126451891093568) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885333) (lf 7305703380186586021930) (lf 8120885333) (lf 8120885333)) (lf 3359031)) (node (node (lf 18143619768341) (lf 7516979240) (lf 18143619768341) (lf 18143619768341)) (node (lf 532539) (lf 828750301493461000) (lf 532539) (lf 532539)) (node (lf 1603338648727339076) (lf 8781587036667273412678) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244399)) (node (node (lf 1318945) (lf 102262634922036) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1044936278552674324) (lf 5436416069) (lf 5436416069)) (lf 130857656139978) (lf 100059853537291)))) (node (node (node (node (lf 155659) (lf 7516717067) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 963882476215304244) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 7674566193072293806102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856913489)) (node (node (lf 614411) (lf 963853889584152600) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 8634031091878768312378) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912791167120) (lf 7010555469509138186272) (lf 114912791167120) (lf 114912791167120)) (lf 3326223)) (node (node (lf 1812111379) (lf 900814488306286632) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 112158239883340) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449651839000) (lf 891809487940780080) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3342667)) (node (node (lf 720660063086346376) (lf 819749696624312364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4765294659) (lf 8781325796003048243212) (lf 4765294659) (lf 4765294659)) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 1597587) (lf 1026940568519524363) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 117655261069364) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8781442895090918227990) (lf 44535388872717) (lf 44535388872717)) (lf 2023603)) (node (node (lf 112710479093893) (lf 6862963500321660567580) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470564) (lf 112156629106752) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 1071944679626932256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178785)) (node (node (lf 117108257235091) (lf 102258876825640) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 116556286394452) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520526) (lf 114361557975108) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227993)) (node (node (lf 981870491076804746) (lf 954857685445673004) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505150469) (lf 101164465553420) (lf 55530505150469) (lf 55530505150469)) (lf 66527500755045) (lf 94561490010123))) (node (node (node (lf 11074084997) (lf 7895981166252251250712) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 126451891093556) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 936831191234412566) (lf 6375989323) (lf 6375989323)) (lf 206716307161192)) (node (node (lf 1187975) (lf 85769423585308) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 119853210615872) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 828755801064947750) (lf 122609976631447) (lf 122609976631447)) (lf 3309867)) (node (node (lf 84023517546404981246148614) (lf 109959216431144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416630936) (lf 1035945570093285462) (lf 12416630936) (lf 12416630936)) (node (lf 7181492323) (lf 7674737351848366751806) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 86321998758028) (lf 100062001020980) (lf 86321998758028) (lf 86321998758028)) (node (lf 7896134315035445444742) (lf 828747003763834900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638249700) (lf 116557561364532))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523925016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 963870383869182006) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 8781370839695903424538) (lf 62128917192783) (lf 62128917192783)) (lf 3178761)) (node (node (lf 5435957257) (lf 1035913683047809052) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 918844282663174216) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 936842186350690346) (lf 6510272537) (lf 6510272537)) (lf 3350935)) (node (node (lf 2214797335) (lf 125352379449384) (lf 2214797335) (lf 2214797335)) (node (lf 532533) (lf 828759097586614280) (lf 532533) (lf 532533)) (node (lf 128108474425509) (lf 8781695128555888640080) (lf 128108474425509) (lf 128108474425509)) (lf 3408241)) (node (node (lf 53328528777241) (lf 117653516058676) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259970569) (lf 936830091722784788) (lf 57729259970569) (lf 57729259970569)) (lf 1071985919098699946) (lf 918836583665713163)))) (node (node (node (node (lf 548899) (lf 9329115200) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 112158239719476) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 828753600967917590) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792662138960)) (node (node (lf 1663115) (lf 963853890657894424) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 1053944575440011322) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 8560081971703559094304) (lf 6107603027) (lf 6107603027)) (lf 3277077)) (node (node (lf 12013707411) (lf 1026915279751708712) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1035940071998275660) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 1071953475719954480) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457357)) (node (node (lf 828750302635262088) (lf 954857684640202796) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (lf 135805324288199) (lf 774704900767711243))) (node (node (node (lf 872488965) (lf 7822122132363240767512) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1035947767908483124) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 936849887629803542) (lf 114912724082829) (lf 114912724082829)) (lf 135255098540210)) (node (node (lf 7526974222789667537028) (lf 819740897712701468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 963886874261880896) (lf 1433647) (lf 1433647)) (node (lf 1745106) (lf 8191291205416773091360) (lf 1745106) (lf 1745106)) (lf 3293473)) (node (node (lf 117108257235077) (lf 116553870213160) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 8634112170965712289876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070935) (lf 1044943977549987910) (lf 14967070935) (lf 14967070935)) (lf 3391835)) (node (node (lf 18143888236565) (lf 963864885774172204) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1044936278015803404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500754985) (lf 954857684640038923))) (node (node (node (lf 738671712145571973) (lf 83567179104280) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1035923583015338118) (lf 963870381587300406) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 7674737329858134196246) (lf 7449862223) (lf 7449862223)) (lf 1958111)) (node (node (lf 1695883) (lf 7822257242551085383708) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 119854821228608) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951430) (lf 891813892429758502) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244337)) (node (node (lf 118209782161559) (lf 1035944469373550632) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276715) (lf 126451891093600) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 8781695118660283990078) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 4228128799) (lf 918836583665713204) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 7453205263087864905748) (lf 1646665) (lf 1646665)) (lf 61030076604459) (lf 9060483124))) (node (node (node (lf 110510650499205) (lf 83570937298968) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940892388331913224) (lf 100063612108854) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 62128917192777) (lf 8781415875692177211418) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 9731940489) (lf 7822320292945868685340) (lf 9731940489) (lf 9731940489)) (node (lf 62125695639569) (lf 8412670170690432434248) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967253) (lf 8781541985277836836906) (lf 8120967253) (lf 8120967253)) (lf 3227973)) (node (node (lf 1677893641) (lf 819749693805723692) (lf 1677893641) (lf 1677893641)) (node (lf 434205) (lf 909828288926007304) (lf 434205) (lf 434205)) (lf 15369781412) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 126450682822708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455614601) (lf 8781559987581718446100) (lf 114912455614601) (lf 114912455614601)) (lf 62129856897071) (lf 102263910432826)))) (node (node (node (node (lf 1204357) (lf 981896874993221643) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1026937269984591924) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 8781415873493153955862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1657386792259289136)) (node (node (lf 81000833945388945089052676) (lf 83570400690200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 981894675969933376) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 855771894694527008) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 14161207443) (lf 109955995041832) (lf 14161207443) (lf 14161207443)) (node (lf 3557187621) (lf 8412679184486756958292) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 7674755358550294872112) (lf 122610245001371) (lf 122610245001371)) (lf 3244369)) (node (node (lf 85232590957989897477251082) (lf 1026915279751872556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 8560027917512914272268) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 837755301926486044))) (node (node (node (lf 1409392645) (lf 83566373699608) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 126450683084852) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758972044) (lf 7305766419586253045782) (lf 13758972044) (lf 13758972044)) (lf 7986798647)) (node (node (lf 253969) (lf 918820090991247388) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1035944469373550656) (lf 7449485359) (lf 7449485359)) (node (lf 1745044) (lf 6494001601647080685604) (lf 1745044) (lf 1745044)) (lf 3211559)) (node (node (lf 954848893111279762) (lf 125351036977192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7010591510958326464662) (lf 1053958869091172436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 1044946176573243466) (lf 6510338129) (lf 6510338129)) (lf 3162463)) (node (node (lf 1946329101) (lf 1035922479141093420) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 8781541968785162420236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500738633) (lf 102263909990452))) (node (node (node (lf 581639) (lf 83569326587928) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 900819987475267638) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 8191291199919214952470) (lf 16040730831) (lf 16040730831)) (lf 16577847487)) (node (node (lf 927837190414745734) (lf 837755300651417628) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040583343) (lf 8053850176) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553853078) (lf 1044936279760633894) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391797)) (node (node (lf 7896026202252887867526) (lf 117655261069352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466155454634) (lf 125352379547748) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442819) (lf 1071971067906097220) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 6375596059) (lf 1026922976333217844) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 792714902841458708) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059) (lf 9329049652))) (node (node (node (lf 7379382255801213173892) (lf 900803496411463704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267570048622602) (lf 963872580610555962) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 1044936278955327514) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244301)) (node (node (lf 10805715081) (lf 954848890426392604) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 963880279473832008) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868889) (lf 936849889374634032) (lf 8120868889) (lf 8120868889)) (lf 3211591)) (node (node (lf 101715094462613) (lf 963864884029063212) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732412989545260630046) (lf 7674755336560062316552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029942616103) (lf 3375481)) (node (node (lf 87046201075363972785569808) (lf 918844280247222324) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114362699792520) (lf 7010456384819777716246) (lf 114362699792520) (lf 114362699792520)) (lf 13503516619794991923246) (lf 117656804573248))))) (node (node (node (node (node (lf 548869) (lf 125351036977163) (lf 548869) (lf 548869)) (node (lf 10805805200) (lf 109958679560244) (lf 10805805200) (lf 10805805200)) (node (lf 58829979623499) (lf 7010483406417541988374) (lf 58829979623499) (lf 58829979623499)) (lf 16040911055)) (node (node (lf 106507) (lf 8486457120597125791768) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 102262098100282) (lf 129204227498147) (lf 129204227498147)) (node (lf 941365585509941392) (lf 7674593220167616217120) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535)) (node (node (lf 14027202705) (lf 1026906485001322524) (lf 14027202705) (lf 14027202705)) (node (lf 11879678096) (lf 1026930674257133640) (lf 11879678096) (lf 11879678096)) (node (lf 12691792315561036808216) (lf 7674701315354766327856) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3162443)) (node (node (lf 101715631349909) (lf 94565516607532) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015844192430) (lf 7305586270103599759372) (lf 105015844192430) (lf 105015844192430)) (lf 108203214755541699262988326) (lf 3187075))) (node (node (node (lf 1335435) (lf 117654187327499) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 981902372551442484) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 7453277321781414592534) (lf 44535388921925) (lf 44535388921925)) (lf 1666396739890462770)) (node (node (lf 112710479126669) (lf 963856087935942684) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 954875276826345536) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 909815090625675296) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 83417800140907063963435012) (lf 126450682724392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512780695877238806) (lf 1035944469373648980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 1071961177267748926) (lf 120410617757850) (lf 120410617757850)) (lf 3424597)) (node (node (lf 120409073885339) (lf 918828888426643500) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 7305703363693911605260) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 9328558120))) (node (node (node (lf 4630814725) (lf 774702702281457688) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 125351842578484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 8781505945485701529622) (lf 6376005711) (lf 6376005711)) (lf 16577781975)) (node (node (lf 647215) (lf 1026906483658752028) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1053959967663112256) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 7305703376888051138596) (lf 47834326425623) (lf 47834326425623)) (lf 3162411)) (node (node (lf 47832447000599) (lf 109957605818408) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 117655261151318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 891817184522174526) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 720662262378037388) (lf 954863182198259764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393167559) (lf 7010438369321756573716) (lf 118211393167559) (lf 118211393167559)) (lf 62129453998121) (lf 116553870114823))) (node (node (node (lf 1122313) (lf 7896044216647034552344) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 8486457137089800208438) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 7010483408616565243930) (lf 16040714439) (lf 16040714439)) (lf 3260675)) (node (node (lf 5435957261) (lf 981870486714056732) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 128650914381888) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 7674638261661448142890) (lf 5839167513) (lf 5839167513)) (lf 3162431)) (node (node (lf 13745439023113) (lf 8053850152) (lf 13745439023113) (lf 13745439023113)) (node (lf 483381) (lf 6493992579054663139336) (lf 483381) (lf 483381)) (node (lf 1603338648727339044) (lf 8781650087062056714310) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391)) (node (node (lf 35736342749213) (lf 109955995140148) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 7674701299961603538964) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139946) (lf 102258876825611)))) (node (node (node (node (lf 548875) (lf 9329049664) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 981896874993221684) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 8560009908611962896406) (lf 129206509478091) (lf 129206509478091)) (lf 62129856913457)) (node (node (lf 1155211) (lf 8412679151501408124952) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 963872581281824826) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912656949392) (lf 792721499911225376) (lf 114912656949392) (lf 114912656949392)) (lf 3178773)) (node (node (lf 1812127763) (lf 954857684640038952) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 8486529206778466173004) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 909823886718697520) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 828750302635278484) (lf 837764092986343468) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 5033730115) (lf 6272586616372495335436) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 85771235328007))) (node (node (node (lf 1597603) (lf 8053850119) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 117655797940276) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 855785094336987158) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859795)) (node (node (lf 112711552835717) (lf 774704902110019612) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470540) (lf 1053954470104891456) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 7674737335355692335136) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 117108525670547) (lf 963872580610506792) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 8486529211176512684116) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 127555697705028) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277145)) (node (node (lf 981886983818403978) (lf 954857686519414828) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 97926681115943860034904130) (lf 891813890684928012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 57731273498665) (lf 837764092583575563))) (node (node (node (lf 10000375941) (lf 774702705234247704) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 128650914381876) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 1044917583901917206) (lf 7449731147) (lf 7449731147)) (lf 2023663)) (node (node (lf 1433745) (lf 85769960456220) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1026940568519524416) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 828759099599880230) (lf 118211661586583) (lf 118211661586583)) (lf 3326251)) (node (node (lf 84023517546408279848181766) (lf 963886874261880872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515672) (lf 117655798153302) (lf 1515672) (lf 1515672)) (node (lf 15504023779) (lf 8560181067388035842110) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 87971467526284) (lf 1035927976698888244) (lf 87971467526284) (lf 87971467526284)) (node (lf 8486430125394151096454) (lf 6493974571253223391252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638249672) (lf 117656804573236))) (node (node (node (lf 79791760605869319544422404) (lf 963853888912883736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1035927976699232310) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 828753601236353050) (lf 53331750395977) (lf 53331750395977)) (lf 3211529)) (node (node (lf 3288604689) (lf 1053928081825726492) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 918844283200045128) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120885321) (lf 1071950177185071146) (lf 8120885321) (lf 8120885321)) (lf 3547567)) (node (node (lf 1677910025) (lf 126451354222632) (lf 1677910025) (lf 1677910025)) (node (lf 532525) (lf 855785093397463048) (lf 532525) (lf 532525)) (lf 15571132642) (lf 3441009)) (node (node (lf 53330676293661) (lf 119852807749684) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 1071938082557165588) (lf 5436416009) (lf 5436416009)) (lf 1957999) (lf 918836587893719098)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 963886874261880884) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 6494019608349008805910) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792662138928)) (node (node (lf 1155085) (lf 963853891194765336) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 102262635364410) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 8781442900588476366880) (lf 6107619411) (lf 6107619411)) (lf 3326229)) (node (node (lf 14161191059) (lf 94565516541992) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1035940072535146572) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7453376415266868084784) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 1269787) (lf 963864884029161516) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 85765396856839))) (node (node (node (lf 1409359877) (lf 702645111196188696) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 119854284357684) (lf 94569074278532) (lf 94569074278532)) (node (lf 13960323274) (lf 1044936278686892054) (lf 13960323274) (lf 13960323274)) (lf 8121147495)) (node (node (lf 7527046280383705464964) (lf 837755296490618908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 981901273039798336) (lf 3288719403) (lf 3288719403)) (node (lf 14295908500) (lf 8560226086891635212320) (lf 14295908500) (lf 14295908500)) (lf 3326241)) (node (node (lf 117108525670533) (lf 117653516058664) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1035944470044786772) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070927) (lf 1071965575314260038) (lf 14967070927) (lf 14967070927)) (lf 3440987)) (node (node (lf 18143888236557) (lf 963864886311043116) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115943860034904068) (lf 1071957875780075532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66528037642341) (lf 981879282806915083))) (node (node (node (lf 73735) (lf 900803493190074392) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 100062001102902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 8781541974282720559126) (lf 14027448523) (lf 14027448523)) (lf 1958079)) (node (node (lf 1433735) (lf 7896044218846057807900) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 125351037239360) (lf 16040452267) (lf 16040452267)) (node (lf 999917328870719638) (lf 909828290939273254) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260721)) (node (node (lf 118209782145171) (lf 116555749425192) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 8053981280) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772475619) (lf 1071965570347876420) (lf 15772475619) (lf 15772475619)) (lf 3457383)) (node (node (lf 6375612447) (lf 954865381221548084) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 8781370836397368541204) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098570) (lf 9328918580))) (node (node (node (lf 110511187370117) (lf 7822320290746845429784) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 900822184887844922) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 792718201376342042) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326217)) (node (node (lf 10805715085) (lf 7896161312436369653788) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 8634031099575349706824) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510256153) (lf 7674755355251759988778) (lf 6510256153) (lf 6510256153)) (lf 3260741)) (node (node (lf 2214797321) (lf 837764092583641132) (lf 2214797321) (lf 2214797321)) (node (lf 368669) (lf 936849886690279432) (lf 368669) (lf 368669)) (lf 15571132580) (lf 3391859)) (node (node (lf 87046201075363972919820312) (lf 128649974513716) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 128106595147913) (lf 8781587009179482718228) (lf 128106595147913) (lf 128106595147913)) (lf 110620845065368920025317422) (lf 116557292929088)))) (node (node (node (node (lf 1335429) (lf 963886877818667092) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1035944469373550644) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 828759098526138390) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974947)) (node (node (lf 81000834017446539126980612) (lf 83570937561112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 109957605818432) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7305766425083811184672) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 12013756563) (lf 117653515960360) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 963886876006727764) (lf 3557072917) (lf 3557072917)) (node (lf 120410684874907) (lf 8560199074089963962416) (lf 120410684874907) (lf 120410684874907)) (lf 3260753)) (node (node (lf 85232590957988797898440714) (lf 1035922479140831276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1017928978064261315) (lf 828753600296828940) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 135805189808295) (lf 85770967187484))) (node (node (node (lf 2483134469) (lf 83567179005976) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 128649974775860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13960323212) (lf 7453340372176197894166) (lf 13960323212) (lf 13960323212)) (lf 7986667575)) (node (node (lf 385041) (lf 954848888547082268) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1053958868151468096) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 828753601907441700) (lf 1761367) (lf 1761367)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 126450682822696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 116556286525524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 1044949475108126800) (lf 6510338081) (lf 6510338081)) (lf 3211615)) (node (node (lf 88521223397525) (lf 94565516967980) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821732469624815622) (lf 8191291194421656813580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500738601) (lf 9060220980))) (node (node (node (lf 1122439) (lf 1053925882802372632) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 900819989085880374) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 8781587010278994346006) (lf 13893198023) (lf 13893198023)) (lf 16040845503)) (node (node (lf 1187857) (lf 900805692213428252) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 125351842578496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798001593970114710) (lf 1071957877524906022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424565)) (node (node (lf 963870386017198214) (lf 117655797940264) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 104466155454618) (lf 126451891175526) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442787) (lf 7674755370644922777670) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 4228112407) (lf 1035930175722176564) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 7305703368091958116372) (lf 5436416071) (lf 5436416071)) (lf 131407411962027) (lf 9060679732))) (node (node (node (lf 900799099506311300) (lf 7896125281440327368728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 981886979388473402) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461164236816) (lf 7674737332057157451802) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260685)) (node (node (lf 11879456905) (lf 954848890963263516) (lf 11879456905) (lf 11879456905)) (node (lf 11879694508) (lf 981894676372734024) (lf 11879694508) (lf 11879694508)) (node (lf 8120967241) (lf 1044936280431722544) (lf 8120967241) (lf 8120967241)) (lf 3227975)) (node (node (lf 88520954929289) (lf 981879282806980652) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309487) (lf 828743704692031500) (lf 105015911309487) (lf 105015911309487)) (lf 57731273252903) (lf 3408249)) (node (node (lf 88521223381137) (lf 954873077803057204) (lf 88521223381137) (lf 88521223381137)) (node (lf 127556839325832) (lf 7674539171474529533974) (lf 127556839325832) (lf 127556839325832)) (lf 16040943847) (lf 117653516058635))))) (node (node (node (node (node (lf 155655) (lf 126450682822667) (lf 155655) (lf 155655)) (node (lf 10805772432) (lf 109959216431156) (lf 10805772432) (lf 10805772432)) (node (lf 99739700883462732043010058) (lf 720658408315027478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911023)) (node (node (lf 221195) (lf 954846691940007960) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 102262634971194) (lf 129205167038635) (lf 129205167038635)) (node (lf 941365585509941392) (lf 7674611234566125731872) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244303)) (node (node (lf 1204243) (lf 94561490010152) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 109959216758856) (lf 1466419) (lf 1466419)) (node (lf 12691900401952093700120) (lf 8560145030894435418160) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3195211)) (node (node (lf 101715094446217) (lf 94566053478444) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356162593) (lf 7453160222693544607756) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777123) (lf 3219847))) (node (node (node (lf 1597579) (lf 117657073090646) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 117654187327540) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 7674638250666331865110) (lf 44535388921869) (lf 44535388921869)) (lf 2023651)) (node (node (lf 112711552868493) (lf 85768349745180) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 963882476215304256) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 936836688792551456) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 83418980732527781374738436) (lf 7516618792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 1053958868151566420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 108863999754308) (lf 1826911) (lf 1826911)) (lf 3178841)) (node (node (lf 120409073868947) (lf 8633995055385167888428) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 8560081960708442816524) (lf 55531042054213) (lf 55531042054213)) (lf 1908841) (lf 9328656424))) (node (node (node (lf 9463472261) (lf 774702703086764056) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 125352379449396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 891795194289618966) (lf 7449747535) (lf 7449747535)) (lf 16577781943)) (node (node (lf 81605370723245044590002182) (lf 1035913683047710748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 117655261069376) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 8560081973902582349860) (lf 52232641372183) (lf 52232641372183)) (lf 3195179)) (node (node (lf 84022336846697872777953286) (lf 1026930672914726952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515702) (lf 117655798022230) (lf 1515702) (lf 1515702)) (node (lf 7181475939) (lf 936853181466968126) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 87971467575444) (lf 963870381587218484) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023060679) (lf 8559964871516177481748) (lf 127008023060679) (lf 127008023060679)) (lf 66527500509225) (lf 116557292929076))) (node (node (node (lf 79790579942186610048679940) (lf 837753100017549336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 954863184614424630) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 7305631313796454940698) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 2214731785) (lf 85768349941788) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688745) (lf 8053981248) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272585) (lf 8560081977201117233194) (lf 6510272585) (lf 6510272585)) (lf 3211583)) (node (node (lf 1677910037) (lf 1035953265466703912) (lf 1677910037) (lf 1677910037)) (node (lf 483373) (lf 828752500516749320) (lf 483373) (lf 483373)) (node (lf 1603336999258325028) (lf 8781587038866296668234) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 53328528793625) (lf 112155286831156) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047028805) (lf 8781505944386189901844) (lf 7047028805) (lf 7047028805)) (lf 130857655943338) (lf 102263910039610)))) (node (node (node (node (lf 286739) (lf 9060679744) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 112156629106740) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 8781370837496880168982) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849)) (node (node (lf 1269899) (lf 8486466127796380549144) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8634040099078023069754) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 7305703374689027883040) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 10134659219) (lf 963864884028997672) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1026932872743518284) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 936845484885573680) (lf 52232909840411) (lf 52232909840411)) (lf 3391821)) (node (node (lf 828746454143238280) (lf 7822257251347178405932) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 83571943833624))) (node (node (node (lf 7158066364012550996100) (lf 9329115232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 119853210615860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920104460) (lf 101165136642070) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859763)) (node (node (lf 112711552966797) (lf 8412490002516081475612) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 112157702848576) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704818709) (lf 8560181050895361425440) (lf 5704818709) (lf 5704818709)) (lf 3244321)) (node (node (lf 86321931657349) (lf 1053944574500093992) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642841255) (lf 1026937270790029396) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756454942) (lf 130854232637508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342681)) (node (node (lf 981886983751221386) (lf 954857687056285740) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926090784102505085681668) (lf 909828289194442764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528037642343) (lf 94562295316491))) (node (node (node (lf 11074117765) (lf 774702706307989528) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 8053981236) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 1071939182068793366) (lf 6375989319) (lf 6375989319)) (lf 2023647)) (node (node (lf 1695889) (lf 819740898383806492) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1053962166686400576) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 855785095410728998) (lf 122609976533143) (lf 122609976533143)) (lf 3522861)) (node (node (lf 84023517546408279781031942) (lf 116554675683368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 125352379449440) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 8781541996272953114686) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 2214846491) (lf 100063611633716) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489772093574) (lf 828750302298767380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15638233288) (lf 117653515960331))) (node (node (node (lf 79791760605869320014209030) (lf 83569326686232) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920940892388331929636) (lf 100063611977782) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 62127843418185) (lf 828755800259641370) (lf 62127843418185) (lf 62127843418185)) (lf 3227913)) (node (node (lf 5436088337) (lf 85769423683612) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 7896161336625625464904) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885273) (lf 7674737340853250474026) (lf 8120885273) (lf 8120885273)) (lf 3178821)) (node (node (lf 18143619751945) (lf 126451891093544) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 101164197117960) (lf 532509) (lf 532509)) (lf 127558718603428) (lf 3457393)) (node (node (lf 53330676293657) (lf 6442975284) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 7674737328758622568468) (lf 57729796874249) (lf 57729796874249)) (lf 62129856929895) (lf 954865381221548043)))) (node (node (node (node (lf 1106053) (lf 109957605818375) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 981901273039798324) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 7010528442413815775254) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792661942320)) (node (node (lf 42334217805837) (lf 1026904284635856920) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 954873077803057216) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 936849888300892192) (lf 6107586579) (lf 6107586579)) (lf 3162391)) (node (node (lf 10403111059) (lf 102258474123304) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 112158240014412) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 7674737344151785357360) (lf 122610245066955) (lf 122610245066955)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 981879282807078956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 8191075021639542636556) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 85770967089180))) (node (node (node (lf 2483101701) (lf 702645112806801432) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 119854821228596) (lf 125355869642914) (lf 125355869642914)) (node (lf 114362968260748) (lf 1071957876451164182) (lf 114362968260748) (lf 114362968260748)) (lf 8121147479)) (node (node (lf 7527046286980976582794) (lf 85766202359836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 116554675683392) (lf 3288719399) (lf 3288719399)) (node (lf 14295908500) (lf 8781650066171335786528) (lf 14295908500) (lf 14295908500)) (lf 3195173)) (node (node (lf 702645114753925252) (lf 119852807749672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322647) (lf 1035944470581657684) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038159) (lf 936859785516154954) (lf 14967038159) (lf 14967038159)) (lf 3473755)) (node (node (lf 15944730714125) (lf 981879284283686956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 891789696731480076) (lf 1630279) (lf 1630279)) (lf 62129454227529) (lf 102263641554996))) (node (node (node (lf 188423) (lf 954846689523826712) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 100063611715638) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 7674755344256643710998) (lf 14027448519) (lf 14027448519)) (lf 1827007)) (node (node (lf 1695879) (lf 8412553052910864777244) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 126450683084864) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 936849888703545382) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309873)) (node (node (lf 819738705199775878) (lf 116556286296104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1035953266137808996) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 936859778536783940) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 2080595991) (lf 963872580610506804) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 828753600833699860) (lf 4899528773) (lf 4899528773)) (lf 1630363545429098538) (lf 125351036878859))) (node (node (node (lf 110511187435657) (lf 7896107267041817853976) (lf 110511187435657) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 918836583665762362) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901283135817486237712) (lf 7305703371390492999706) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178765)) (node (node (lf 11879456909) (lf 954848889352650780) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 954873080219074632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120868937) (lf 891813893100847152) (lf 8120868937) (lf 8120868937)) (lf 3342661)) (node (node (lf 88520954929301) (lf 94562295382060) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1044936277747367944) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3424627)) (node (node (lf 87046201075363972919820304) (lf 7516717108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107132035209) (lf 5903651740395191353366) (lf 128107132035209) (lf 128107132035209)) (lf 13503521126143666798638) (lf 116553870213131)))) (node (node (node (node (lf 1597573) (lf 116557561462868) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1053958868151468084) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 7010555464011580047382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974899)) (node (node (lf 81000834017453136398098442) (lf 1026904285978066968) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 1026930672914726976) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 7674701306558673305632) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 14161240211) (lf 119852807651368) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 963886876543598676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244874) (lf 8560226095687728234544) (lf 122060489244874) (lf 122060489244874)) (lf 3293521)) (node (node (lf 85232590957989897410068490) (lf 94565516705836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 8560054939110678544396) (lf 55530236715075) (lf 55530236715075)) (lf 9076870068535266394310) (lf 85766202163211))) (node (node (node (lf 4630618117) (lf 900803493189976088) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 7516979252) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 7674701301061115166742) (lf 1695823) (lf 1695823)) (lf 2023655)) (node (node (lf 647185) (lf 963856087936040988) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 116555749425216) (lf 4228243499) (lf 4228243499)) (node (lf 6376054855) (lf 8560054952304818077732) (lf 6376054855) (lf 6376054855)) (lf 3408169)) (node (node (lf 954848892909928580) (lf 128649974513704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1026938369496318038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 1071971072872398928) (lf 53332689952801) (lf 53332689952801)) (lf 3244383)) (node (node (lf 88521223397517) (lf 94566053838892) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 5903633724897170210836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731139051561) (lf 4295393291))) (node (node (node (lf 1237127) (lf 83570400329752) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 918834387595395126) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 8781695096670051434518) (lf 14966972619) (lf 14966972619)) (lf 135255903944894)) (node (node (lf 1140957193) (lf 918820090991345692) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 125352379449408) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 7010555475006696325162) (lf 6510272597) (lf 6510272597)) (lf 3473717)) (node (node (lf 963870385950048390) (lf 125351037239336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466155389082) (lf 828743704423596040) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 8560199086184591867974) (lf 1876069) (lf 1876069)) (lf 3506539)) (node (node (lf 6375596055) (lf 1053944574500094004) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 7674638249566820237332) (lf 44535120453641) (lf 44535120453641)) (lf 131407411765419) (lf 8053489675))) (node (node (node (lf 900803497552822404) (lf 918817893310365720) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082665643) (lf 102261024358458) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858317001) (lf 8191246166121964421146) (lf 114912858317001) (lf 114912858317001)) (lf 3293453)) (node (node (lf 14026940553) (lf 963856088607408156) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 1026930672914923592) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510157849) (lf 1071957878195994672) (lf 6510157849) (lf 6510157849)) (lf 3260743)) (node (node (lf 101715631349911) (lf 94564442865708) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325111) (lf 5903633720499123699724) (lf 12819325111) (lf 12819325111)) (lf 65428391780423) (lf 3424633)) (node (node (lf 88521156264080) (lf 963880277192015924) (lf 88521156264080) (lf 88521156264080)) (node (lf 127557309112456) (lf 8781343815899115896854) (lf 127557309112456) (lf 127557309112456)) (lf 131407411994831) (lf 119852807749643))))))
set_option maxRecDepth 524288 in
private def p25803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b213ec08904f9102e045840a84f7022413d419d810e067203cc05f00f11d363c087768e8f1e043a6470f8f121c3a331c7790cc51cae3bc872a8d231de434846838f0a1a0a330c7850cc11c163c287608ddb1e1438246e18dda1b82367c6ed0d9d1b0e37686c28e731d1c39c47158e8e1c523aac7710eb91d4e3b887548e271dc4389474f8ee21d3a312c78b0c491d163c587568e871e2c3a946eb8dd61d12397c6eb0e5d1c8637587208def1bac37b47418e861d9a396c7650e811bc63b2872c8d631d9435846b78f0e1bc2332c7870d6d18963b98624802b199400a46638cc60052330c6610029375608680571ba9396e0e78e5a9cc303cc0238dd09bf701846fd4dad812236b2246c091091936060318d809aff03fc6bf4d8b8206362a20cc093083102d604680b484a30184128441b8126106a20fc093083d0956030825484a70184129425780c2095a149c09105250a3e048828e8523024414843cd80c60f320aec05f02b9057e02f815e80f7017403d408180ba0202059c08d016502c604680b0816f023405b415b80be056a0acc05f02b101f602e807c9aef023c6bb41ab811e06aa0d4c08f03510f3e03183ce8797018c1e54d9b8726366a6c4c04b1b11363607f8d8c84b3018412c4e5f85b637d26fbc05f008e37da6e5c05f02ee372a72ec17503e5396e043810b0366065a711c54107da388a72cc55b005d395e087815780be055a16ec60305b9395624c84b29ca703d41034e5181ea07fa727c05f02fa055a1e8c06307a11ba63a186e88e171bac3854b1380962c4a03cc04900f11a8e3c286a29c9b0214071829d007a0262725c10902c6051a724c08f1c75391e1158d7c9c8b084411c4e43878e1362720c05d009601f2344c36711a1031e34480c69b1f012c6c74e3f87ea01f271ec10508ae036a71dc1051c73116406d4de79bce027271bc17d00be056400d8df680f305e403c46938eca1a4a71ac60f08ed38ce1c381f09c631be43354e2f96221692716cdff03f138ae37d87078f0e1c1a714c0910592036a20ec093083937660638dd90291108604984209c4f018416580da9c4b0f9423a4e2380de38866f781f89c3f0e1c46e422f845e0dac17b4e1d819e0c0a70dc0330139386602a83df0775385e38b84768d171a2c0634e15821e04fa709c5d30815360e29f8d829c2319bc38d46838d06031a3bac7890eea1892707c53f08f537360638dcd03f11bce3bc86f29c1b084c15647038dd61c0a354c6e90e861aa26f3cde7018d382e02782a51c13084c11a46858d0a031a6c1c0c708f6360c3414dd78422375a703c05501be02640348e058cde19ea289c4950a52144a13bc08904ed380e1378e018d821e0a6ffc69b0d5d37f639086eb0d011b2e36587430cfd23661b288d89bd7023407b82a71bd537ee16582508d831dc436047338f121cca3bfc7810efd1c8e3c487229bf316ac6be468f8d1e1e1c3364df781f605f403c4df588b6036a6f2c0f31bc937ce10882349be303ec0ff46c58f0a1b1235ec7790d7937be357866f8ef219ba6f6c057018e37640a746798f0e19e26ccc5650c4a36643a44deb809e02c2363c7870d8d37a60e781b5018e026c6f3c6830f0a19da6f2c08d008e02c26f1c0470092072a343c687018d1bf63bc86fc9bc3043436b4d8d809636326efc0931bbb115406d4ddb9bb2031a36bc6d7018d1a6e3bc869a9bb31a6c3bc86868daf1a2434e81468ccf199c36b46978f0a1a5a6e1c0c71b8619aa6ebc2d700c20ca412846d18da20bda6eac1d7028d374e2e4823a8d731e1435c4dd180ba01e2352c7870d491be63c286f89b9f1aac0f94dcd9b861aaa0d6c08f0359372e08781569b931a5c3c2866a9b8f1ab46e2c7870d1d36663c587728eb3024c6cc423f8f121d6211bc237003a08fa0d7c08f022e06ba6e1c7850d0501fe02e807e8edf018416b821104a519a6334876e9b83007c01682349b7f023c0d7421d843608743194dbd814a10f26ddc77d0db71e2436d4db99b3a00ba6dbc04f04711b8e3c586e29b6b12542894db3893236c609884b493030dac4c047778eee1892392c7810e491cc63c587309b5f1cc43c5877a8dbb1e0436e4dad84420b54148448d85a60a3a241c483019e123258ac21504260d82589c05d01fa01e226dc39309b52c46049845d07261082587c10f026d2c365868b0f0b5216d458a4b0f962e16ac5894b0d96222c3c2d78b0c8da31ae43c286d09b57118c26785388dcb1e143724da980c6135c319859907a1369e29c8d9f09b1369603183cd0c8a0f2a6d1c6ff0d3b1d9434e4da1879a164e2c485930c65367e320853881af034c06b802e9b3b085410b86329b37018c22e83ca9b33117c2104d9788ce036a6cac6270c5a135a6c9c4590a7111e622084789b2303ec0be82009b1f03ec02e818900f11cee3c2873a9b1b01741fb807c9b1711642454d8980ba03f403e4d8782020c0a6c2c4750df2360e3c2871689b7024c22e841889ab136c31484d49aff115c6bf4d8188ae0fcc1e54d7f87e6122a6bec64b0aca35ee3be874b8f121d2a6bcc4050a2935de08f81aa965318b431485a30b3e0b641284b1d963a2ca42718b44963b13a42798b1c9aeb127424f802e84b3086416882589ae735cc27484ed153935ce54c84fd158535c65648adb09ce2a8a6b7c24304dd35b623784731615) (q (ReplayFast.packedGroup 6 0x1adc3364ec187163b023e3c36b0f8d018e031805f093213627ccc6b7075d20060b58b608fa720041b587d281ab035406583028f1f0dac3c74f9780c2017c1bf830f06893e56130825d19813e4e2a685a29f2300741284f8f8ce21bfc1ef83b9000a01a27c6c38b07ae0ee27c5c4b30279398e23a8e630e353e2602380f300f53e1e00f8023004e00b47c2cd75096d3e0e2208425080e0ebc37987089f0311941e64f7f8aaa17aa7bec2bb01c61a1a1bdc1e1058e0dea7bdc4a31ef30e6c3194f7782ee05627bac51b09b53dce0ee814e9ee303cc03e4f6f80a215ca4f0c36b13c1176e23085db0736106a7b6c7550e6d1b663a286d89ed71df43a585629c970ff472583fe9ed3012403f46238c460c7a6ddc3a70dbf151c2b143a5874a16ec2b1461f8b6a187c3a785650c3a188c3258dbb063d187e36f8783063e187c3254f67882610ea5c4c54d17113d962a782810bc93d8e32484d29ec317bc2a585d49ebf02bc1564f5d96d233441ed8cd29eb7332c66a85d319b91db63a3876c9eb3048c18f4bcf99d22ecc14c8cfc971317242b64b83979e2e242128b82979f109c2148c4a9797024c046843a96fb2f3c5e581b516f93d5e046809105593d56046808f0395390e3228e429ea7151c2b24f518b86192a7a7c4050ba93d362dc85649e97024c0478f469e9310142ec4f47893614927a2c08d01220aba2c3c5870c653d0e01980691c0a1d827a0c08d011e072279fc3730f753cf6168821904a53cee1658f388443087c11086329e7308441294f37820a122279ac08b08961a0a654c53b0a8232a2799c0f7054602d2798c35703513cbe08080da9e5b11941e74f2b84260a3a794cbb300762f8a6bdcd7b0c953b9e2508ee68acf151c2b34f279e36036c04783608eff1dfc2eb4f258c2a3c8e33487829e43143c2034f1f80a204f278ec5d30811065e0eb810d032d39b60218e6c8bef174c2fb4f1b81220b4c06d4f198bca2c4278bc2d704a13c5625785048d1f0fa4257868f00d13c4e08e83550a6636fa347c68f024d3c4608e8dbe9bb3015c6ec4f0f8aae3c3632386329e170ad4106829704f13c26228857907753c1e06c80cf04a6007403e4f05822e057a77cc45d1df1376e0e88ddb02990e161ab82d307093c0e1ab848c860b03dc05a42fd860a033417e4f01815e0732491cf01124624a42dc8a469247170c2da89229e03293c49385bd14893bfe2a285649b3315146cc4a8386d62a0a0a0c111035104ee0a0801b02753bce77984b29dfb126c2594efb81f2122277cc393079910c61d484309def126c25c4ef58c920cfa779c62d0ad93bc624c84b49ddf0a1c1b04eed8a9e178a775c4130a3d3ba6324815309ad3b9e0d285209dcb1adc38c4ee38aa615440174ee18936147a403c2870bc91f66403836b0fb13b7e143835a8523084c1484edd8116022476d477f8efe1d6a217c471085d3b6e2a385d89db3124c28a4ed78c82197a76ac08b089a1a0a769c08d01ea036a768c01b04693b3e1a8837a9d9b014411d4ecb820608125d1c2bb058e2e8a71cc1031c713b2634b86769d8f06e404c4ec58aaa178a761c0e3085200fc04e4ec180720f6c1dd8e3100d13afe02380b29d7b128428f45198a3235da744c0991d1207ca75dc19302ad3ae608881bd03513ade072803f0856027275ac1a9035a047c28f4e598aba3962759c2cf06050e5e1cb83950c653ac6181830501b202bc24447358e9a1cd42884eaf89261442756c31d02493aae08283029d5311143414ea7859a3a9607b83029d4700cc1f2842b1d4301a474fce050135373e34b8dce9d3b153c2b64e6582ee399274dc2c10d0d3a6602f80da9d2f0d4415f86a30d8a3a54007827c9d2b0d440ec81969d270c3c1b04e3b859a38ea748c54108e93a3e1c583b89d1b043c0af4e5f80be397a745c1f301363a2633c86ac866f0cdc19886329b2f0b6c6cb4e878a9e17a2742c6910cf53a0e23183ca9d031a8c0cc4e7f8846121273ec103040d1b2e01980df0d9539ee215809a9cf3115c1e54e778a8207ca73ac58f07a100560a4869d002939ce22b84849ce303d42454e6f8a8207da6ffc53d098207cc6ff81489c2f1a0c70b4e6d895e049a735cb15046939a62a0889a9ccf0d3c0cb4e65838607fa11ecd9d0479398e337806a9c2703a41f68e129ca30e2c1dd4e4b88ae0f4271fc4af157d38f62a28d7c9c4b1c5c23a4af58bce2bd2711c2db01b5386e39885108d97026436582789c33076c3414e138c1e111c23b4e0f83620812703c0fb030637a60248dd09bcf0fd47204343868605626d0c1c31ca10d0e324833c86770cec31583429ae701547114d71810a379a3c5c0e11bd11e260318da08f0f03ac7124785888a383a3c0c08b1c251de60428e068eef35cc6b8477383a2392a3b8c0631c7d1d9e0318e3c8ecb110c70c4761810a386a3aec051046901ae02a806a80cf0154033406d80aa01b2034c05500d101be02a806e832f021c0cb424580b2091204ec0850139028604280a084f3022413c4199810e06620cfc087033d0ef602d83bc8777016c1dd4099810a0262204c08b08110ee602d83b88783016c1e043bf80b60efa0cdc0870335092602c8248848f0164123414f80ae053a0a4c0570291052e02b814a829b015c0a6414780ae051a203c08b080d026e042809a813f021404f475788e2) (ReplayFast.packedGroup 6 0x8b41158910a1d7434c4fc50e98c8e156431950e58c5a18a487250e7815610f25baccd704c22dd24c8c371132126761b8899ca1cb09342d250e38c5e0d6a85cc37321714386322863292bf089c4af50df861e0df41ad50dd80a212e254bc4fd152d419e83384d29af735ec36f48a9a17622a2856c22d04562422454d0ad115142ee1b58373217522be1b988ae8e031d04380498393e60db44c150d986d6436286dc36d11e1434686889eea1b30dc44d050d7933213cc4d050d586d60dc44cb50d386da261a868c36d12fd433e4f6836d12f943361b58adaa1970dac56550c984ea06541838360a18f00746fd50c58e861dea6fcc5450c6a37e2861c3090c7618924e6c635139943064d0837113f142fe1b588c4a17b0dc44cd4dbb8b7636ea85dc3711159428e31a90a2a1730dc445848a991520db445b4f7987323de285bc4e309e62cfa856c36f215942d61b590b386e2264a457c371115d42c623080daa15f0dbc1b990ad86ea25da855c04f0165230e1b588c2a1530dcc4f746d98db21762853c36b11d522ee45d836f13cd3bfe1158efea14b025415850a38b56192a850cb4f09be2d2284fc6450b3d42761878f0ea1370e4c22e841aa13318c41ae48ff89c623fa5a1c4e31685425e0d58360a12b1154259849d09361082849d08f1f493d8e7b184d4a1231904319508f88aa122a846c6450b49422e096802ea11335d425950878842115421e5085826e12e26d7cdaf0a29420e00d81aaa1031d6c3a386de9f5b3eb42ba4a8586ca2a1283fc2c9052541f6015801f027927761b189dca0f7276483cc36313dd41de1b5836514fd41d61b28a86a0e70dac838c36514f941be2798ad8a0db0dac5664adf86d62b7a835c309063d41a624080daa0cf18b42cf5065894600ba831c36b15712b4e1b58ad2a0c313cc51f505f89e628ea82ec7450ed1416e1bf86430cbd416631f85a4a097231c1b789f2a08f412c8235057894a00ba82ac5b312a9414e0a984d4a0a30cfc827c11703554136081848aa0970dcc1b588f0a09316d430a5047919a0dbc4fc5041a082232a7bdcf7b0841411611f876b0c25410e2a38f4c91db0dbc4f6479d91da1e72472c37311c941061b9836b11dd23961b588e495df13a427e8aeea07f00bc18b903d894a18ca81dc4e3144d40e627e89fca06f0dcc474503586e6233a819c0f11c2d40c601581aaa05f151c723c5bd1c8d40b600f823aa0570f1c7f9415d82ba0642814c05105614096812902786ca0dac53c502593aa277e1b189e891b323644ef48cb91960dbc4fb5023846615ca810c8c306de27ba6edc0571bb52c1627884f3160927d616483028f7b23443de48c993e20dbc46248bd917a0dcc1b588e0917b22f41b789e88f3b23241b789f48f2f1e743cb501f84320b44149501d822204fa80dc4f109e6137c57d488189d2220280cc36506e6234a46cc37311b11e761b9836b0f3923461b5837306ca2342476c36b06e623b23dec8b50f79405e27984df145922d61b783631169405627884f3140d277e4ef836911911ef645b836913a11e5e3cb836f0f79398e0758e629d1303847444dff83aa37fa6b9c0eb1ae53fa60758fe89ed716ac7b54fcb81da3f2a7dfc0e11f7d3e3e0758f8e9f070e347c1501389423ba27bec0851ef939760738e5c9d9f0afc7674feb811a3faa7e2c10b1f893ee601e8fb89cf7039473d4fff859a3cba763c03b1d8d3a8e0728ea28f0b03bc3c24781889a1e023bcc0330ef1086e10d8ffe9fc311047f04fc980763f227b8c5a91dfd1dce02b87728ee303f43b8476181be1d826d6c0471ee117762ee8daca0230694291500f8a4218c41b0500d88ce0b5406d500b86d640261b287e48f5f0dac1b887ae9fcb06947f2500784220942802c30f06793d361158f4c9ec73d8c6e550038596095a800c029003608ea7ffc32704a93ff610882549ff718bc2d14ff98c620d026f9c04b1be53fde1c583bc82bb057474681929feb118416a85df0c113fce32084a10a66134a7f8c051027d171669d8d430ba633a22b3c3a90acd16de2db85c49fdf191c2a6859e9fdb03f418149478b8a2c142e189468b8b17142e0896a9fd701740798d969fd30fb42a0847a9fcf011c1fb8f709d7f03cc75f41398092043c0bc81388473084c11c4fe5893614827f1c559005d3f861c68425080d3e062c78f809ccb03d47324fdf8ab610442f14f8b803e3e2a7eec28705553f6e165825289cb0f8c215803f01ca110c1c584e51f1a1bec37e86b70e360ebc27a847489cb0f8c215803f01ca139427583af1dca11d27ecc4e509d613bc5954fd7810201fc067801f07953dae31a85451ed6192a7e5c1b91f953f560df80b29f7f00ec7df4fd38a1a14e27e8c51b03553f3e314863106893f360ef84c702913f2e14e80989f9306e4070809a9f8f19241a24fc5807606dc0934fc3824e3f0634886a69f7f06e47454fbd8852026a742c03b01c23a127ddc62d09713ee614e809c9f6f15342b64245841609125b7cb6f16e20fa46934b6f87c20f5c5b74fb582d607440fc4f978c863e5a7d9c6ff0dfa1a74343800b02913ec62a6856e9f5f18b431384d89f5b173c2e68fab8a9a15ca3c5c0870f153ea635c82469d0b06e47424fa78826178a7d2c0af08793e8e1c784069f4319040314e8581363a140934f9f807201a47cec3b11f37))) (q (q (ReplayFast.packedGroup 6 0x2bc21d48b586d622d27dcc0e31f713b1e0708ec69eef043c7bb4f8b87323e2a6d4c3971b511b5e02b86d69d6303e47584fb380ae3eca8e2c4af0765470e0e8919aa3830f9401c8068a37f012403d51bd8e9615a28ddc1031be946268c39188a24b03cc05a4f558c5e189c19f4931926244927a0cf5502623d028dcc553046215ba8dbc1cd0392044478f41a3834604a40e551b5862636fa8d9c36b144546c6324815309b127261b589c8a20f00bc0d09106a35f128c1ce513d8c9244f24bac36312e946b66648bb3053633a24dac9b5137d46ae21d9095087940f6322903ca353023c0488360a34f04bc02951a58aa215b28b6c1a322d9468e16482cf0bc925ce1b589729cf700fc73d51a18c5e15b28cfc11702ad3b460148ed0a33b15442b9519b821205228ccc2d30525465e2e98278a32b0e6420c519382b20d0280dc62d0ae524c680d84fd126146461b58a06a2b718c4317915aa20721a41b588549d2b0b5c1294a5d837e07040c946a982163a543548ece94b7118c1e64a59881e10d21a1c3430675035e25481a301ae44cc29240d78a3e148420d81a301ad24c652c8a5b09e6297248dc93106d6246a7cac03500d12dae5b58b671f2a32f2880d1032201463e1b28a78a31b0d048c5c11b0c654626324903ca30f0c448c44b6ba30e2daa8c4c313005d452622c848496570b641294aef95de21d42808af095df13ec279887889f313e457791491655461e133825b16d145a65bb8cfd04c2336a252c649094a0c4c319508b9aea422a48bd16906c60dac48b5169a2d224628c2cdbf0395460e1b58942a3032a5c1b59014a2ff02bc21c50758c620cf254bca9715462b042788ada952f2a5c27b84f315392dae6668f9516d5278e83a836b06c6278a83ad07513f144968928a66a2fb044c08a8632a2f7033c103517986260cf28bbc115039545d60fe80daa2e7403c666826516d545c64b2824316a545b62548520a2d30d94495516586d62502807c26304da2da2011c54f050e179401181a5201e19741af40238a9e0a1c2f285e908c245b420c856d0046136c04986030bfa459405182ad1fda3cdc8b44aaf86d62aba54dc36b153545be4fc8a4f05e224a28b6c54f050e17a404985e5015e408c7af8411055e0b3c11883030196040401781a1039145ae36286aaa2d30fec2e651678cb618ca8b2c60301b524562de8914a2c719142d0499186d626421d2c547074929262d585b51491457613a915ca2c30694292515f8c5212ca8aec4010bb1456e1ce8890933f151c2ea49498b7616f42da8948930b26144cf51598b7a2502840c27521012cfe3838718912f225c2778b3ea2af13a4280888c963713a458d515589e625e2860c6450c663f8e2ab8fe290a7434487584e910a643041b88e55207124261b58371121140e61b5899490a743ac274850109e6214c4bd89791b662112429d0eb0a0240e48a98db306da214a8a9c4e9221d40e687584f320712b4e5698a36a2a30f1c1fc50d98946155c87050d39bfa11d2840d0812179430686890b509e6430486c90d2a18342d427990c0a29f0dac4bc514d89f6138c4454e1b9c361d2287cc0c70e5a14b286ac0ab0399434687c90d08e9b0dac55b4497861218f43a6430d892e0c343ba498586d626124dbc36d136d267e4cf89f6a17b151c2eb483b845220ea4cfc371133d13562a5863b0bde090c2c143c58a6e0f1426a506988c23de42104f6d88fe41a254fcf6d0ba9280e501836b153d3d1e0d28f46885b10142164981930242f44f850cfa1aa433a859d0b313d126061b68980a2970e5c1e8514989fe2bda8a3c4670a71451608d815aa2870bbc1768932a283128c848513f88be107289ec4a30c6544ee6e286fa8c2f11c430b432986520d6a3b4c7430ed144de1779136a27308442d1513785da24e289ac5c90b4144ce22f841aa2631e0c3a98582a13f427c16c825084ef083433186c904ed3f1e0a98fc6a25f124c6bc44cb899618ca786c54d1e193b9e2998ee6a25b39ac2b944f989f22bba88fc4f309ee13ec43c477f8efe192a875d0d921d542d685a911ea25718e431a8a64a253007c055908689f313d427c8b00a24f0c541ad512594de13c452e4a97952e2ada88fc97920730db44f45015a02a281c52084f11445405688f90152071447e50084f71431406e53184f714b52bbe44e887b09e2221a273d11f20362bbc273512391220d6a88fd1252246447a892cb19165613b4578512389c613dc57c5121820636f288fcb0109c22d1a273cb1f09ce2bda88ec1590675446e2768a00a23313f442a49fb88e211cc4fd51178a06280288ad11509fa139c5165115940e444e27489fe92e70db44b951118a9617bc2eb510f92f60db44f5490792320db4483510da216216c2778a26930b26141b689f6a2171404274885885ff0b2407b82fea213170c2d98a48a20f0d741af8091112126d642884eb13694416047809106bd440e28084e909fa21da7a0c0c9040e3d02880d10109de140c57c510190f213b444550ff819e14e2448c315062e00ba43ec891080a21f2729c1c71ca6072a843d087087517761ad85dd0c6543f60938dc703e5378602b8de0a117422c25c50fb891e12ca7dbc5a71f6d43e61b8836b133143de187837f06b943d613a90f3861e0dfc1ad461f8246187a878c04d016143be09884baa1db) (ReplayFast.packedGroup 6 0x41424550e586224394874527586ae06ba6fac2cf1be949ce073817500d1465e16091969f673ecc1dc527187aa3a3a937c221052549b63508703077d49ae025823b0a9a456a934cda30299499e25f91e90a621cb437f5265898e0efa931c1011d314986220838d081140ce3079032a31704648c54d83888a360a92fc3f50b2a3c1c1e6525d80ba03f406d525b83a60ae4341525981120afc343521787263602035c0eb00d5447e078861108f53e467c8807ca18f431c03e4aef88be485a41bc51b16211c7e3a0871e906b07348ef45878b1a161a27cc4f915de447c28184fd110520ce419883509e620da92bc4fb0a022c8a92acad509e62ae25bed25106ce0db44e846658cca2df286bca3909e6286a5b1cb6302da300a4d5d0d713251db63b689aaa4a7125454f525186d60dc41b2898ca49f0e2c784524d83a2130c0a6524b888615041ee847aa48f007c1e651f98112491a7a1c0df1e8545ce026813ea2d310945b385d30e321c1c2044b67884a47e249cc0eb07da11ec7088068914f37f423b483d8866426a2fbc2c10bed20c66ec8fb304cb00441dc425d84be332466d825d16ed097e418826504be2d9a418ccbd04d62da20f7d17322d107a60f4883083d708947ee41e983d207bc0f588a283d324e40f488a69063210441e81ed1061492608e81a8a37f03fc8df50e1895e0f5c43a4af38ac22bca413c919215a24ea40fc36306ca1f0240ec49921c1203606880c9011a024418182ac8fb71f6c27184f3104d1f6e40e84e9103d1e9e40987db0f4e0dac40647a79026170c1b587a68fb71f6c2e187a4953f101454f8510a48f0afc36b4f579eae08d27bfc09301223dfa922c2ad0469204e3f0836b10253fee3158ffa9d2702440478e92a487024c04885e8a48306d40f952118c7e15549084319805a00ac18c52198a9a486224bc495080a125c3ad85d4a47f12cc24e9086a47b103c21d523b8a9e00ac1438317100e3a1c1b08461034e106291cc09101263a1a91bc2871fba0abc07b80b2a46b154c1188572a4673e9484a91c6a4630ea436f522f85463792916d22d1445290e5248a430b5e2912916c3a9142548ae28d8538a1db04240a549b9924228e4114897e92bf43b44af89b8a4531be43934e319c624792243c43301f21154243487386d621ca913c6ef0765091e15b8246a44b19e47e452238df21bba8e0c1dd23352d3e07591c0960b2cc45828b4e964b13dc5924aff95fe2c145794b2589fa2c8a442cb250a02221244fc861045a227a44cc4f309f62262910cb31167a16a459b521f906e23f427a8902965b16bc2da8b2c965f2cbc2d58b34a3bb010c8ee508da2c642341e385ce8eff15542f245dd8a9617bc2d7877e8a330d6428c85dca43b15542fe85e4a43704447e8474f85be1d3a90cc2190b49485e1cc8517084148568be802ea31318cc2d2821d2311484e1418360a42317f42cf518985ae0cbc1285125a31200ba87ec41320213e7631f85fd0b4126b648682f11359386e22184471a312d5e29f81f6818f015407482b5018d269e24c91b092db04240e890fc8da7011c89246bd88520a6c4d346bb8926151c1d48563080a386a332cf9d12da2d5a117c6bb0d7a1994369822ea0eb044408a85209f3b06e45ab4f238c5241d278bc211066a3c5a631c4c323852e3e01c838d08523e745aec0df00d52d6e16a829284d309a46648cfd04b6336a134cb5b04d2097c6664b5b9982098c65e4b599cf2007c03e4b57972606cc5c7496f87ae12bc479496d836e318a4b5c5bd16b225ac4b885a912dd259e791861a8b7b16f44b689690b5e259a4b6c5ab0b6a25b22dec5b30b7a170c5ab4b5996ba2d6c2d88b5896bb16b42dc8b5c8b7f16fc5ad426d84da01ba36ac6b10da920060ba8800a41f00cc04c520d821a0522766cd9d1d99482e0868198a41308841474eb586ae3ad26e6c2b91b992fee0e98bfaa40f0b0c3415205806601a208dc11b02bd21de2618876971b02240438b8ca407111c2288bb89c5b07447168146a4031bdc340515b809615b411d4e77a2b60d6a168c0ef1ced086610c82d104a1401e803804b019a37428ffc0fd05960c0a748c11702b12c3e0248b0e87a311741c983d08e030f7474845f58e0217d22fdc4530bf547f62098524a3f7043c0ad425785b2095a71ec6351c7947e62208476a39718b42908525073644ca4dfc45f08312126318862b09ad1db63b6884d09e621224d5c9af137e13d4428476d8a0213ec4d547558c261db42b1474f8a8e1d3c3aa91cb0ac9411682285d49df710cc77d51f78a663af28fac50f18d947ce2c0857b1a651c8e3a587230ad20c7425851f184fe214a6eec08f0206377271ac0f11c6947be0e081aaa3db086c1e8914b005a0cb412a51eb83be13048cd51e9889e3e328f3c44309863e328f2c449071e0ee28f1c10b039e0662750c3e908523a828f0c53d03aa39728efc1171fa11a3e01a868ea3bb0e2c1eb91db895e0eba764cfc91d921dca8ecc0f908aa10cc059801f08313e5e2a785e48f6f3e5c3db51d78aaa201a84cc1a52131475627487d2a3a70dac3ee47b786c61eda8e8c5df0835473e07381f11bde01a28e6c2251ee13c8e791864a96e32da42c08b70a39742f4112827505553eee7dd8572a393201c14390e29f9700ec7e54f8f88863e3a767c1d91d9d470e0b191c2a38f)) (q (ReplayFast.packedGroup 6 0x18d42ee4415916a155420a48b5915222dc45a88070bfa105620a88ca8f334a4c23088068f2f013c11d4415918e22a445b88b5050e1e643cb8c6511be18bc2a78eef06b6231482392d90bda179c1c08e3d044a3f7465f80f701b6103420a9083246d4b6682388a9116a18d47928e3d03d70b7c0f54c658b62228246fc8b7116a22a4949880708c217b446388cb0f321e5c46f88c518ca18543b5874b1ee208947ee8cbf234603dc06d4c65916a22a416f8fdd044a37e482348df915222dc45a8afb0bfa22dc46588a9116a22841788afb0bda231c82386351e4922ee45d836b11bd301658e8b55169a137c59e4bfb8aba0a142f24bf797ee075c0e881dd18c92fde5fb81cf03b230125fbcbfb17ed4b5e14382aca4bf17247f751d188c24742783c3f524be16540168f07019a094a8b1cd9522c54036048900c9c33021c70c52d58982293279ac44101de3cd4712524986aa492235ecd3b176633a46968cc90b8a1af2942d28500f9485602e804924294b4e25084d6a3e7350c8f98cdaa067111c81952d18986334a967c4c323c944066d18a4c80cf00d4073816f00cd38ae04482b50d0d21ee25e9101160213ac43d4b479f4638ac8f24afb850e3e5a27fd101112a2bec27f8b46a59b02bc84352cb893e04da80dd01b09654b2672a9014a58f468c75552c588e2186a961c0fb1c814b062d9893291c3239c27988e0a57f118420c52bba57615b295ec02b003e04fa956c64925594aee77182330ae94ae61f8856ca56f136c8ca84d8a55b136416bd29505ae287a36ac0ed05ee1b540fc527f81c20272938c6110c163252932c62f248d237e1b988de85870e1c61c42bf85860afc66552618c561362522cadd06d629125adc11902bd0886317862b0c62088480f8b5b0b41497692e89d706d222fa92ec37306ca235254cc36b058927fe54c836b13fd493e0958133005d2d8e0e78b629bdf00e46f7524d889e4992925c0ef24fd49060b5924ca41f03bc92540c78112031a136c0e904d938d62238e3481af00a406b4fa388923e8a1f7c42524c101ae1f7806aa41b04149565205888649c217fc2a305fd431e07e90c6a3d7024c92e4b7d852a2df2180c10506012c3e0bc8b0e9f3b15547ce51e981be48128f1c1791cad2d760198b5c9df7115477d416782ce47aa8c6c4bf23d13fe60d991e29fb3070c7ec4fd5837a42c25c6c08517190c4e189918c81af006c06b46a983b21aa26b9c1751ae537fe07a8fd49b7301446dc4b6381c24902526c1d72419123612a825306420acc36b42d38532483a135c05f0122084c0878051005e0b4c246829106a6395c5b1815880d700dc135806a947b146c3ac42d585aa177c1484a2982d637fa1ecc3d9249d287e3148ff8858b293451e82c509e6287a162c2c514514ad62998ff321363b8242ec2df08d2186a162ca3d09d6217426f8a1f21de1e72124c2c504914ace79e835a83cf079c6b852b1849a088a957d04f06b9414632190f7061e0dfc8284f259e4a192a833c645078e419a514ce5514514ab622d848a845f096c105829d01c600f411752ab9da23fc226ac5b109a9491e19f834105ae491a0b4cc83182605a45b452a999960d4466752a78a8a158a8a7c2251bf1261e4c384f3132613cc8a74987930e0dac4d550138a66404a4d6c9ad13254a9601f83af2402026a951c1d103e522b60b882d0915705c473642578b22095a344c689115a0d8c455468986da1a2278ec44d1e3931265c18c48a5430e5c1e5529f819a07fa94ec5050e4e1cac37c86af0772030c05f81f2a537113c29e84bf077248a428252998df619b41dc80bf00d13e6e135856100da3e6c1d951e1889614f42964def87d247846f792729b8f05c41688dc71cd94a5e085868e9e43112c79041c7839201340e351b580a2013c0e55065822a419284bc2872476008c84b514d8ada3a742a89086a16304440d54fd981ea3d4602680b29c0715749484e01809601fa65fc287055d2e9e23886128c471d2c36d86230ac92e7e2e18f5105e2380a5cdc5c31ea2380413845638752158a2b8c54d0b9215c25b0c3c71f252c66015801f026d13d67ec84f509f6140458c40618126018416c90b091331154219841c910b22644424b1f8126117c06d489d997e2e9c5cd8297173d13d67ec8b471fb213d458f48819102227444384df11292d7e18791b49107220c5e1817316c1220e0b6816716bd2206440914d110522062798880a52b18a4318833e96c7156c89e47558b5215143aa480190022d8a534ca691519219e27788668e9b1d3450c4a6986ca289a531ca6909c6298a949c2870bd14a4620985e8a51f10d421d80f901614a36055843aa51718bc313833ca51311140f08682a3df04448f7528181da4a0265fccbf19ce0a6c6634cbf853a0a6465f4301859e0c02754c0ef1d513c761c68f1ca50f10347625285819a0942298c53f0a614a0e27484f315650f9601c83e500d538a62118e7281ab03547145247843a094a783c07d1e0e491a940c2bb0d0d49fe22181d102d60f74261927f001a20c293fc16b07ba49fa92ec461059e497293fc1d109863eca728c44307aa394293ec54f0ae5499e29e92668bef11342fb4f3583aa3cd26fac1051be948ae22f922aa4f7177c5ad4ded898237b232cc6590c6549e62cc859d0c65053e0a78da323c949de0ea8d82a1d3) (ReplayFast.packedGroup 6 0xfcc2578c93192249c45e34763829e08441618fdb1e7a2cac0258253019a374411a82ad097608ec7cb816101b21dcc34d876291bf2bbc31985511dc628f40904773809608441618253019a37440b08ffd06423f6c0cd814d0ee612f417a8bdc8ec71c243b183f30912338c6858d1508463c723b1c7630e121abc21a8ebf03620b446878d171a362f7c6728de70ba617dc2578b39166616bc59d42f585863ff41088253019a036474a819b0286379c8f68bc2829f08441618fdb1e7a3ff474a8b2b0096094c0cd81430c8608d415684bb0cbe08ec06c80d1064201741db8a690a721434228855f009603346e8816107a6301426182f5029e0e2c74786fb0dfe1adc34e8c3d029a07745ec414f9a022f6c67081dd021243b40a7869f1a1a1ba428d8ecf18e90bd62618451009603346e8816101a20f4c306860f178a2f245f58ceb1a8e042446f82f505e624d25e4c0d9019a36342448efb08462d1c6ac4bc58986157c1e9805d07163a3c37d86ff0d6e1a7461e814b029a041c0ee92bb07ee2f925dfc4c317822efc6a48d1319da356c0ee80f10112110c4184bc1a1da05340ee8be6977f0e2c34c86a10d6e1c0c61e91e717e90ece6ad8bf51ace010c257838d07651ace6b58cb91aa634842a083870d652e6e076844d11bd2ce66738d1f1a3a34442e983ee94d3192426c8faf0c6213d252cc4c10a7629a2440c441084e11d46fe809c89eb44f489244b789ea2202196d0e919290b0e108804b1ba631220cdc2110b2e066c161926b0422012c02e8ffd04a6054411d80d11dc6456a161c19b0b2e084452c8ffd1d2a0b0c0c38bc28587066c52c8ffd04222cac74a8fdb00960894120806504763a745e18d8f22b618b425b8bc917360cb41618bc1178a0e1c5df432d981a310c1c38c28858701941208225033629641088fdb1ffa012c11d8e9d1d2a2f0c8ad862d096e2cac6c78bc91736086c12980d100ba08d495d81210aa20cb42af80d91e7a2ce43068bc7095e0b0c6034bc7966a415459e4b3987a6308425780431672308c96f838b0df61adc1d94b3987e636a46138a3d0c16309459c4b9b978e2fe46108b9b17812f1e6268b9b178d2fe63068ae125b22b9a5cdcb9b095e2aea5cdcbf917362b9c2f78ae497f325042f7893e973718d45cd8e3e9793313c62f8c0f188a30ac5e48387095e2aec9608ac097873d548ad4a5983363122373c42303623afa19cc4af2535066e9728ffd0c860ce45e1821125ca094c06c80d116563a5479e8ffd1fb63c1c1fb804b00ba08d411d856b182e066c10d8c570a7213648a0905683370364068832100ba0b5c956833f0a720c3c8c3850d1dfa29641ce900724560ab475f81b118022fe460c819b17fa38f45ff419b83b23b3c1a886e70d4a066a60ccc191c7a306a5fccc1517f24a0c1a88a869803401c6168c1d182a2fe43548c011c0e2f0260ed25f1865305e10892e51d2a300e595865e86730844972825301b203445958e951ffa165c025805d06720ccc0a8815304763b8c6014bc384224b9412980d901a22cac74a8ffd0b2e012c02e823b0ad62f0c19c833302a6300e62b85390cbd2f0e2cb92e51ffa012c1088c030476157c12982b306422cac74a8f3d1fb63c1c1fb816107a62f0c60e8c170d6630fc6178c388d6703b43594c2f81da1bd437986b10e3607e423d81d31889307661391591846307c5e08c151842386c07781d3008602241c584af0d06489a60bc0ed070e30fc6228c391dca11ea5e1d2e500960844601823b1656157c7ed8f0707ee0f4c5e18d8f181630045df8c09181e301c0788043071612bc23d8ee507652f0e6198c1d01e22f0c379871b08f630da5e1cc31185e305c5e14c3d895e010c1d94c39978a30ec61c8c1780860e2c8e24c0384224b9412982b31ffa0c845958e951e7a3f6c2cb8f0707ee05841e98e0702f2061c95692671862300c02d8c2d182e31746138c19187e1144076808903a63732616cc2d070e307260bc0ef0886016c9738c1f188a30e460b8c410c1e11ec1c580890e2e1c748b486830d6230f45fb81fb022206c47e852e781de1ace0e981f90d661ba41bc526787a6499c61884bf104a256456192e71805499e9338c3ea5cf075422784bf00b603bc34392770dfa0bc47c68c20a5cb012c5c3526d984e15046004c25982a30ac2e98c2498a3407c15643bb877603940778b7e87774b8c23a871b0e3a1bf435883bb24da311c5c28ec318a1499e0f08c0b18ba314c625845324cd315e31984a98952315a970ce430946415a92fce3d186d401e61f8c1f1c7a311262bc4a7005d25562798954952b29cc573837715293126108926a970f08446e94b839706312462b8b868b2f012c6e880cd1e72084480385910b2e456a803d0071e0e4b82803d007009637440668f390422497a62bc42b18ad4b8e33d86810dfa1c841dd84750a82302292fd25f04754b860258dd1019a3ce4108859922b54b7e6158c2307b2308296ec60b18094b6e0e8816b028d4b662d98940a4db323c63b8ba50a822d8a8fcc4e309e625627f7c2111fde08ea8acc05700b6308a874d24b1a31420e84184c3070e345a841cc3f0986352a56ecadd22b22b9a71ec60f180911ee223860f08f53196228926c91bf07748fc48d1821e0562463c04b04750cae0c0832b200d22de75580d921d122d646888b68bbb)))) (q (q (ReplayFast.packedGroup 6 0x15dc700816101fe033c0648d8900ba067c10d82d718360ad461542d7809602e403e80cd1e72162c10892850c8e0324700805d0666054c31982c39aea139a10dc0b91b120b1c16082bb182a3c5c66f419f818a030419084c3029a1a8438183c1077e0e241c783dd230e315c2108d67058233d205cc04b04220de405c82b31ba63ce20cdc19b1a320b04671419b856a0aec679414798ca053205cc3790422012c05c8dd31d2903460ef84c724d2493205cc3790422012c05c8dd31e7902e61bc804b0422374c2cb83791e0e066c0cf81df07ee051c0c381611c0e0f4c108804b00ba3f6c7fe825316560c8406887630172111416184c70dce053407880ef0d42086c64642c3858603c41a842c3888a077c02b8741190217dc6338c710c1e02246c140b982c234fc67d8d3108a6077c26386e7029a02e4350869b0e0612320cfc3791e0e0fdc0a38597030e0584703819b07a608440cf8423065a0b0c7ed8ffd1e7a094c74a82d7073a33ec0768c968ec71d8c0e09244873b0e74698845109861b9e418800d1f650e760e881dd193d0b5e0c3814305ae0344703877303a207745fb839d1942044428d86e68ee7061c703877301e203bc6444773888e061c7038143255a0364068832102c2012c3a08773026208d415681c11c7a17da3b9c161088e0c843a080570096017475f8763171a17dc34186d70c1e1c5c08387730a723bf47f8477398d2483c63f476382221b9c0178efd25791d060438de08e3f024c319839924291ba628b845f23290cb61bc804b0422374c19646b39aaa10ac5dd469f995610ac5cc432d86f23c1c1fb81470b2e061c703819b028608447ed8ffd1e7a094c74a8b2b01a20b5c1968d3e833f0de41fb81470b2e061c108804b033e1acc34f8b87165634fa359c379009608446e98ffc8d3f067c34f83791e0e051c2cb81871c0e066c0a1804b04222e1c79e82531d2a2cac06882d7065b0cb4190818702c20e7435981110dce146c65b924b1ac91b9e5af835b1b7d1ace078814317ee1acc37384431a691b9e02b86d70d0e043434d8c81248231aa359c089010e31ca1cec18702863d541ce864324291aa62f18c508d3f0de402582111ba63cea0cfc379009608446e9819e8bf3023c62b90b08767111c02b808703ae043481986d706a303bc647419f8422066c0a1859706f23ff474a8147030e3d547038fdb1e0e094c95682d701b203441908f3d0bda0fdc0b083d30c86197c90a8539073a143428d83b302862fdc67d8c79010e04346ea86990d421a6c3528703033e123467783511a95123602b845109863a3c9408ca687673a540a18bf71e7a015c22383b30bee021c0868dd5091a1a840778703191e479c64645f798ee492c63043b3a06602240438c6e86f3051c2cb81870336050c1088c491ffa3a545e142f58a7e3cd210dc7032319052e23d871f0295053e22883be8297111c15d860f0bf1051e1618ffd0096084412980cd1ba208ec2af8161056603441908b2b1d2a3cf47ed819b02860f4c11a84bb055a052c0a7821b05ea379c1f98bc31b1e051c3598be10c222fd217ac19b0422012c1618fdb1ffa3a54595825301a2033425d814b029e3cf46e88235055a08ec2af816105660c841e9814717da2fc45df84691df62f142248bf2828f077408481470d321a7c35b8dc50dd20de417a8d13070e34bc6c78caa85eb12bc0218e6d0dce0ed210dc19b0422012c1618ffd04a6034425d814300ba086c5348c048437066c108804b05863f6c7fe8e951656094c06880cd0976052c0a781dd1ba2050c32182351e7a43cc32f823b1f2e157c0b082b306420f4c02e8de707e60bd45e191a1257612f429984c91b1e237c0908bc10d6606b434c869b178e06c435b86af07660b4465584af17a9053e0a1804b00ba2f9c6848d49095e053c6028bc714d2379c6a9414f8286012c02e814f14d2353c261894d05e22aca0a7cde707e6354c3088d5082970b0c1088e950976094c0668fdb029e17dc0a58d031a022f646f383f3095e341c682860b178d052e2fb814f05863ff41088e950976012c12980d10336050c02e814b17860fdc7838d4b14d238f20a5c5f7029e08441618fdb1e7a3ff474a8b2b0096094c0668dd10336050c3218235055a12ec32f823b1f2e058406c80d100ba363c10d88df029614e417a8c0518ae18342b58d4c82970c840a1805d097a29a41e183f3005e10d40838ebf029606c434c869b1b8a1abc35481d105a2351c4558be48d53326c7368bd08bef053c10882c31fb63cf47fe8e951656012c12980cd1ba2066c0a18643046a0ab425d865f04763e5c0b082b301b20344190805d03ba1d8c3548d8f0436237c3b98de707e60bd495d8435097a041c75f8f7303621a6434f8dc50dd21d041bc838715de2ccc045844d0bee12340788c86966732947368bd295df18343078cb48ee70c840a18a690a72301462b860d0ad63b8c6788d5f195e041c5cd46a98ec6053c10882c31fb63cf47fe8e950096094c0668dd10336050c11a82ad09760344190805d178606341fb8f07040a29a40d881bf180a183c63e8bef0d5233ba3b1c19b03ba053c10882c31fb63ff474a81430ec62f0c7838cf68ec7053c1618ffd04223a5459584bb0c86197c79e804b04a6033411d8f9701a23f6c0cd814300ba363c10d88df0ec6323c6468bcd1bce) (q (ReplayFast.packedGroup 6 0xd4603187c706a23e8419a84ef0f990d468e98062866b0dac031432f8a8a44c2031c80f00c647543fd4063901e19043e9806309e61fd2196c555065717f482c42d7851a0d82161c2871dde0d7c3178655100d0aa631983592411088602e805f031d087679e9004843713543b486148313154c108856e830f012403e414b92be26e2071c08f01b503168ff814b049e0c846d680c50b3602e47838fb100ba061c19a818901f6381c03e801901a2036c21f845708c6350c67e8bb317c630d40718d410576021408481df1bd9067e48784ed121506260a5824d0b3216740c4814b030e0cd4062818c81c7038c5d880f11741038e07180e519f5061e6d680b9030e067c1e580cf00fa01240e682b11151067e0c3859d0b3203140a5824d02a606240c6419b976606e464c418980924854064807c830f052c127805d01f601f400c81870792036a0c3c0b91e0e3ec406280d1029605f42ce833f061e166c2cc8dad1b3636040c38ec50441061e21b82a90bd61af20a5d0c7029636b478380b904323ec406283cb01a222741548187250a012467e8be31a5a3bc425789ac830f3c1c05c8fb1018a052c1e580d10b36431c6d68219055216642ce801d043a01f425080ff1e32179421b86bc829703640678f90828f0d944c740c59b5a06240c381cd018a22a2068c0d11292251c58185c712d103460688b070b7e25c2068c5b7128e16e44a540c59b5a02e48ff82b08173012c10880b900fa033479c80c51e0e49aa062c0b9009601f406280cd1e72164462440c58422012c05c928500fa033479c85771c02058407f80dd019e03246c492c31b5a01747f780c505ae29a40a3819f07ba034410d819b1842301c2a0814a83370f74728819b0dfa2e045bf871b0a8211ea10dcb8b0336313a068c44307ba0c8492584c301a20efc37e871b043611d4161869e8437086c5cb819b19510b0e23d8475191a10ac5c8419f819229a42bb81610642033c0cf8c0b194e0f5c068821b1965067e0648a6902c20c8406e80cf0586086c0cf84bf089e2be441283d71bb6312a161c3210a7a086c0cfcc5b1ad22ef42618451010a376a0a3c05d0096084405c928500fa03240668f391fde0b5c53480ff019e4b0c0a38cad033e14f46b0821b8a723bf4273419f809602e403e80ff028e358c9618cad1b12345c02e80cd1e7238040648211250a3fbc16b8c5314d2162c0b0832101ba033c10d8453089a35846ae819f1a9614e41c3851b1c5a043463e421b80ba012c05c807d019a3ce47008211250a3fbc16b80ff028e314c9618cad03a236b45dc808500ae03142c5864702c20c8406e8d891bb61a0c36b87410d56042463e81f31f6a2fbc0d89083065e17e20a3c04b017201f40668f3904224a147f782d71b5a3624062832101fe03749618147170a2e545dd8ba5176e015c0e8854124060f8c23d871b0e2e1a6c341800b25b5051e02580b900fa033479c8e0104224a147f782d71b120314961821b188e0f8c2158c0918aa051c04285410586183c40c9032858705846118d0b02f210ac7df8bdc828f086c05c8d89028e074c161860f18463c5c6814147809602e403e80cd1e7201740648211250a3fbc2c586472586302419981468587086c02580b91b5a01f407f81d30586311c78b8d4485870f8c215843d15d5086e042804b017208449428e011b1201f40668f390c8e01747f7858b018a058419080dd2586015c0a1821b1962323c65184470c1e0f8c215803f08ee385c1d9871903ba319c33c8c9d0136375c19781b10bf2063210dc04b017236b410892851c0201f406281610642037410d82c317e2061c69a42c3817236b4025807d01ba084494283211c0205840628d89043615040e88057010a111c34186770e2e0b0c5f48bdd07c611ea161c0b91c02061c6f982951d6e349a10dc1d1010a042476486d7088e1aca0cdce5103361bec2af86791c8a0a5475b419b885600fc1ea838b1ca2488c1d8414d95420dac50240c581723624062819b009601f40668f3900ba032410892851fde162c6f9864701fe033c6d6821b028629a40a6901f0d52067c0a39187082e14e416182c70576340a161cd6314b2359210dc0b91b120314025807d019a3ce402e80c904224a147f7858b1be6191c6d6814d0d52067c0a3833318aa0b1c61d419f8422012c05c928500fa033479c86472586380478b8dd7065e1c7c0c6414d81920c3c0a3c63309ea0b0a062cdf3009602e403e80cd1e72380410892850aee03fc0cf8147018a03040b08321098605343508703077e3e341ee8d5a828f067c02580b900fa033479c8e0104224a14060857702c20c8407f8d890576130c0a383dd07ae343a0cfc21b05760b1c02580b900fa033479c8e01019208449428fef033e0a54062858b0c8e15dc0b080ff1b124b0c6d6832b183e309c9368dd7065e0f740c692150e3e0e243548b8306ae0eea195c2bb058e030405c8e0102c2012c03e80ff1b124b0c6d68f1702f22e8c6828c8b17b2150401d81b91d11086e05c8d89043630ac1958cfe84370a5406282b904363c5c1958d248437012c05c807d019a3ce470080c904224a147f7858b0c8e15dc07f80dd258636b462e8b8b188a0f746eb832f031a485438f838918b22e0c9718ec3189d067e02580b900fa033479c877f009602e403e80cd1e72162c10892850c8e) (ReplayFast.packedGroup 6 0x2ef65dd886f09d23954436430b86120c2a5ddc50109f62adc28084ef1caa2b0a5dcc64b0efa151c87d87749313014411c497392e626244e1490ba07a242a5dbc2eb13652ec6176899486f3017c1bc859c92c717244b14baf855e41fc1584ba9826a04b444e48c986d623225d2d0ad104e08a44bb4ba393d6138c4f4485d90ba017a459c36f06d622ca239c47313492746552840515690c2e18589d0974340dc4f84b9b844a24224b6c0ef12d92e664f58b9786e6238a2dfc5dd0b7e018a56ec0df15b92e5642988a88b3f19142cf447b81e211ea169c0df05a514c622285308e0303bc380499d81de267206bc02b01ad2d6e1988b5a8a330d5c28c422f856e08ba5c8c44122d12d5e0158f8a806f00dc7cd4b29857640ca418d10510612b7601f8ea0950b07548f04a8182e64a5a531c0ed24b5286e0ea8ea88a630754298470188861c024cec1d516ad1a3e0b9868e90f7441443d498986e22622484c59d22ba471a47fcd2d1a660f5469e48f591fe13cc27488f4920f007c59447b787021eda1b3c909120d051e0a3897906ce27520a3c371028d260e56e899d1305235e8318a1a912f225c46b836f150127864f08a8513ed27861b189e093b72b541b58a3891d3276c540836513e1225e1b1836911d10c168ab8896854f0a9c18244b582b647ec24f84b494c3298c27984e914c127164e584f3138928ae279903a90bf28ac277885e971b28fc5c5c4f314412e1e8258373214d258e1e391b90a9a427c4b14b858326043c0c84af995f242fc47445a1a2be16825c1c05109752df605180da93bb27744f94a8386ca2a0a5b0c5ab1119253e85b894e939b18e44e64b51a1360ff2536d05f1439299653684f314c925d69288b7d12ea25da59cc52720cd2cd6028802e951b13ec47b486790ce2a3236bd1390dad258e3228b60878336c41e0496192d23bc24aacf971d0e180420c42cb9e7a0b2a303cb391f2516be30385ae927b013c02881cc8b5f24f42d74953805e227489e45afa21216ba49ec36b127a170c2d98ae0924f44a411a4925a2ca249a2d7c9250b5e249a4a0c94112aa16bc4a9495592aa258a4a0c5c30b662d442798b34927b25042d7893c92a7254c4b042cb8596094a5c0c0cd01b212225bfcb1d0b8625368fc894c8c0f3edc3034b6d913a15b2165c2cb05552d169418ac309c62ada47fc8ff11ed276e1b1836b13b52ce605c83fc95bb0dac4c1498d861e4acc7e3495389e6254a344c68915ba0da41ba898c908722142d985ab24ae210a599c49b0c652c8e1ff804909751fee3fd84ba96370cf40c08344929f2c6c591494d929a13a44a74b2b86fa036a20fc41f165302b48434b1f896612744b484ba8f2f127425946b3861e1aca156c2ab0f2e0ab256ec36f0d11167e31684c90b3d291622b92a08c0f181c44dc5b5148a2b72449c893168a13bc44d48938a0213a44494b03a55e0d12359c6b306b929161b589228ff704d43fd493b861e43dc1bf8e910689181e49d8a448c0b181c30280da9277170c491836b12752be61b7837313e12bbe087834086270c4c8c949a7878e269a575c7f50c652ace251890a92db058c4b64aa3815e07222fbc5f71d891cd624a87348e8b1d243a290bc8eef1ddc34f49478c7e251c3194aa18bfa3f7c1e59210953b2db47a18ba8940f03341024869819e07fa29bc53701b5215642a8869084e10945d548699a5210ac5d74855976234dc2148d2a8eef460442a8db30eee460442a8db323220dac550485590aa2a8c4348501153921561b5885490bb21747d24855940e21542808a009543444c5004a69815e461252cc2850bd10b6616c865e940b0aac75282ae802f005c7c249f5802e4032071c01701c526e600b8a68935b005c62b44a9802e12a227ac01709e9263e00b92e092e3005c6dc4969802e493a4afc017163d252600b9064928f005c7f1490b802e430246fc0171bbd237600b8df49173005c711489d802e3b8a448c017207d220e00b908890f7005c8914831802e39da412c0172375206600b9106901f005c8ba47fb802e422a3fac017230d1f7600b8f6c8fa7005c44847cd802e3cba3e3c0171e351ede00b8f268f1f005c7ff4773802e3b4a3b4c0171c711d8e00b8d968e9f005c71d4741802e392206dc01701b500be00b802e8e3f005c6ba46d7802e2ca235ec1a521ed1aee29386ba8d673a4419f46a988ee201a34fc5f911ba0dcc4f245f986d60dbc45c45f79b3616922f5c017015e3c047d291c71bba072a2dfc27505be3d7a2dbc6210ac5167605782ae8b3719a43a786148b3311c469b4597850e438c9494591a13245822c5c58b06ae47f22c5c4130cba179a2b7ceeb21fa18b420992911d6a148a27fc4770c65123618b813688ef005c72c43c98bfa475a1e0c87b09fd0efe29984d687770a0c05783bb073210ea1ddc017220e00bc1ab91768767005c046908922e504ee09b813b022a12ca1cec35703590de608089f486a304147134335a3160562110c38b075d07ee318926083eb07ec05d81f4827b0bc482440cb88860ee2031c5af0195005e19a80630f6e005a065c6350bde3c9200bc347002d017e05782b080bb02ec03440219b92293200bc063002e1e3c02e806300421f1a02ec0cb00be0174110819102620812010c3350fba13cc3e9401786a2017c02e801702c20084256813d1105))) (q (q (ReplayFast.packedGroup 6 0xdfc10e90f2909b22f453689f724fa1ef4879827509e6138c58e884d0bba2d02536c8a913ee29b4419836f075529b60a985730c5e154c6ca82cb0cae3f1a535c37f1319299e2f186e90cbd29963168ba909712956141919d1031294e316926494a3006c09a918486230c449584a21a2f24472029c053005d132e32484cb1de926c632c8db32232216a195c54f13620caa432c36510c927ee2b98ba91f75224623789fb1401196644884fd222512a62098fa725220a1401784a90a4a3bac08e86588dab0ae41c386d493ef49f40224891a236289a322c645112126d679e824b849628124d8c58f09b63bb2194cf3d06511476755851d22fd26b63ee843c92cb22744d642238c66088c38f495d909626d23a2c4cf07f517de2aa85f685bb0e0414582dc8c071d147a946018c06180406d42a7809e0a9a4abc5ef080a4112419c8330a022a32433c5ef080a11c4822477f8bfa08643bf486590ca219a446c5c9111924064808a66929b42845984903882647f4291862d0ca63e9a480c90114d5219628084e910c916de77b85b6909b2d0c593418984aa095c0c4484b909a1404274884a909b213427789b09203137c53748f1929a25944ae84df12ad236e48188fd09be24021b4c8db11e20da454349cb894242424e3cf79087526be5a58b3709be2d4a04bc9af1612025c47e49c58c4e19342f148db86de0d8c46d49c38bca179c2ad8418934348dc0268cbe92673d2c4994491892210d2451c6350c722992410c82111462682499c4771665228e41088a29257423c21d48cb8b52166a458caff164a2c12451c36f116120be5978b3c905335b4451482186ea436a3edc7db104220bc26f8828918b10442f44397872e1362459c555207a2acc01748a3960e2bb42388b008afb366c7968eec84af086412b8f9687bf0f7c5b4416d82da304a2bdc8a30af615f469a48a399a615e466e48a19a7a34b42158bb287bf334c1ef8cd6911b366c2c78eec90d717942f3809308ed1f1606f80e717250a6e65e8b9d0536332a3cac0e703f11b5e31686290dad1d4e2368b168e47024c21b43419d2a0d022fcd0c50c9516de7dd8bcb1f0e421c0278017246a158e05880cf01f2108421a45038a0613b444643bf95560ea455b43ab90d6140427d8ab6808b01141d588b3075601141df836b13890efe1d58bbb1b6601141b589c709d2272a1d5c0451776270c81a8a5509e629446d984e914a50c2e2508641077d011618580450f390c2e185804515310e862db8722861701145dd830b008a2b142748ad8861b3eec91a8233002d0c2e6d9906f157901165ca804506160c3413bc3ab04ed0116186804506160e8472a85628b7f275427989d88ac70dac2fc90610b7e13cc2b18a3a8bf328842df8a1d0ac72e2480a43a18ac60e841d5830c8ac70e8413b830a87430114185830d0b5e2eec31c836b074236cc86b44d59b5a2da21d5c4f311850e86325877d047e1d2c2ec430d972a0c2c2d783ab1caa0c3431c864b0f061d4c26a83a1117913565c488a2861b18e42d7864b0bf216bc18580450756158c72a84d506191dd684991c68bf31e0c3a9830b07563954773892b152d158e72a8abf0b7e2aec26acb89152d0eae185856317760c2c02285af0c72192c3be823f0e960eac26a85d98a8e2e6c7a944d589e62b52186c6390c961dec18685bf09e62b5a1d5cdb312662ae21d0c4f70d3d0c3655f89f715a22efc5704045808a22a44298045808a0a5418586390b5e22ec2ec836f06d60d8c461864b09fa13cc3c185f9117a1d4c18688c512c62e1c45084d511950c3631c864b0efa08fc3a587950a8e35ec7a98efd07560e8418645d9808a0c2c2b1c8e709e609de72a88bc808b18e45dd830b1b6616bc2b1864b0efa08fc399829506d60d8c80a8277008a2e8c4b18a6d0a961f1427989d9145e124c202912f0eea43242ec47c5942e10147b08b8c84ef28242798a0e808b18e4325877d0e960114279923113b501161b1836b0c72192c3be823f0f8a235c4ea85471af635f402283a11dce09dc50b456397760c2c6d98a970c7216bc2b1864b1746258c3bd8bc709e627bc5658ad6978f1df411f8db313a22aec7b08abe8ac718e492a864b0a8e1df43a5893309e6158c555493393d240bc499430d918209de202830d04ed2efe2a5849321852b2e2a590c309262b2a53bc36514ed2ef683889ec974747dc84d8ff29257258c4f08ba306ca2a0c26a892a945701d402942779dba267c76d82c104ed0c2e5df830b177628548778bbc942b28ac50a84e914312f0e09891a9178625a25dfc36b06152ef61b788bf918613a445f430b977a0c2c45e84e31731228e451837317472efc4fb430b86162ef45dd85af17452ee65e59235163d2e8e25d84b3024604cc31686390c961df436d88a90ae60894118906b0f82220a248c3d107f50c2e1858bbd0b5e2e8431c864b0efa151c31c849117450c2e5dd8bbd0b5e12ec454863902662e845dc830906163bf425987c117861c7a477c7dd0869228e45188ef09aa23aa248c30906e61dd445e849111c52f1618e8f5297870c541418bc1a1620d825dfc91909aa27ca5decb4521de2eea461c36f1185239e85488e697772eec5df8bbd06d6215e42b84f310b52efe5dd8bbf0a0213ec1b58a18977f2eec5dece5506d644325ddcbbb177a21ae43584f310dd) (ReplayFast.packedGroup 6 0x7f602f82c9004e2a8c7808111030a068c0d2851d24dd06163138573004e3c045518111011e02bc12d923d1b7e009c7808aa30222023c12d91a5030a189c811862b0c5209fc5a089470b99061631580271e022a8c088808f015e16747af825b1f4a48f47558aef1b7d009e0138185037a068c08a91fd0a9e45f4094917b1b3e04b47d28e9d13520fc47b184b683472b142a790232472096c449802e830b009c0118ae3015e072c0139239061a153c811802309524614788811f0c66424432689c51eca103440784b6804f3e945a18bcb004e0de4057825b03464b32013c469168607f40b080af0362108c14a8027234a154491e85a7238e15cc58888df08aa363441c83d31712061413f8f5f21e6389c7598347008a2acc16c8b710ef22eb42c08b9c85b32de43bc8bb4830b0e642008b11005605848c28177030a369c16c86430ca2011454e8ab3152a2bb40228ae514e20ddc54942d99ef20c641c182d906752d0e890820696831f747d24905920a0dcc5234b3f9a7a3ca469d888117652cf628d89be966f19f41b88ec6965f116406d4a4b9496291a422c49510890cbe31a832f21452c9e0448e9a963b06d45d94a618b5e186a4f8c9b12029266e87b86bd0342236c47ad27d2251236e44e8572904f011487a85dc84b708cc118802e848f23d446d406f81ce01ba122c2b704b60912117c20b045e096c123422794c2209c4f88227133524fe162836b045624fa58cd0691c5d248e118892312d20c32465c5ef11952c5e1f5854f15f60a1c811860710f61f4c7778d7722cd16162d685450b092b1e4278b3f1fc1256e2158d851ca121c62c78f2c907f0644400883e909f11042128786889f0d5478842658d2e1be4263844f04ca3f32423c03900d22d3c0738c8485d721c442382f105d6213a438c2ed05d621c2487c89f121e24d4177895a913f227c5d88ac6960f2ebc75382aa960b036470e4aef859a0d6a4d4d17b2099227e1788bb688e72c6409b87f515dd11b6239846d08de26f2239c4731351214644f8850862718a41894b01a46a2bfe49584b286230a0c1884aed8bde152c8224ae3805602bc91e8a6895c31dcc1584ad99e7a3a541ad4ad58c5a1544546c6490fea2a340174a9f84663eb2495c62d20461c7a21bcdad086d21162948a9e8edf25ac2e58cc681a30bf406885cf198d167e2d3896b0b3e0342248cde509210cfe8c9876f02b20cfa41cc92b090508b6116883904562112565cb191f0d0c4e316863106252b1620891c68ff71e5c3fd4a4b949e16a45254ab7a19a2902559cae306d6292a54bd1b315812a1e573836b149d228e5209017144520a632188a28ea720a45aa8753160d20ee187837f1dbd08b6116883a936326c4280911695071f741fd46b38c861aca530c55f174922e643585e908c222e252ad223044129466d68e4101fe10f22cfc153078e390c82992950cba167a4efc283224d27760548a509247181c20882a508751f2e3ea84f30f95228e1bf9004913712cc96584ba8b87248c1b885c291270a142ce461f8abe226c30f476d882200ba30fc045082a228c3b68931044a187c1d5c3ab06d6215a30fce550976443430f8892926302bc2ce805f05023aac21e484b950627723b6c76d11463954425476d8eda228e20a90ef008a228c325877d0e96105449880af0b7e32fc96b82250aca150c9638fa4926310548778a18914718e44518a610b2e24c22dfc9df09e641dc83c85be93bf409c4ef85be94a72d141b58a149433434427990b49207069448149fb890236f24f9c40d08b610d227fc71f09fd270609790d48edb1db41b8885790ae13ec2808a18922700b481648eb8c024722464c8c91031239e90e82191f391056022841511521ef41e485e7229e2e1a2f3c287197e02b40538607011a1f4c43d87b70c0210342f348c9851a21ea45fc28d1781165e2aa85fd243a0f1c10c905888271bb471243eb88264a4c2cb862d07d5105645f836b117e01141b78414917f22fc1b98045117e09dc1128df9215e1ef41e489f2917f09dc11280451bf223ac45483c90f7909de13b8151119205445d0827791ce0dac1b788bf04ee239e4898b9909d2239a489c7bd1152270447384f3117a126448990f709fa1a7c95a8a87209e390a258c3a90961270645d804511521ef41438913117a0ea47b5921d170d212e42583712219231677e8a2e8bef17b42fb4559804648ca188c5590621181e2ad88c487830f0427345c98b92181a20fc01f083d0ece02683b2934303bc93b458b871a2e422b7c64312750eee04883ba87d7162c2b7403787d600da48ac4991ec5244e91b89a10036007c77b87990c5e06ac7774799a5261e6420c43a18e960e822e1c5c30b6a24522e1c9130b8627021d0c3a9074126d6114822b22a91ace1bf86b2909b43bc45441519f5605420aac30f12e9054642689fb109a2e547d689f714aa49f42b98f45059618bc313855302a212dc1a68a53067a05548cc889d01520aba0a8c5730aa618bc93e8f450c8626d444e8151068a0e0c8cc82af0556028c1814a55909a2e547d689f71d260dfc8798a55136a0d3410e49fb9e8227ea546c155248d28ae05491a6936b02a40978a2a859726d4165488181ca2202544c36313cd21363de89f7109a3bf4543c37f061e190c581832920a1294e1a68a5294db0d94544421d8c86)) (q (ReplayFast.packedGroup 6 0x19c66a839300d62e7407980f716d2333415d82b509f23374665871b23a219bc053c0a705aa33445b583e480d73364004806719aa026466b8445018219ec340866f0e4213e4666810101fa01ac5b440c199b200240338cd5072603240608b6901fa03ec6668c8305760ad466e8ccb23a2177c2118b111f723f2465e8bd720ea084c59a40c180ce335404c8cd7088a09b46668101018109b61c984a905760ad427c8cdd19961c6c8e8866f08462d7417087608183019c66a80c10132335c22284a901ba01ac33586750e761c8423a842309b61434297426b836a31b2035cc83006612a493940678132335c22284a90b121c6c38c866f0de61c1c33c8067199a03dc08080fd173a320c5b4803324e5019e04c8cd705720aec15a8ccf1996019c5ce8cd11fc239ec286850f03620e74636406799960b7c254809919ae03cc07a8b691906178466d81ef04da01ac033816102d232f45eb82a504d51786254809919ae169c6688039084a0f941c683ef0762099c30145898952026466b80dd08ea16062128cd08013026466b8cd9088a00245ce80f301ee03d45b48ccd0b0213e466a884f19a116065b48c830132335c25480dd02ea156227cc4a90132335c06e8475084613e22acc0550e361c5c3378a1b000601a227cc4db0952026466b847b223e337466d858f0bb6272c1e840098132335c66c84450952037404280091826015c0ef86830d161c5c37584750846109c66a84db0a1a13042964009810a026466b8cd9088a12a406e80cf019a03240048c8301f6498c5b48055006601cc66a839309f238649448c6d199e15640f48e628ab3045c5b48033199a12a404c8cd701ba03245b5855923d219b433c835183d20d422acc11702c2467c7488649099a25c40b98bd680e72da40198055199a021404c8cd7088a12a406e80cd084e220423a8e63052a0a6438b8b6b199638649448f2b18da0d5c6674009810a026466b8cd9088a12a40668073097a13e43768a1b00aa00040048b6901fa33342ac8cd5084e22042048295053a0a642e88cbd0522332a2acc05516d2366c1fa8cdb0b5e20b227cc4a90132335c06e84d18e2e09a623a81e988563342039ccd903aa021404c8cd7088a12a406e80730d0643e438b850d08ea108c21381e880e712a404c80c900aa2da407e881707ea01dc03987910f52208c0b8826922a20f0c26884cd17ae367454691e28953026466b845387c6334217bc05718250b4e5eb851d19a907a626d8cd481f306e46e791c28133037407c80ff173a2da4019845301320794034409981fe2da404c81e587d2334204cc1e519ba040c641809903aa074c25441058cba333a04cc6710d6219b433c866b0d46114c07f8b690206320c07c8b9d020a333406e80cd01322f5c0dc8fcb1d8e07c41698cbd052a0e1c6658f2b0426333c1a78f031cb631b204cc66d0cf219ac37c81e519ba03fc5b480f9173a00cc0818c83020a333406e82f703d2334c668918d19b2147404c8e4d05a60a5427c451d836206d490d8c6c89f332f4264c2d5199507a60f28cdd01fe040c082839303d2366c7c081ef099107a61c9866d0cf219ac36281e519ba03fc5b48103190603e45ce8105199a0fc424081ef16a247442e88ccb056a0b4c14c81b1036a09ec0f48c6d069e2e140d442f78cda19e407f8b6901f22e740828ccd19aa13e466982f707e207bc66884291d862e3c7dc82950532157c65e898919950bde66a84f905ee334a27cc66b0df2079466e80ff16d2015407c8b9d010a040c6418105199a11248f28a63097e12a6667865d19b10bde66a866d0cf203e45ce8105199a12a466882f7029912a607f810309521326641883f128a133c29e8cd8895327fc4a284e91295114e07f8b69020605d464142f785da3b0a0f2ccd1020a333415d80ff16d2015407c8b9d006602140818c8301ba0fa4939866b03ca336422981d50d05079606e810501fe03e45ce8103190633445b4803307d249cc0f286710d6219b433c866f02ea015466680cf019a0bdc63681b5039e2b74169809b013207c45408f7d19aa332c2118295070e2f5c22886e91e560a44667805119a60d4c2f0823907264ae43c4856c85ef19b433c866b19a2041466682bb01fe2da402a80f9173a00cc04281031906037417b8a630d06333c0e88c13022e0d442148cd50a36477c0d781b105a60de61ab8cca86a3027404d829903623cc466542f781ba041407f80f9173a040c6418cd103ca19b433c80cf019211442268cd319aa0e4c7ba88370a36108c2408fc921fe3be46d28bd709923e742c4917d12e1079633986670cda19e43378ccd05762da402a8b6b197a3f2c7dc8e4d053a2f5c21481b1036a0bdc66a8c6d03ca04447be8fd108a6336218cc8d117ad0b666418b6902d205bc72b8bd685931c5c35580e90a8207e41788fe883fb404c0fe88848587257c3b4917e83fb404c81584f8834706941614185846208cc4b2412190d24a7c0718e990241009e0138f01154604440d1808f015e06c421182950abe06140fe859d1ebe08cc12d889d1f4a2c141c491a5247a3aac1a888dd1b7e36348e38f190b4a156486f8f1f008a058445b83d3068e2acc16c8b710f8a3e7c3bc8baa83fb06140138f011546044404780af03fa096c91e91c71ef20d6478841fd804e3c0455181110346023c0fe912911b5) (ReplayFast.packedGroup 6 0x37407e80f3199a2e7401f842b1cf6019c33e867f0d021ac433387211c6a337432e8ccf070e0ae40fb81f105f20584235833505ee35c211ecccd1906387c66741fb83a607446678b5b182505b60dc826680e7334406480cf019a1f346668773173a03ec5b480090c5618c4254809919ae0374215807318da05b47518f43036e0a5414e8bd7197a044c0288971047a0e242af8f9e82db03ec0a0cb6900060024317862b02c20cd40b64073819a033c3b98b9d0132335c21580c90f9a333407d8b69001212a403380731e8503e6286814080e701cc0b64067801218bc3158631019a0a5414c826a8007002404c8cd7097a3344001806716d22d3c33586710cea1be434b86ed0d621c849028cd3099e304c1348a4d199e31b48e081dd023a2f5c07c8c8302d73f54286851b02833f8466a40f98a82397442781b11fa23352033c00319a212f4254809919ae037407e80f301f6019c6668b9d1906334c042842b099e304c2a0805703a203e45948bd719ba01240a0867b0cfa1a6c39586b1149a14149518c6d095a06c480e4141801218ac04c8cd71cf63adc0d881b5052a0a646368ccb0a320502001c00301f6320c0338cd3099e05ac609406799a203cc5ce803f0132335c21584bd240a1bec383867900cd000e0b08cd10012026466b8b6904da334c22181fb0232055c19884e5199e000c5ce41fb96d209b40fd800884db133c0b6426b8552332a134c4bd001229347898c6c80e705840b9919f17ae0c3c75c40038952026466b80dd01e603dc07a8b69199a320c1c381d31ae604140018072820b15040ba8e2124e500260048cd080e705d402a81d314c60b22004c07316d209a45ce80f5190605d404c8cd70a8203dc66680090952003442386710cea1ac4390847b109e337466a84f901861e541c3810484d301cc5b480090132335c668826902c205b40b984e517ae334c26788d084d3334406080c9019e03341348c830f9a33340398b690952026466b91e91e8619ac33a8295053a0a643768721197a332c709829119ba17442ef83ef19a909a6668807316d200cc25492730cea1c8433686790132335c2a08009085639ec4278fc905a5099e28e8bd680e70024254809919ae037407980fb173a320c2a08cd1085601cc0d881b9036a2f5c636851d216204e666a850d0882104c7f0407381e62e7404c8cd719a210ac0398cd301f6320c2a080fd199a002425480dd1cf619f434086b10e4211d423e8e350186184466e82d119b605ac1fa8871099e304a039c07319a1019e0798b9d01f6320c7e48bd701ba026c03381b1036a1434053d0b118d901ce07d8c8301e62e74254809919ae0374215803f0e021c6c38c86fd0de619e48f3822123ba026c60984ad17ae06c409c406781ba3f2404d8fa305a5003607a8c8301ee33340798b690132335c669844300b612a406e80cf019a00e476080690aee19ac33a866f0dda1c84006860f19ba19743048ccf0ba2074c92c83ef1996177c66a400d8132335c37c9205097a03d464180f7199a110c02d84a901ba2d9c66a922b18da021c0e78a632502333c32e8cdc8013026466b8cd90a76026466b8cd9088a12a40048cd3001a2e740538c8301f604045b48ccd0066019c66a842700e622041708e6280cf03ec5b4803302023334033809919ae111425480dd018211d4731871916d619e43b0829505321322060c09903d2335a053c08500b6026466b8445095203740538a1b09a1029e033809919ae111425480c116d203f466682b9056a333c66580a70e361c6437e87070cf2099c66a838f084e47947908407098e31b428692751825099e04c8cd701ba03342ef81e91f7232f4109829124f60a541ab826b013d029e254809919ae037423a911f0846109c66d80a719a9030604c8cd7088a12a406e806b0e3609a2035c033095219bc939406799ba019c66680fd16d20404641805b0952026466b806b01821e1438d87170cde1cec8f4853102c205a40b784bd0631030604c8cd7088a12a406e85f312b63342035cb690066320c042809919ae12a450d866b24e5019e042805b0132335c22284a901ba0aec307847b13421c6438b8c830cf21a0c9448e1901f6077c6678c6d16d2304c019811706a100360048cd300b63364254809919ae03dc07a8ccd1906003466a808b00ce337415d860f1341019e66a838f01ea320c07b8ccd01e62da402d809919ae336425485ed19a2111401c884f084a398c38d871905ea403c13386f30e0e0ad41d8860307dd003607a8c8303aa03dc666805b0132335c22284a901ba003433586750cde1be43908e2b00ce11d423d8ccb0712108c8e88cdc801b03d464181d501ee333402d809919ae111425480dd001a11d488f847b0846336c66e80a7199638ac03586fd00cd029e8e88ff50b1a3de2035c0f5190603cc5b484a9000a49ca033c4a90132335c07b8ccd08f6337422280dd08ea108c2ed80f5190607540798b69019e0ee43b284bd098e15dc6098ff51996031c396852f0a1a465420c86330056190c0af400d81ea320c0798b6900b6026466b84450952037438d87170dfa019c50d85591c3200340b0816918da0ee425e8e9080cf03dc66680cf05720aec15a8ccf19ba332c2ef80670836196c7bc406781ee333415a8ccb057633740798b690132029c66b40098132335c66c84450012))))) (q (q (q (ReplayFast.packedGroup 6 0x293463640679c6247a2019c0330262108c256800300021e5c6688e55179612cc77e86290c5a18c403383d308fe01bc1f983f122962da42d0803900e605dc6d58e5f19063364791853d24e619b433886b70de20ed420a850a80e72da401c80031826287c0c88d931faa336463684c1149a1a6435086b70e5e01cc1da406f8f2e33440198e551dfa019c23f83d3096604c421184ad0006334c1c5806f1826287c2618d9319b209943778727075a01ce20a850680df000c0bb8c83253614e466c40679cf2334c1eb89ff097e00f66c98cd8806700cc641800319a22f2c25986290c5a18c424c81150626056c609803d00ce2da402483f707e62db466d8cd30b46130c035c88f16c22252033c47f07a6108c256803924e619b435b8221075e334c1c683f1229633542d090950bbe487201ec003237e29146698b6f10ed00ce72a8f771826000c77e8d931faa336463684c1149a1a6410188590d4a06c41b28196800700040b08003040e320a006c0e5114e026a001c161000205d45b480031826058c6f48bd6801310ac9524003800605c45eb400382ea2da403c8001819200243158067190600045ce80f316d200340d8800302c205bc16c8bd7009a11ca001c001173a03cc5b4805501ee33340018cd900ce320c0ea809919ae14fc0358445001212a406e803d199600cc14a82a516d601bc36a866b0ce219d466786b10e42113c0fc878518da0ba470c403d80aa075429f844501120ad40638e2b13421ac433781f905e201ba019c001173a03cc5b4805501ee33340018cd900ce320c0ea809919ae14fc22280090c5e18ac31880dd019a087c14782a906a631b46678087070e3732006c001173a03cc5b48067013212a401986af0cde00340048001173a03cc5b480f7199a026466b800319b211140338c8303aa00cc35880c71996087c0398119019a05840b782d917ae0c3c026828f014604da019c001173a01cc07b8ccd01e6000c66c80671906075404c8cd70a7e002406e899d03e60e1c0b08ccf06620b62000c00319b2019c64181d50132335c29f84450952037404280c108ea1c6438b871d0cf21ac4053899d03e6026c0b08001007a00cc50d8cbd16d22c4c66682e3013d029e07a8bd700ce320c03581b1036a029a07ac09919ae000c66c8067190614fc22284a901ba06e40b440678006336400480cf019a1dcc0808b9d199a03d45eb80f90d4e044c14a829900ce332c63681db043e0a3c0db810b1ccd044e07c867b019a033c3b98b9d0132335c75b8cd081f303d45eb80cd019e1dcc5ce80fb16d212a4337817323d103d606680cf0ee62e7407d8b690066002431586310952026466b80c9022603d407c821512e20e2411d82350abe0a54668842b1d6e48041d840f9819a033c3b98b9d01f62da40198101199a026466b84a901ba2dac65e8b5d053a19b433c81e9013903d60808ccd019a033c3b98b9d01f62da4254809919ae01445b58cbd19a22d7414e8e051d6d01ae00180090c62143429080f90362026466b800319b21114004811d249206a46678359061e0784665806b173a03cc07b80f516d2333464180c70a7e0e1c358879502c20b62035c00901f206c49248ccf023a06a41ac8ccb000633640f0809919ae111406e813f199a040407e8c8316d201540359258827f002407c81b1023a06a41ac8ccb2492333c15f800319b2078404c8cd701ba0a640b68b6901f6320c29f813f070e06e40fc8bd702c20124246416d8132335c0018cd9088a037402a803303d235c207cc09919ae000c66c853b01ba026466b84a90006336422280f9173a05a666881418856434c73d413f800633640ea809919ae14fc22286ab0e7614ba07cc09919ae000c66c84450012037407980f701ea2da46668c8300aa14fc03980f9199e0e1c15c899d0d56200c94440f9823207545ad8331097a055c29681610dd61ad40f940738132335c0018cd901ea320c29f80f316d212a406e8c1302d24a8c357866f001b211c6684003801212a404c8cd7000601cc64181fb19a204fc5b48141108e00e4335866d0d4619e407c8c6d001a39ec8e781f71739003600190ff02da2e740398c8301f231b40d98bd70012044c0068efd22e503e666884a9013201cc09f814116d2211c33586ed001a002466b811d03563f4407c416d99a212a404c8073027e05045b488470cd61bb40068c830012335c0da816d18da335408e81ab028b14347f0413f801a01cc641800901e62e740a281b5037231b45eb811d0356012477e813e828b334404c8cd701e62e7421580fd199a12a473d86810e4238d466e865d0132335c0798b9d19a239ec33e86b101fa33340068009000601cc64181fb0c5e18ac25480dd199e08f41c3807711c607c419a8a2118260514467400d99a200240018073190607ec254809919ae03740d8800d01fa03cc6668b9d085639ec33e86810d621c8471a8cdd0cba333c1c38e6e801b003463681b119a200240018073190607ec254809919ae2da40a0884700723a8c33591cf173a1a8c0fbc0f7199a0e1c87f8ccf0a1a2d6c0cc810d182500360d88cd10012000c0398c8303f618bc31586310952026466b80dd019a07dc5b4814100aa211c751866f173a03dc00680a3014a33341548f75199633542208e2a83ef06c46688009000601cc64181fb0c5e18ac254809919ae) (q (ReplayFast.packedGroup 6 0x30406383d300060004609809f07e20fdc6698b690986008403391e5173a1bfc7a8869d084629345a38c6d0a1a47ba04fccd519a2031c1e98cdb013e01340248051173a2da465e825d0ac22e3a04fcc130182031c019809f097a130c66983f301ea12dc765819081eb2da466a8cd10066000c0d88add173a070c0c884b6813f304c66a8cd10182031c1e98003013e0fcc66991e50df61bfc33c869d149a31b407a81b1037a07046418b9d007e03847de40f58006031c1e980c107e6334c8f286ff0d3a29346368cd101ea108c2148ebf173903d606383d3168e1434858409f9826335466880c707a600cc0018b6900720084079866b0d2e293404f40f396d2000c03691e903de09746f58b9c8043334401c80c707a6000c0d88add173a070c0e08c8318da008493940c181823342064c6f90d2e0ee400881488183335c06383d3000600040608cd90a7611140648c8301ea304c03c8b69169e37bc33a81b10e4203cc3c340f583aa03bc222853b0006130407a852d0a1a03e4636810d25aa28a435081b10e4203cc23a40f9822206ac0d881c102822e7207ac0ef00061cb4375871d0d6a11d408992a28193335c0608cd9088a14ec00180010192304c26080f503be31b40de8fd50a1a080429681830e7e2da43378b4e81eb030466c8cd70192304c26084450a76031c1e980330006076c96a80f50d421a74669872f0dd619c4284852d169e14342878b6919aa060c1fa8b111116336c8a88e9d10850326000817700f208040648b68818303e46418e070002031c07c8c83020a304c66b800316d203245a782010cd61a5c376816b18da29346ea84bd06420302082cf7700f21d1207cccd7018e00cc00180010a820414609807916d20fec1ff8b4f1b56133c33586710a1a1bb474686b1158e03e466a87db18da0e4c1e8851716c6164c5ce804d0fe9041666b854101de031c1e9811501e6041463681111fa204e40d5410599ae031c0828b690a820f4c0198003023212f452680f50d42334c39783f5078e14244a08cda8233000c08c8cd70a822d8c5ce819501de3ed408a80f3018e04145b4814307a600cc09f871b0e0211d4669844707ea337466d8feb16fe0cec09b8a6e827f000408a80030232335c2a08b63173a02340ca80ef1f6a04145b480c700661bf434d91e71baa334c1fa8cdb026e1d8c96e8cdc826f336c6678377070e33346f5922f197a15d41af85611521046666b811501e6031c0828b690a8203bc1e986af0d6a1bf439091e708ea11f4669844708820fd466e8cd519b618448f58ccc822b074466b800303620b4435786ad0dfa1a6c352867923ce39ec6698b9d08c607046368a4d241612f47e9410583a2050c66b854101de078c06383d3000600040328039169e04140c886710cea1ac439092a3036203cc3c3847d1082111c1788cdd1d663332089c1b101e503e6231922b19aa051429c40f5a2024812079c001084610ac7a88b9c8193000c0d881c31d462e72063c0332301027e80e8c6c806703cc5b4803319ae027c0638cd30192304c22984ad0006334477e8b4f0cd61a5c035854101ee320c25e80f480d7000c5a786750e4219c43788505109e12f403540f3813e00040c340c98066335c229803319ae027c0638cd301f2336429d800310f204c40bc80f316d203246cd40f99dfa36aa079ccd519b23b8457e904f23e903260198cd707da031c669809f095a000c25e84cf19b214ec43c850502ee1cac5008c830d5e07541b58794818f00cc66b84ad07ba031c25e80f9019215046418e6501e503e60638499076e190426c40f5949a3f5463640c9818e12f40198cd707ba027c256800310f214140bc86f11f1e2da2063c03319ae0f7404f89ff0986304c7bb8e8d19061504500882914d9027e0198cd7095a0f4c04f8e5519a23bf407c8cd307f6031c06480f51739031e26180c702f2304a07cc00307ea2da45a786750e4203dc4278cd507a2136c2c7842319ba111c3c340f59dfa334472a809f07a600cc66b84ad000603d466983f516d22d3c33886f10a0a03de29d8cd908c614e207accd107a600cc66b84ad00060edc90283fb0dfe1bc428285411906060c0e18df081e72e7466880c9a40a00fc2158a54813f00cc1fc809f025604cc66d87a716da027c0988cdb0066335c1ff8efd0306320c2a0896b019210d47ce8b1081933afc26d88550b5e2c2a060c20502b9027e019809f0181031e26188d11825030666b800319a23bf41fc84db19aa109443f853b19b2118c72a8538813f336c3d3803319ae000c2598e551de62c8c38f8cd107fe04ec7d2895d013e32f45898213199a332c3088299173a36847348c82813f1584182885080d7366c66a403d969e10941c68f990cd900ce000803319a2027c66a838d007a39cc8a48cd919a612b400183d7097e4a6c4ff8915190500f6668809f19aa0e3401984ad000600041e9803d02623d445ce803f08520ebc37786f70df219d48f48b6907e62c3c66992cf182500f60018033013e335477e8e55095a00f4035800109660c4c244914508ae02669688c1280d721f4444403d87a6335403583f707e22da46698099007901ae001800119b63a747ce848900d6116422b8cd9014f12fc669409f8066115477e9195096502661c78003097e4a6c0398c831fb22e72044d2290a0d01ce1f0806680df) (ReplayFast.packedGroup 6 0x4219809519b2037c0d88ebf16d201ac073811881bf037c0108ef7000200545ce843317ae237c07190ab19a209dc25788fc81c7037c0008015173a025466c843308aa024c20081bf22da320c0ea80e3083604145b480e700d504162e882b3008e1b4c0178295050208245fd8ccb04f245ac08640e38a7a00845eb800307120e4c6688cd3095e0f5c25f929c81bf000400a8b9d012a3364219845500422f5c00191d909b610640df8cd119a60e2464184af07ae4a6a04ac4330126146c59e88990056007c2ad8dbf016a1804403401580422f5c0018095002a320c0dc81250022336422a80df18da146c66884af106a304c0848e85084648ac32092b681bf0054641802117ae06e400880c70d220442063c6af018d00560108bd7002a2da406f810501c631b2082c01516d2000c0828cd307c247a433886f10cda1adc33586f9080204dc66c802117ae146c09f8d9319a212f4257838b1f1a3fdc2838c3d08a216ac19741058802005409b8cd900022da40498021020a31b428d8139002206c46bb81ab23be04740c781208273146c6d5818f1cf9041606f802117ae038e0db8104802b005407183f30271038e00a845d012a00845eb8cd7002206c40db8c6d1b22304c0718cd9087a3dd2071c0e5088a1304071411f872611746cd8da5023e3f4496981aa823f0e4c22e8da51df2366c04980290036047c08e84d7116620da00accd119a6005401d8c1300422f5c0a1813f1b16336201dc02117ae000c000817d00f6006c0ac8cd11de2438200ac3d3027e0fdc6688cdb002a304c0be8e7c802b334c1c5802117ae12bc02d803b010a000c00081090986050c66c81451f1a3fdc061857b233600544fa86990d42332c35b872f041a30f46fc8506828b1bec6e281bb1cd9050e0b38da3231904fe0108bd703760042092c401026e00845eb803b0006000407081d5037214f4745801103e6108c3578cd10dfa463466983f3024904e6000845d091504de5b480df00d5049622e8484813f00845eb8433107a136c77b848707e20fcc6688cdb1d3a2da425780e9199a0a9c65e825f0ac22542035ccd5012600845eb8b69006a01540018001013e335c1f6853b088a01a449c866b0ce219d437c87050de21c8423a842301963344257918d0a0a334c25e909b00d60f442e883ff0aee163c66e80db056617ea065c73b0df2111429d8cd5000611742308cd319ba12fc305814f0afe032c28485f30c9614ac1c88e191b5d027e5b4809f00422f5c01a80030002108c2198b9d19a20fa408781b1037204661028c828023335c66883e319ae3344001802117ae002673d867b0d2203942578e6d00220022006c44308560f5400640e3810a00845eb8003000204240ef8dd90566038a08ac4cf1b35044e0108bd7021206e401d800323861a6434e8dc5166e0492088c02117ae06cc08580031cda3342063c00111be11540108bd70d4e396c0638ccd01aa0b3495440c780422f5c08581cf0d4e0664286800111be043466e800301da07cc668802117ae042c22a8003018e39b429e868d19b21be429c8dab097a334c2288f8c821b000c16782db199a030466740c780422f5c0638b6901ce04165408cd0818f00846098bd70216000c6688e6d0d1a1a5c6318a4d19a612f490b40c181da38ca05fc02117ae042c001809b99a201e68c6913b1cd901be855827680732d3c708884e806700e493940218006000406383d3018233440108033036204142118433173a00fc0878b6907ee0fcc03c8cdb19a6304c1c5806f013619ec33b86fd04ca3c24086406f818e030400183d3006606c40828423004210cc5ce8cd1007e043c5b483f319a6000403c8c13098602fc0708f8d19061bfc0de869d00dd043e8f480df1d3d04160608021013f11540008488813b2854451403380420304000803308663d42019c0c10042334406383d300022e7404f8b6907ee0fcc03c8cdb19a6304c2618de90306320c0708033197a15841c58b9d007e1154000848908460ec437786f30df219ec78483bd013a33742bb8ff5053500ce04f8b69000200cc6f481831906031c06083f319a601e460984c307ee336c0248021012604140878b7f169a16e42d88b49171226ba087c8a512b207b449a41059f5e15b42cf896b1ff61b5c48540f98d560b940fc409f818e2e74060802108aa027c06383d30006030401084550066000424484231e860a54955409f87a62e7400191e90cda19e40008cbd0912108c7a18fb905360354666402199a20004010807916d200e406383d3013e03e45ce810524e603cc0e18c82820b19ac07c8b9d00660084082809f19b61e9c00080c1004201e406383fd08ae036c15980f9173a2da402a8cd519a206c40e181c1190631b40738def039e3b54086ccd90ca63372082c10f22e503e604f8cdb0f4e00040108079018e0ff45b48cd119aa0e3406083d3000647a406f84290cd63d0c7cf86ed052a157c2b08cbd00a208e466582991e3a333466e82cf0ecd027e000802100f22da46688cd5071a030406383d300060fc46698449013e2e748f4842900ce19ac25e84bf0dda336420384591fa5027e66a80c701820fc4669844919a20004010807916d200e402a808b07a6023404f81b1038607046418c6d01ce49cc6f781cf0cd63364341845901eb0acc06d409f809a00cc70a802199aa))) (q (q (ReplayFast.packedGroup 6 0xc34386851daa1a4437986c70d560ebc2118429173a011c75f86d303620a540608e6d199a003c7999197199500ce02a83e901ce370c019406b99b2078c0058cd500422f5c000806b08b21f1c6658cd1008612bc1c6808916d2064c02a83e901ce00cc335866d0cde1bb435b83af08522e74046876319ba2c9c3c081cf03a214346368c13035e045c5958156811300845eb8cd1095e33640058cd5000600040448cdd1fd61d8c5ce808f08523a1404ac10b18d902260108bd719a2010c66c800100d611643e38ccb03c6002c66a82c101121d3c047808d18da07143328b9d0f1a10a43c540898016335466585d319a20004666808907ee363465e8f0b0d9a1c2c73f8f1c8113333466582c1001633542e985ed00422f5c66884af19b60f9c306808919a60fcc25d8af481130f642bc85f480d700ac5ce8cd701de33640058cd500422f5c229806b19a6334421280f5084a4772035c001011a1d8c66e800b19aa118c06d87c7059a332c666860f0b163342015c02117ae06e400840158a1a1082009cfcd098e1a843818e8e8017334404481b100d60e4c22e802b001631b40098cd903b600845eb810b002a2e740018e6d0d1a1a5c35181670332304c28684190866335c6e380b4811300545ce802b008e004c66c800b18da00845eb8003000202cc21984bb19ae33441f1853b095e022428284bd0982304c1238d910366320a044c02117ae042c00187290e4e371434b8e6d02ce06cc05b406b802a2e740158047002633640108bd70002334c25f806b0166108c2198cd719a2481491191dc80d7004c66c8cd300422f5c0058c6d0216000c0d8809a8057004c66c800b18da00545ce840116d201ac06f80e919ae3334219809f054e334c1f0802b036202fa015c4bf00422f5c001827719a212bc044918c802700845eb800b18da042c00a8b9d000200ac2198cd719a2004c057809516d203ac058868e812b00ac00a8b9d19a210cc66b842300422f5c04a8cd323ba1bbc37986f90e36479c38080b7982602d66fb8c82812b00ac00a8b9d002602b4057802117ae334425780430866335c1f184bb0846002c636810b00060e4c04a8cbd016a39b4479869507ea1bdc66d8561076902d66688cd707c6108c043802117ae00040d98c8303fe05f4609805703ae02d41fa87711f0233345948cdc816b00845eb8cbd19a212bc25d8cdb0aea15842d78b30812b00ac00a8b9d002602bc0108bd7001631b40008deb1bce0254058c1b31906281c4af4095999a00545ce802b0866335c66d8611002602bc0108bd719a212bc25d88fa8027008425d8cd117ae12bc00981468057117c0108bd7001631b40858015173a000c0008cd1005602dc05a86d30362007c5b48e6d1502106434680bb0a1a3a02015c02117ae3344021800b18da042c0438015173a000c00082950056007c023804f22662da465e85d100aa0fa44af82b30502332c10682790d9219bc3318b4f00d20e2c66b809f19a500ae66886e908be00845eb800b18da042c00a8b9d0006000405981b11cda1a343518095190600ac20e80d7239614340cc80bb03ae07643478c13199e2da419b8e4e812b00845eb800b18da042c0018e6d0d22073c6e380c719ad00ae2e881b118da00044af828119963a5c32b8cce802700845eb802b002612bc668402b80422f5c0218cd080270d3c0108bd7001631b40018095190600ac353866f0d223344000895f002600845eb800b18da042c00a8b9d000639b40d880b116d22d3c7658cd68163024c0238de51d7e09fc20787d306c100ae00080130a1a0d3c0108bd7001631b40858e0f0339004e1a7845f001631b400a8b9d00422f5c001800119a2010c25780951906257c00987591622226420e802b19a6335c21191dd0dde1bdc37c867523ce48145a78c13097a2da40be8158812b042c0d98fc31cb5004e2e8802117ae00545ce8cd1095e010c1a7800b18da042c049800300020acc1458ccb0026049c34686c51d2e041413d8ccf0412083414a8763197a3e5c6db4013802a2e7400081b1002602cc00f89be802700845eb800b002a2e741458ccb19a212bc04984bb0822004c31787d32346011c056804f199a32f45b582971219004e1458360801700545ce80930002002c66c845f0a36036c00981b11fa206b4014801b005604740588a3d1dbe09fc3b182cd1eca0ab2009c09519ae00545ce800b19b2117c28d8cd107c600845eb84af0086000404980db0006038c60981091cda1a3434a86c50df21bdc8f38cd309b620dc21183af002604140d681bf190615044b641058ba20acc1a7828b04fa332a071c00b19b2146c22f8015173a024c010800123be045c0d781bf01c63aec52e830f16560d0a071c015173a002c66c91df037e320c28d81af022e117c66880010126036c04a8cd7008e038c2118105147a0a2c464876310d504161f1802117ae12bc021838907260ebc66980f58de61c6c38040e3802a2e74023800b19b2146c0d7811708be024c00086d3083a032e30086a88017025466b8015173a038c08281bf19063344077853b000607540f986b50e421abc39586910d56024c200802117ae00041f188ab0f0a001c00580cb01ea286a082c0e3012a335c29d802117ae334425d84af11ed038e0d88cd100422f5c25784bb1179037e5b480eb00d5025600a8b9d0802) (ReplayFast.packedGroup 6 0x448f484591b2619ac3e3850d0cba1bb47ad840a8073334c25f8cd900562da41f0802117ae00d40d88003000200e45ce8011021e116421184888073001c6418cd3097e336401584bd001606fc2928d9307f500ae25e8007190638dc007ccd31826130c669800b19aa304c007804700721a646e291e507a600ac0108bd70212000c0008e41197a010402a81b11d5901560038c831d960f7466b4039801633546698c13001e011c8f283d3071e1124015802117ae042402d808b000600048768fcd149a47041908cd918da333c7208cbd008200e420487090cc608341c28cca807300040478763001600e2023c02117ae04240058cd5071e112400180010df61bfc383869d081243b47e68a4d23820c8466c8c6d199e023c3b18039870a3d6a015cc1319a6002c66a802117ae000c5b4803501323d7401c91e48027002c66a844900062d3c075866b0cea3b04376872107de3f845b385ef0a1a451c66e400f80422f5c609810900163354669844900060004211800f19ae33442148b9d00563d740098cd908b2122201cc6ff0e061a7433a805d233500ae0108bd70212002c66a8449000e320c00180471d7e37fc0d88c6d03ae0f5c2618e6d01921a32007c00b0b023352003ccd100aa003c0158b9d000e335c29f800b19aa000c01c84d480ab001c0078cd70a7e03bc0058cd5089600845eb83d319a2010c1c6842508ea1c6c37991da806710a47df400f99a2002c66a802117ae12bc003806518da01e4045844b03aa003c0198b6900aa01ac286904f097601ec1f38cdb03c63f9c0e6407b800e14f45784079801633540458cd1000e112c0ea800f00662da40108bd7095e0e3400183d307e64a6c669406b801633540458cd1000e112c0ea800f00662da40108bd7095e14f400180790e4e01ec1e9806b0a0901ee03c872700422f5c0058cd5000e33440328c6d0116112c0ea800f00662da4257853d071a000c000805500f62a14282873d07ae1c1c6698e29080d01ee293800b097a12fc7828cd308ae39e41e783951e1e147c5af4079801633540458cd1000e112c0ea800f00662da41c680010df21bb439d918d080e2a14669842300d639ca032c10b0366143c4558fc11ff1003e0038001001e12f40328b6900d601e45ac8cd280f312fc003406b87e6029a032c00f0566001c03280a70002115c1f88cdb0f4e036a032c06500f1003e05e800f16d201ac03ccb6919a2078c0108bd70006064c25783e9097621d2035c02117ae3344021800700060f4c03486710de214f478a400f80163354668838d000e00845eb8003001e0f4c1f9833919a5003e0358c1300f633341598cd1000e149c005802117ae01e40858c6d011e003c3b381af19a63af41eb89fe80f301ac609807b199a01e466582c1241a337203cc06b182601ec66682b319a2001c0108bd7000602443b38cd300f200845eb81b1037248bc5ce407b80020ae415a82bb199e332c66e80911cbd01ae668802117ae001c8e1806b16d2044c5ce8dad00422f5c084800b19aa112c00183d307e6004c669406b8d3a19c405e802117ae33440218003000201940348f5d07a6115c245400f811e000415980db08b6337416382c106f2333a003ccd103c633640058cd5000e1124669844119ae113466e800f00422f5c0358b69006a49cc33886b10cda1adc33586c5018610fc00084af071a0ebc211842908062e7404689f501b62374665810d199a06c478590ab197901ae0f18cd900163354003844919a6110466b844d19ba003c0108bd707e633442578055099e39e44388f8719b616bc57b405580422f5c25781e3001633540018c13031a04247c4809f1739003e010800107a607945b48cd107ce336c4388f81099e007c0c6807a800f33440078cdd000e07945b483d319b20f5c1f38cd319b6026c4388b9d097a133c0898c12800f003c66e806b199e074c66c800b19aa022c0108bd70002001c5b4803501ce02c402a4007801e33740358ccf19b200040598007011202c64fa82be800f33640058cd500422f5c02b8007182602d466b8cd1095e109405840b580b6334c02b8c13099e00845eb83f31cf233447c384af102902ce07780e101da335c5ce8ccd011a2372044ccd9001e3374233806b199e074c0058cd5011600845eb800300021a1c34286830de619e435580b5173a02340238089036202cc21180db059e33341c381f90a82335c6bf8cd323ba3342044c1d30016335404586850cf21a0c35580b5173a1a1c379800301820b446668cd71fce336c0448cd0816b074c0108bd7000606e40158ec701820a541808ccc801f003c668405580aa370c939400f80d6333c16381d300163354045802117ae000c257803316d2003c02b800700b6304c669809f173a026c058842519ae12ec1f988148163002c66a838d00422f5c0218003075e1bbc37a86ed0d26101c093850d036206cc8278c6c813f10a4742400f80163354045806b199e074c163803316d200845eb800f01362e740708429244a1a1204dc3d31b59003e0058cd5011601ac66781d3058e00cc5b4802117ae12bc00780ef01c203b466b8b9d199a3f9c66d80890dde1be41ec8cd307e6362465e857509762bca044c00b19aa0e340108bd7095e010c61e83af0ac2108c1538cbc801f002c66a808b03a60b1c0198b69071a00845eb84af0086)) (q (ReplayFast.packedGroup 6 0x12ec024889a8243086480182aa80b30164903405385060bfc029411d8aaa163c26d85e28237090c184863b0a8a08ac7a687490ea21b8c3a186c30dc20c8c19285830b0a09bc138906b03ba0b1c2f882f302ca1b9a08cce930fcd045e5298075008900d63cb85b702663bf401a4113893e127412d901a80eb01d45ca84bb02621e7482081310f7a43cc09887bd1d2604cc13a82830bba25a438f909d170d04468878371207101d6886804500ea2192087c82f165a4882086c7b706b5041e89b8910820b0dac03140f7858a16bc7a940f595be291a079c1a10c0e11dc43d86550bc903be2db901b00a2226a076c5af0c9503ae17892c4801f16c400740e98e861612073c0df1541027e91c809e81c72f2c18640e1806e293a06fc5ff250d035e3148a6681a32f2c4d640c789460e5a061c32b1f3903061938328817f17242b8400d807e003205ec315055902ee83b8062816f0dac56b40a7a2e229ba036c54b1e9d018e0318a3b0c7e02ec1628a3f016e283c4f78a410b5e01140368a390a9a05440538921044a1e0c17886c10cd209bc30d8615048222442f691348177434403180bb147502de05b8a4081770f2483d40b7a0f602dc4f788c321a243cc3ea803d13e102de05b8a390c3e2902031c063148216cc490406380c628fa05bd0d1004e408205ac027162d018e520907b016a28e431a89ef21a2248417880631e4a0b142f68afa816b434483d8a41214637e43be8783044a1d2c05a8a0f04ee4a9c3a68e5521de443205ac5e711960b12059c347005502c64b88ef0814f16bc3258637144e2e24964406d941e01b45078a411186029c51384e30e9a43bc03a907a814f17bc51d89f1078e39543a684fb10b607f482986bb145d01b6036854712420bc430a876b047e175420288c480db1d341b683a912fe01b483d409f807249f204dc3250dc61d2204cc9d906d629fa04ac34d06810226072814080f712cc25d8631093a22fc4b4407390e601ca03cc42304ed01d61a686b280e701ac430406f9e7a43ca035c06b10ad01b641d90f321020b12035ce55221901a601280191ead019e3148631093e0cfa032cc7b163a326202ec30f160501563248042808f15ec8f94043867a3f1c1a6404185620aac0568283005d00f613f8b40807715b45e58a648073153c9498231046648ec20b802e806f28fc5c58e55208243bc42f40358ac6421a015c2430001008631a85f90b05004e5218a4a802308cc4a9400f8bde0bc410d400b85fa08dc4c2801300420dc40158cc1069a0bf411b8013130a0084875800b13020dc401580d10ede330c0b083710056003c2a485650ea21d2c36186cf0ed6186c1b3826f04e6083c14f83751d45003e0b08cc1068e0c8466380110c3a18dc2b287510e961b0c3b590490c3617b40078b6504e60fd403a81810f4a00d2008c16119820d1c1908cc70c9635f479289670f06151c2f68011001e1b041628f7f16ca09cc1fa8075030200d648e90e5137100ae17782ed12310086009898521d608dc17e8367004200ac660876f01a20d1c01a836b12fe13a44c389a712f500d64bb8999135642ec2748db3132900ae1788977133242ec27489ab1b66227a010d0eb130a004c1b3823705fa0d3466082f105d614044cc4013829626041b3802121d600ac0098e55136900ae1b582268043089c1b5836721d626040108981045243ac271884d12f10086277822c80272474114897a8023192c3be874b02c2330466385691afa0d1c2a48321001e2d941fa8181198a130c608400f8aee111c0758ec1169e331433585950d72092465d400b8b8643aa003c93706d6247a001c23317290006668801307a600845eb801116d200d4007800b19aa000c257803d19ae0fc4000866d23d201b40798b9d1d6207ba000c02117ae12bc001801116d2002c66a838d001e004c01a83d3007a335c1f88cdb006e32f40038c8300021adc6e283af084610a45ce90ab036206fc04a8e6c80271ddc668801107d22da2008c01119ae003c0058cd500422f5c0018cd100860e341f18425095e0ebc7c186f50a1a1bc400983f519b616bc2858507097a03da009c02117ae33440058cd50022335c21284af07c6004c21b8ae88027008425d40118016003c1f98457000e320c0008e731ce210ea007c007190600845eb800319a6003c008801302fa334401d84bb095e0fdc66d85af110d004e6698b6907c200845eb80110056004c0058cd519a6000c03391e5173a1c0c33a8f9501d23ac466640118022001c641800f19a60f4c01d83de802300ac0038c83036200445ce8cd7001e010407580388083002c66a801319a6479438186750056001c64181b100222e74007802117ae000c7ca80399bee2da2015c013000e320c007800b19aa334c1c7802117ae000c0008d9116d200d403983e1173a479494c86ff0d6e334437891dd095e108c03785068027001c6418001040a334c25f8cd900562da425e803919a60f8400783c1023606c40038c8319a63c8c0208b9d011a011c66b801319a100e625e802b19a606c4007800b0072046c0af8f05020e149425f8cd916d20f840108bd7006a12f40018d9319ae03ac034866d1b8a049c26f84e3156d00e60038c83097a00ac66984bf19b22da41f081b100723c8c0208b9d011a0fec023c3830ed101060058cd519a60e3c22480030002) (ReplayFast.packedGroup 6 0xc400f8019010236b402c83cd079603146648bb30aee00041178cfd1a8205840508c9903aa14f474480d523590286407817d059e458a004c07d00922f8c6968e411992007c00c801d010205846d680e5001202840858d331d06133c52d8961186a06342bb8fb1018a042440780011cda0acc80a88b104161a341158fa88217390403e804917c634b466484af07ae12ec48d89fd045615d450140e597c606c4102819a8143020c03e804917c634b47208cc90062007c00c801d0102058400480a11a660f2c2678a5b12c230d47d880c500ae04242578e6d11f20004479868d04160e7c33040a1810201f400e80191a5a01245f18b1f12dd002623184591a66002469e405980fa01245f18d2d010205846d681b100b231ec0e2810b02fa12ec61a8e6d0d1a1a5c52684bd09cd01660d880d900fa34b47208cc90062006400e8dad1766016469980091a7a2cbc22a8d411a7610a4072867b01423ee414a82fb19f9039637e918c801334b403e804917c602040b08dad17660f540044059810610fc06c8d2d17661174232846308ae34ec6a18d411a7a22841c680e51cf619dc37286ed081217442e2829306ae0d3c69181e106f601641908219000104160a388c681373dc4121809a813f41745d3408b8b5a3bfa041c16301061df4076863702da018c27987c91caa1f3a041c16d0106058c0318e5509d21f3a043c40d13e6178a042c09f212d020e0b88083010a1ccc082808702d205bc1f5815c810f022c04387331db205bc40d87c306ca0dcc3f581a30f410216082816b020a0db43d887ab0116021c3998ed90f6a05bc1b283730f5a240c3c94083810a057c04580870e6605c476c8423010605bc0b1815104ee20ac0d1815a8107108c082836b0e6605bc08280830fae05941b180390f7105ae1b687b2810b1c3c0428733020a0d8c3f7816b02de04141b6836f0f66068c3d14171820a0dac3e4416f82c6045c72a8163020a0dac08787c882db0dac082415f82be04120b5c10502d30dac0b24085811602142184165810e022c3e48ed90fa104163df87af02ca05ac3be823f0e6605a440581630106021c0458105061e20ec87986bd1012209c14187ff1dba1f6476c88050fee24ac786416b82c616bc32586370ffa395440184f30fed05a63df87af02c601140b4880502d60dcc3cf416b804640220b4c1630fc618e4022880b010e022c20a85b50c961df4399810503461ffc76c85150fee125472a87fc82cb1e7c1b987be82c71f7c1b5881082bf0db43d787aa82bb402c3df83630f71056e3f883650fad041e7778317019504163f283650f7d01ae20a80450c3e05540ac806b016e187c08289991316268c31c85bb0c961e0c33489bd08da186c178810682b33d040abc4b3027318b424f849b093a04e43cc89dd005d0556082874d016e13dc3bb410589fa1ddc05bc0b7020a2d140aa8105082a13a427790ef10dd055605b8105168a041405b841521de21b40a5c501158504160a58104829f0dac505414b882a052c05b90ef06d6442a0a5c0b706d6187c0318a19029613a4505414b86d60114279902507920552087c4f300c502de30f80450b2e39540878063016e0dac1df40b79ed602da087c045029639542cb814f02aa0d940ab84f3008a157c8958abf021e29e455d84711bf207ac4b3415786d6055602289cd01c2292423884f312ce28744f482df1bf208941b18fdd13a9053e022861f029610542af8597161a053c4f389cd01c228443258df90f060894334836313a63b9c1438fdd05be18542f68b051385053e72a861f06d613cc552414b808a165c0a5861f00d626944dd8f6b075239543a6414b89e6395485a406b8296053c0aa8db306e201aa0aac29506e2454c031414f852a28620a5c2951151052643d903106bd051e70682b0828b411c0a0c41515f104e6016855d02710246048804e827f08ec10b8139850a013a093c02f0fa6484a05fc127005d02e63e681c8812b024c3b6404f8bca4afc2f440438006207c74987bb06d60462001c0030ae2010c1a6804f172a15cc165928a809f000c93e837f12ea48d48cc8b068087000c2b88043131a000c2b8804312ea15cc31782cb1f8d010e0a980030cae36542b9400380860dfc001923512e9000e021838306fe013c00180b9017e010c00180b91712195c04a40b98a9e05141c1837f06620cdc27a84cd00962a0c05c40958c86212404a40b9803e08cc14789548007013c0218383027202e40a08145028e000c252864312a604fc01741479682249a0a2c643094214cc19b84d68283010c1bf87bc827f18c419883c3235e44fc26e413980860e0c1bf8153017f0f1406d80770316203c3de404f808601444a4804f0cae3ba2027ce550172129478f4043809e010c05ccb950a9a154c119834d15a9013e021856b0a9e15442a685530c5e054c7e3830b1e723cf405c90f307fe2e048a6804f046a4b343de4043827208cc00e80bf027e0d340aa86430086132c601413f894a02fc809813f131a36fa09fc04b00a2054c0c580bf0466190c09f8155068904fe79c91b5140d04e609c83c30946190c26984a5078646bc251913d061e14cc6df91b116ae0d347788e5304060504730813e82830fec77d813f8cca20cc90f4139894a190c3fa802f0422010a09bc9df10a502fe32483c7017d049e0d58b14824b)))) (q (q (q (ReplayFast.packedGroup 6 0xc2df883b0016000c87991f10d7a20ec87b830f06fe02242a782a9007e054403a8f3900aa01fa01fc54f061e3a4c1bf80891336021c06d80a52242271c8db89c11191006e27980ba800701643be8b950102009c001801b2049000e0408b95004e00fc02c80bb0f0619a42d789e100ca245c0388a1501d612f42788002807f0dfc01f407186ca01c201fc081172a054411883ab011243cc1878049043a47c41528253007d02062df90f30d7a09d404d80810143276c27988d6810301643be823f014200841b582c50a8e0202050c10f00b21df42d7836b074213cc555409b972a16fc87991f11d262d0404cc77700b713dc02d406580ca0dac53b408b90761ef2044c6430c7e1904273809d07a630140448ab3120202644a6808b11e1026632086430112240431f8ab30132026c1188255016623c204dc0990c82190c04489010c7e2acc4788347024200aa04cd0eb01131904529408596ea33ea03cc9cf048624a200dd0f70036069445e401b861e01e400d8233010a0d8415780a90355021603c823302a21ccc18780850112188487b819516122cec6bc8b20811309d41878085047e022401040799d2601e444e8543061e021411f8021117a06841b0827501130dac040ca09058a3d2450b407980f20c3c7498a9702a208c456c84f50c860874879837f127618cc705805d00663f3a03cca97009301e42a6830f1d2601a481184f480431fe40408021157642cc56080890a9a01a40a8902313d208c41b28a79061e0122044cabf01122a940408ac100b21e0c334877d047e16bc859802115762ae445e874d174e17b44f4836514f2475c55e90f30d7a09d44e88eda811342cc044809b157102264f4836514f222f455f8081158201643c186690efa1d2c2d790b300422aec7d2885d08d208943098f530111008685a8abf013217bc55e802101062ae204ccac10c6a2b0455f85af1e4a026404089e9157e0d9453c883b104e2af2010c08106422afc2a285a913d22b0402c86351bf2391c1b887830cd2028401090490c2603c412282b70da102864f48abf01020dc44c985ef157a20ec8c7409b804e22f204cd143132502065608097008a27a41b28a79010242d204bcac100d62ae2045c3090b5218ec121811b0456022c6cc809b0e92131407440898bda475c55e4083a04a020601188bc80ff370476884aa80fb24ac03cc231062101a65c484e700fa045c91c80690a9a191c18786331712044c0cf8b8900fa045c91c80690a9a191c1878633022601e403f8573044a01643c186690d8216bc4c8811709da243c139826f07da09042fb861880ff053427689b280fb0dc403c406980f201a45c4836b06ca409453d84e114e901a6034868900f20d94034807d1e7e1e6a03ec54d0ae608c4112807900b21df436d807c80d32e244ba80270a9a15cc118807900b21df436d822506ca1e0c334806900fb24ac2a6864700fa18ca034c7e90fda01a43f9846f05be298203ec631060e3d6425c40799712196203ac5fd0a9a0c3c1bf80d71e19019654489d280b301d4076863700b2019408b407580b2045c076863706e20dac1b28995107629ea032c9eb221e0d8c41d89d680b339541d5806523020f1c8298153078a01d403187cb09e6409402c88bc80eb0f1c8298153078a0dcc1b2836b02322384038805986fe016409b8537101e263c03b812f031501c681284f3013101960768635110a29ac425405b89fa1d3202cc30f06fa093c7e340038f8227ac00189e480af3e5c2e74049a1b21912021cffd024100668368a30801b00348678ad3003200c454d81510462239401180450c86010c1bf90f3061e09fc1528b8904a6087449d803f868a00ce0bd817f039900c6839800c8033433c569800d20da1ddc00680b7003200c4019883b06d629f2019c0b706d613cc55a8e5500e900c6865800c80330d94006ca3700c613cc2748a171caa2892004c39307361692002cdad1766002406e80ff01fa03ec69e8cfd001a00c40b08071006605e400c8083193230d40e880570a822ecc01f81b100ca42c408f850d1a76110421380050d5a1c643428fb505d211e2002c7070cf2101c002927e807f0744744803f1a5900ce004803100e2003407d8c9901fa03fc6d68be30066066c0c68bb317c63b1c33e86b11a7a150445681d51a82045469683e3167d00c6006800901f6326407e8cfd019e03346d68bb300fe38047b48fd7003a007c6648be3097a0f347e585770cf608bc34d80012386094461a8333099a49e2006c00901f6326407e8cfd01fe34f406e8dad176634cc02d8443009201fc7008f69006233245f18d2d114223fc14e819b001a440c48d808905ce079a024c00901fe34f422180fb193203f467e80dd1b5a0584038854107ba246c0248179186a130c92581d1019203e2024cc990a8233f45d98be30066066c763867d0d021ac439081f505e2483a019ccfd1766006614a829d179e38246644009810201f40248d2d17c600246a080191a660e2c0b084af07ae050c94d8c3502fa326200cc0091a8201f40248031003639040408dad006606c400c40339a5a2f8c2578161176600cc0be8c3502ce1a643838dc51f8a31ec0d5811f0a1a34ec214838d0896101a019cd2d17c612bc5d98c990336075429e8fbf1d1200cc2118079052a34ec26d8ef7012d0066004807d1c82) (ReplayFast.packedGroup 6 0x3e9201ac01b12e900c60188efd005200b4966804521d500a677e804d011a1fea00dcefd0052006c4fd8bcb09723e1c316849f009e005c01a8bcb210e232414688b8809f27ec877820721a9006e0148bcb1dfa006c3fd404d826a04b421d8095247d00e68f8823b0b39006e09a8bcb005a00d4843828d01e6006a01ac0af10a500a60188029008a2f2c03f8b1f006202dc72a84b50696080c259889b0c5a049440080351ede12ea01ac07510c500a60148efd006a2f2c03d8bcb006224145c4818906922acc05a8001217201e201ac029006a03bc48240359dfa00a425d84b30f2e00d43188a47178622ba014cefd0abe00a403984bb09661e5c3188bc3001500a601c8161024a157c014403980720f24410403982c2157c77e889b120e002a018c03100720d3402640398072002a026cb89006239542598067203500e601c8efd097600c4027889b120e12cc31692c70099013e259862d0f2e2f2c05787fb259a012e9638146807702ec274925c80732e5421e80ad1f4a226c018d0ef097604ac25981330c5218b43188039248613fc018828d050a1a22018c039007610f425d81330f2e04ac8778e5510d600c46f283fb00de0ffa01dc4bb025612cc3168039248604cc314863109fe43bc240803b21e210cc52c403b807600e425d812b026612cc31692430c5218c427f821310d61204300403b807210ec24084bb025612cc3169243026618a431884ff00760a243ee403b90d601841114039897604cc8778031007242549474039a1de00c425986310c5a18a425d81331dfa00e401d824d16324a3a01dc797025625a41d98722807300c43cb8efd21de3954248908680631e5c77e84bb096618c45e190ef0f7900a63cb8e550b96392a00ec30f10a602bc32186bd00a500160028083003a012c018804524722bfc11a4005808a020c10980310aa600b400e8f97000a29440274005803a020c3bb8029042a126c00285870b990076018801d0072020c01d805700890206109804e80af48e445487bd046608c4495923b210900ee01c801d010600c40228e9d0b9a00ec54f813b01c500ee06f8e9d15963b4404c80808073007404180310072011401d84bb1796248c03f875c8077020c00e80311796248c3444035977200d201cc039010600c42598efd0c5a12740229239009e084c44140399706020a00ed0ef003900a62e385c11249007601880450a9e00e40418e9d00760074014802d042608542e68057009e1634499403b806239540228e9d01160d2c91c80830eee00ec38f804b16dd00ee01d808321ba08d201dc031008a48e40ab80398062020c01c8a51068e00c4041804517962994043803b004e1ddc7688dc116de02665e5888d1b4a1264058408b911a15f2041c9f7006102063bb834916dd00c6035800d95f2003400cce550eee43bc281400d964a1dda002c3470009001e2788776800700645698083219e20340038045001a000c1e98a650081006601890cf15a6001c02280590efa08fc3a58083001a0b1400c8a31044a151c1d28909141900c68678ad3000e011402c877d047e1d2c2d78083001a0dac5668acf074a1764554401981ee28c2003c007003200c404189ed06e2265c0118bbc8063020456980190062020c0a88225139218e41b5836d173e25f41208243004e030c519408180322b444db80830046278200ccad3006201ac00c40318102006404190cf004600c2040c55f00162b4c0178081044a020c49881588103157c56980590f0619a436085af0106002c045808113da28cc48f8a350c8e1554178813d0c3609bc2f684690482178c2d28fa509b502062af808120e5022e6fc8ad28107020c1b988ec81072394460407f8aba00a4146801b252206aa03ac32102810136026902880df119473a405d824617aa029c9c725990106811802f0c8639542b980690462173438f91a515d500e62e6803a805f000c01c802f0082157c02280590efa08fc3a585af0f3a36ec918869f00fe22ea017c02f0141010600188bc805f00e4022802f008216fc1bf830f00de0152020cb950006022401c8045005e1ef41bf830f1d26087487b835b018224ec141805d16360d140d3817b030a259413b801f00a6010201cc003007201d2040c83b001500e600187bd01023e5c91c854f000615cc50c9023162e00e432a81488103000c14388a88093153c2e6856c805f000c01780490bfa22a457d87bc809300bc0018045172a01243de402f8132000c017807580ea0512017c003005e09dc11280450b5e01643be874b0f3a3d4c57c402f800600bc02280590efa08fc03fcb950f3a2be43de8e9321e609fc13a8edb080223ba017c003005e01d604588a8805f000c0a2401b862a0b5a001c003003601c4022800b05fa48e474e825705ba00bc4818075034201fc0798e0911b501fe94688f50156439c49e840d01a2413203ac0451206002c03a91b511e901d600580450a9e44b2017c003008a006c038800b247205446e08ed100ea069458a91b5005d01d6001801b00e2002c1a380451d3a095c00080c312e6260c121836680e301142e881b1052a008c0d18287079200fc96b82af1e76172c2de8347101a244c8008ce91766000415e820f0d962ddc025813f01e6049a01fc08d014602a408381a10195006e01f8003008a25d400d8082807f000c0aa88e88007)) (q (ReplayFast.packedGroup 6 0x6c017404f88be00e201ec3db0eed00e6286841c80071484001402f8a46000a016c525000500a629a8002803706940014013894e000a007c08f0079002688288ea800f01ac0038efd1dce0272003c00700de01a40048089001e405403591c71f4a107c588802708fe12047bd8631062a134c01c8536801f0274004c00700c6395400d9114800f01bc003800500c6003c00985ed001200a472a806709d601cc877806a8053016c0248003080a0384238804f00f2124c27884df085a1ddc03387110e1a1d1c39886df0a22169c59c400980123b9c035400980ce018c00484df009d002600780130bda01bc035849b0c7e458435e8fe52266426c004802904320282009c0e100b6018c0378049000e00142a38013133e1d7c38a875700f2395403388450149004e02d806f00921004202800300ae0dbc01785910cae4042007c0e100b6018c238806f0092001c0028547010e004c2f7875512ae411403c800308023d1c035400780c6003c04380071caa2e2488a4007809e2e24003400f80b600b4070806f009216c404f8053001e015a04fc5ef21e609d4888809f00c5029677e800280df038403580a500461afc1e4883b0076021c0098053044a01bc6b7802c814b1d2c0118005079200ec8e6808681430d7c0d2806a813714cc001409980b20dac02d40959fca000a024ca990091001600280f4812300148c14073800a01ca045c005014d021e0028ab2810700144f14081800a2a1a03fc005152d01f60028ab680f700144094079800a48b2038c0050ea501be002916e80d700148234069800a1f82033c005145901960028ada80c30014573405d800a297a02dc005142501660028ab080af00144fc4053800a273a027c005144501260028ae4808b001452b4041800a29ba01bc00514e500be00288cc805b00144944019800a250a005d16d000500160028975009e00bc033880d001601640ab400b809e00bc005802d00ce203400c854f0081002e0278067005e203400d8156800b013c0338005107601c2002c00500ce013c017800b247249f401b8052800b019c00280450092002a027c0671152015c91c8b01005d00366d68d89020900160338005005a013c006802f11ce006c3bf832d1dfa0472027c04f061e016a027c005009e002a02dc02d000a23a2027c067009e0014016805b129e15543238633005a2ccc24e80610f32225a02dc04f000a016c00d800500ce173c073405b805a253a027c0670aaa20740174005800a01a45c4804f0eed00165c48777000a016a02cc01b0009015e0168af8808b00bc41d8004806f06948da8e6a805b015c016802f00ba18b424e849b006e011403585af00b21df43a5802d006e09dc112807e806f015c03282251e8a017402b802f006e18a4318806b0c5a0abc054871f0496088a01bc27500ca00dc0358059005e017424d800300ae00b4030877d047e1dec24c848f00de151c49f406f9e920b141b5831b004a18dc312406580ba00bc02b802d00c201ac02c877d0e9616bc07b8623024612ea030c49b093a18b4048813880bb12cc01740458f321ef201bc061005a00bc02b8e55006e16d4032804500b21df43c1874b0e6601747a9822504ee43dc35e81950006166c2f6905b0a4e36d4037405d805a019402e406f829e2a9a032c057107601aa01bc02d006d01860168064806f2abc01b405d95322ab2016c02f00ae00b4030861f00f200b4037861f00b21df42d7805700f6017c7af822504fe0174311407b80ae00b430f8e9300c201bc02c877d0b5e01ec112862302463e1c77b84b9210e127c05680be80f7015c016861f1d260ac415580ad0506220a03cd1ab054643ca03ac59d05061fea016c06100f61ddc037861f00b21df42d7802d00f20d945478e5500ea2a2c1d391bc80f301bc1b9861f00b21df411f854700ae16bc3a58f53044a242403d87771b7600b403c88d31caa235203cc36500dd00b630f80590efa01ec3bb84e1005a0184037874b0b5e01e40918bc506ca3bdc545407980f2187c02c877d00c201bc11f874b0b5e015c311836500ea17641b588b480f30dcc037402d80de0d94037861f00b21df42d7802d0246188c11580791caa24b4040802d0246187c03785af00b21df42a3862300061dec31b849500f90206037861f00b21df42d7802d0246188c1158061125d00b6037802d045601e403084b9125e151c037822b1caa24b4247806f0c3e01643bd863700fb0c6c312402d80ae187c2d780590efa01bc0308079005a1d2c03e402d815e00b47c39086805b02bc0918623044a2ebc016908680f3187c02c877d00f61ddc27b806100de08fc3a585af00ae2a2c2ec901880c3187c030855f00ae01bc040861f0b5e01643be822500f24004311812314d21ef203cc0791ece02b411d408180ae24c402b85e70f7901fe7a9879c80fb3d4c46c407b803600ba01ec03d1ebd01d6115892e80df187c033806f00e901e61428e0280eb01843de406f805e006c4d84067805e395408b40619076015e50c8e55022213a4868405380362e0c441802d0aba0202027ce5500b501363c78ae080970e8c3bb403b807e32fa01ace93061e01f4786403186d60092014c49d0aae4622012c9eb1592052c436802f21de2e5a00dce550036009401d802500360da2012c4bb006200a40128135025a11dc01a80af0096) (ReplayFast.packedGroup 5 0x9e00880050002151c00482750bda175c3af8715000e194c006835d0c62000c1b5807d0102011402c8471092e10b401283a91caa025a006c011000a00042a385d70ebe1ce4003819500360dac03e80590a2644bc01a400980220d6c05e91271bf60d6c317862b0c620d7c00d8011000200247528a051b0e3b340e640098ba20364167865f068e3f4c846808712d6172c2e28837008d00060088295036201241e4803b10760a1c01f896b0086172c96b8347000233a45d982bd041e1b2c5bb800d1fda2c4c03b83810011008e00580030026049a008c007004e008c0298011005600cc879905b04ea00dc7d58086806f17b4024854b0bae02041b5807d0ebe016402d8715080a0b7c852842e80670d1c01940358042395401240338056014c0138007004601240198b0505563eac0438259007900ce0158033006a0ac2019c053002200ac019880d16f900d60298023004e00e400380491e6e02641b5840500c216640324033819a47c41c082ab021a0b3c315865e8057014c0088027004601240038231006603648f890df00720d1c0488041006e021c12a802a806708cc11880530022203400380230092009c02580cf007200cc2a68041061e00d427a8b8909cd01061a3836b00b201942028d390a5200944b1806108e2120c69b4037806e0174022804108e210141788d371e6e33e2019c231000e021c1298033068e0244015836b0089012e11880530022203401380230092001c025808704a600cc01ec347012200f4015805c8067190c18790f306fe08741a280550ade0a94019404b8096181482d404b86060d1c04882511712120c0388e41010900f61a38001010e022c2a5805b0056098c433803680631014040807f1d5e1cdc03e87130ead00460118027009e001c02480670022101406980d9019e118c22c8031010e3eac5c48e4100e22dec6ab803d1ab90046011804900ce101491a8027009e001c008808d0152028c244806300e2355c025888300fd018e5c48087006247c41c08fd310620f0c43d401180ce008c013804f000e0124008806280cf009c003836b00b1018e2028062802348d4406834700ce0c3c87b8fab034200447e94067868e0d341bf898d1fa5018e91a885509062e0479b84891712094c67c80ff00022dcc130809080a7001c0118049004e006c87b80530052195c329864f220a0d7c1ae827504fe18c4183862f01b600b405184012136072c90c85730246021c112831f0a961b62029c01b005e002c00180930c5a0e64029405b80ae01b411f876b0102185c03e40578bde0202018c5270a6e00c42f7836b00c100c62a592530061014e12d8572805f))) (q (q (ReplayFast.packedGroup 4 0x25401a836b00fa14a40124009a20a00440028001000e002413a827f001e0a8415180190056009c293802d005200c400d40298012003c882827504fe0a8c15080190056009c0168527002200140008007006200a2016c5270002001c00880051caa00d400d8029805202e2015c00904ea09fc00782a10032004400085d1000e18ac31f864106ba021c00d800d006e00e2013c00904ea09fc00782a10032009c32f4019a20a004400280010a8e001c03a80890056197c2f685d70eb602041b58747003100ae0158aa30e823e92015c1010585003e004827f220a00ac02f802d0c8200cc00791210a6d00ce0578283220a2a8c49e8359138e2062016c05f005a09fc8828033001e0b0c0678fd2801f003c7d2403380be02bc1419105154624f41ac88190776271c2598088801f09fc88281030066003c3ba403386ba18ac412865e805b09fc882801b154646d489082c3004500ae004827f04ea4414000800700220014013802b006600e400d835d0c620c1c001802d0052100406d8edb01461d6c15881cb0dba08947ac40398072197c31f8057010d00e60028527006b151c1b5804500b2009418484050c7a1cd2019ce551dae149c04d803186d6016401083a9006100ae00880050002151c00482750bae1d6c3a3800701020dac00cd0430031) (ReplayFast.packedGroup 3 0x2bc328800b00360d5c1aa8f5f138e2c14755800e8017002400186510cae02bc1c08aa30396372c005807b002645ec094812f1092031c0934013815e072c551804d00a22c544a484d68017000c55180090702002c0098f412242036a009c00b000602bc0e58aa30012195c1c080010ba201ec02680db101e0144081907d0046003e00a84388017000c55180af039600241c080d322f604c45a084e68007002432b80010ba2001c008800f0032006c001802f0016004c0498127083646d40e38de3145645ea00cc005013210141b5806100ca008424983a90eae1c443a387250ace0c74258400f8022001400080071caa)) (q (ReplayFast.packedGroup 2 0x149c018800b0152070400b400b802200140038001000643dc00d90f304ea002400685ed20b6149c01882831d26002c00f88828017000c749837f21e60a0c40c800904ea43dc00d8001000e0044002800d0bda416c29380311caa04d47e981cd21de45ea004c0030002174400e40038002174400483810006) (ReplayFast.packedGroup 1 0x6b01062e54001800921e60a0c13a90f700363a4c00080070022001400685ed20b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25803 : (runProg 6 (evenMask 217) (s25803,get4 s25803 0) p25803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h79 h84 h90 h96 h98 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s25803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4442 u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z806 u79 79) u112 112),(R (R Z5356 u90 90) u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1871,Z7191,Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R Z192 u84 84),Z4859,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1053,(R Z5515 u96 96),Z1053,Z1053⟩,⟨Z2069,Z7382,Z2069,Z2069⟩,Z3380⟩,⟨⟨(R u71 Z368 71),(R Z5027 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5691 u112 112) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u44 Z2261 44),(R Z7697 u98 98),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3649⟩,⟨⟨Z580,(R Z5202 u90 90),Z580,Z580⟩,⟨(R u127 Z1594 127),Z6906,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2632,Z3861⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4584 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z5379 u90 90) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R Z7240 u98 98),Z1923,Z1923⟩,(R u57 Z2945 57)⟩,⟨⟨Z272,(R (R Z4905 u84 84) u90 90),Z272,Z272⟩,⟨Z1103,(R (R Z5595 u96 96) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z7458,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430⟩,⟨⟨Z436,(R (R (R Z5081 u84 84) u90 90) u112 112),Z436,Z436⟩,⟨Z1341,(R Z5766 u124 124),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z7732,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3696⟩,⟨⟨Z631,(R (R Z5245 u96 96) u124 124),Z631,Z631⟩,⟨Z1718,(R Z6982 u28 28),Z1718,Z1718⟩,Z2661,Z4079⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4761 u84 84) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z5401 u90 90) u112 112) u124 124),Z917,Z917⟩,⟨(R u7 Z1981 7),Z7262,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z314 7),(R Z4944 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5615 u96 96) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2196 44),(R Z7512 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3512⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5124 u84 84) u96 96) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1391,(R Z5797 u112 112),Z1391,Z1391⟩,⟨(R u44 Z2472 44),(R Z7766 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3754⟩,⟨⟨Z683,(R Z5300 u120 120),Z683,Z683⟩,⟨Z1791,Z7042,Z1791,Z1791⟩,Z2683,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4797 u90 90) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5464,Z976,Z976⟩,⟨(R u71 Z2019 71),Z7296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317⟩,⟨⟨(R u7 Z336 7),(R Z4981 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,(R (R Z5644 u96 96) u120 120),Z1183,Z1183⟩,⟨(R u44 Z2244 44),(R Z7635 u98 98),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3570⟩,⟨⟨Z546,(R (R Z5173 u84 84) u112 112),Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6754 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2576,Z7824,Z2576,Z2576⟩,Z3818⟩,⟨⟨(R u7 Z725 7),(R (R Z5337 u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1827 44),Z7127,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2764,(R (R Z4308 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4455 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R Z5363 u90 90),Z811,Z811⟩,⟨Z1894,Z7195,Z1894,Z1894⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z5525 u112 112),Z1062,Z1062⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7434 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R Z5060 u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5715 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2267 44),Z7704,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3665⟩,⟨⟨Z589,(R Z5209 u96 96),Z589,Z589⟩,⟨Z1659,Z6912,Z1659,Z1659⟩,Z2642,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4616 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R Z5386 u90 90),Z877,Z877⟩,⟨Z1931,Z7246,Z1931,Z1931⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,(R Z4921 u90 90),Z290,Z290⟩,⟨(R Z1123 u94 94),(R Z5600 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7465 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447⟩,⟨⟨Z467,(R (R (R Z5086 u84 84) u90 90) u124 124),Z467,Z467⟩,⟨Z1372,(R (R Z5771 u112 112) u120 120),Z1372,Z1372⟩,⟨Z2402,(R (R Z7742 u28 28) u98 98),Z2402,Z2402⟩,Z3726⟩,⟨⟨(R Z646 u79 79),(R Z5265 u120 120),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1729,(R Z6992 u28 28),Z1729,Z1729⟩,Z2667,(R (R Z4161 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z5409 u90 90) u120 120),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z7266 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z318 71),(R Z4948 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5623 u96 96) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,(R Z7529 u28 28),Z2226,Z2226⟩,Z3521⟩,⟨⟨Z515,(R (R Z5135 u84 84) u120 120),Z515,Z515⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5805 u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u57 Z2516 57),(R Z7775 u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5319 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1808,Z7052,Z1808,Z1808⟩,Z2695,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4826 u96 96),Z163,Z163⟩,⟨Z983,(R Z5474 u112 112),Z983,Z983⟩,⟨Z2030,Z7304,Z2030,Z2030⟩,Z3335⟩,⟨⟨(R u7 Z340 7),(R Z4985 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,Z5653,Z1191,Z1191⟩,⟨(R u44 Z2248 44),(R Z7650 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3611⟩,⟨⟨Z551,(R (R Z5180 u84 84) u120 120),Z551,Z551⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6808 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7847,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3826⟩,⟨⟨Z770,(R (R Z5342 u90 90) u96 96),Z770,Z770⟩,⟨(R u44 Z1833 44),(R Z7145 u98 98),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2770 u118 118) u125 125),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4463 u96 96) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5368 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z7204,Z1903,Z1903⟩,Z2897⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4872,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z5566 u112 112),Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z7439,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3415⟩,⟨⟨(R u65 Z418 65),(R (R Z5066 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5741 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7710 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R Z597 u108 108),(R Z5235 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1674 1),Z6935,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2646,(R Z4021 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4733 u84 84),Z35,Z35⟩,⟨Z897,(R Z5391 u90 90),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7250 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,(R Z4935 u124 124),Z294,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5606 u96 96) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7473,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3472⟩,⟨⟨Z479,(R (R Z5115 u84 84) u96 96),Z479,Z479⟩,⟨Z1379,(R Z5777 u124 124),Z1379,Z1379⟩,⟨(R Z2426 u63 63),(R Z7749 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3733⟩,⟨⟨Z652,(R Z5278 u112 112),Z652,Z652⟩,⟨Z1735,(R Z6996 u28 28),Z1735,Z1735⟩,Z2673,Z4211⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4782 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5433 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z7272,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u71 Z325 71),(R Z4966 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z5629 u96 96) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2235,(R (R Z7589 u28 28) u98 98),Z2235,Z2235⟩,Z3545⟩,⟨⟨Z522,(R Z5151 u84 84),Z522,Z522⟩,⟨Z1461,(R (R Z5844 u112 112) u120 120),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z7790,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u7 Z710 7),(R (R Z5327 u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,Z7073,Z1817,Z1817⟩,Z2719,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z178,(R (R Z4835 u96 96) u120 120),Z178,Z178⟩,⟨(R Z994 u28 28),(R Z5504 u124 124),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2044,Z7336,Z2044,Z2044⟩,Z3355⟩,⟨⟨(R u7 Z344 7),(R (R Z4989 u96 96) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,(R Z5665 u112 112),Z1200,Z1200⟩,⟨(R u44 Z2253 44),Z7671,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3633⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6841 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2610 u98 98) u122 122),Z3830⟩,⟨⟨Z779,(R (R Z5346 u90 90) u96 96),Z779,Z779⟩,⟨Z1850,Z7157,Z1850,Z1850⟩,Z2831,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4501 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5375 u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z7233,Z1919,Z1919⟩,(R Z2903 u64 64)⟩,⟨⟨Z268,(R Z4884 u112 112),Z268,Z268⟩,⟨Z1079,(R Z5589 u96 96),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z7451 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R Z5754 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,Z7717,Z2334,Z2334⟩,Z3690⟩,⟨⟨Z621,(R (R Z5240 u96 96) u112 112),Z621,Z621⟩,⟨(R u65 Z1703 65),Z6945,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4751 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z5397 u90 90) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7257 u98 98),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z302 7),(R Z4940 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5611 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7488,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z488,(R (R (R Z5120 u84 84) u96 96) u112 112),Z488,Z488⟩,⟨Z1387,(R Z5783 u120 120),Z1387,Z1387⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7756 u28 28),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3739⟩,⟨⟨Z663,(R Z5292 u112 112),Z663,Z663⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,Z2679,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4790 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5444,Z969,Z969⟩,⟨(R u71 Z2012 71),Z7282,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z332 71),Z4975,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5634 u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2239 u108 108),(R Z7594 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3563⟩,⟨⟨(R Z541 u79 79),(R (R Z5158 u84 84) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1490,(R Z5855 u124 124),Z1490,Z1490⟩,⟨(R u121 Z2548 121),(R Z7806 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R (R Z5333 u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z7119,Z1821,Z1821⟩,(R (R Z2744 u54 54) u61 61),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4842 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1046,(R Z5511 u96 96),Z1046,Z1046⟩,⟨Z2054,(R Z7357 u28 28),Z2054,Z2054⟩,Z3373⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,(R Z5673 u112 112),Z1206,Z1206⟩,⟨(R u44 Z2257 44),(R Z7691 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3642⟩,⟨⟨Z574,(R Z5198 u90 90),Z574,Z574⟩,⟨(R Z1578 u63 63),(R Z6847 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2619,Z3854⟩,⟨⟨Z783,(R (R (R Z5350 u90 90) u96 96) u124 124),Z783,Z783⟩,⟨(R (R Z1865 u98 98) u108 108),Z7177,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z2850 u63 63),(R Z4432 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4443 u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R Z5357 u90 90),(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨Z1874,(R Z7192 u28 28),Z1874,Z1874⟩,(R u127 Z2866 127)⟩,⟨⟨Z194,(R Z4861 u112 112),Z194,Z194⟩,⟨Z1054,(R Z5516 u96 96),Z1054,Z1054⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7413 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3382⟩,⟨⟨(R u71 Z369 71),(R (R Z5040 u112 112) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5695 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2262 44),Z7698,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3651⟩,⟨⟨Z583,(R Z5203 u90 90),Z583,Z583⟩,⟨(R u127 Z1597 127),(R Z6909 u98 98),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2635,Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4593 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5380 u90 90) u124 124),Z859,Z859⟩,⟨Z1924,Z7241,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨Z287,(R (R Z4908 u84 84) u96 96),Z287,Z287⟩,⟨Z1105,(R (R Z5596 u96 96) u124 124),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z7461 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨Z440,(R (R Z5082 u84 84) u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5768 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7739 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z632,(R Z5251 u112 112),Z632,Z632⟩,⟨Z1723,Z6983,Z1723,Z1723⟩,Z2663,Z4083⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4762 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R Z5403 u90 90),Z926,Z926⟩,⟨(R u7 Z1984 7),Z7263,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z4945 u90 90) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5618 u96 96) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2198 44),(R Z7514 u98 98),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3515⟩,⟨⟨Z493,(R (R (R Z5125 u84 84) u96 96) u124 124),Z493,Z493⟩,⟨Z1392,(R Z5798 u112 112),Z1392,Z1392⟩,⟨Z2507,(R Z7768 u28 28),Z2507,Z2507⟩,Z3756⟩,⟨⟨Z689,(R (R Z5314 u90 90) u96 96),Z689,Z689⟩,⟨Z1793,(R Z7043 u28 28),Z1793,Z1793⟩,Z2684,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4807,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z5466 u112 112),Z977,Z977⟩,⟨(R u71 Z2021 71),(R Z7297 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨(R u7 Z337 7),(R Z4982 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,(R (R Z5645 u96 96) u124 124),Z1184,Z1184⟩,⟨(R u44 Z2245 44),Z7636,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3572⟩,⟨⟨Z547,(R (R (R Z5175 u84 84) u112 112) u120 120),Z547,Z547⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6783 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7826,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3821⟩,⟨⟨Z758,(R (R Z5338 u90 90) u124 124),Z758,Z758⟩,⟨(R u44 Z1829 44),(R Z7135 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2766 u118 118) u125 125),(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4459 u96 96) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5364 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z7197,Z1897,Z1897⟩,Z2884⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4869 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5547,Z1064,Z1064⟩,⟨(R (R Z2081 u112 112) u120 120),Z7435,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z5061 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5736 u112 112) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2268 44),(R Z7705 u98 98),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3670⟩,⟨⟨(R Z594 u108 108),(R Z5215 u112 112),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1663 1),Z6916,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2643,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R (R Z5387 u90 90) u120 120),Z879,Z879⟩,⟨Z1937,Z7247,Z1937,Z1937⟩,(R u121 Z2957 121)⟩,⟨⟨Z291,Z4923,Z291,Z291⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5601 u96 96) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,(R Z7467 u98 98),Z2131,Z2131⟩,Z3469⟩,⟨⟨Z470,(R (R Z5102 u84 84) u96 96),Z470,Z470⟩,⟨Z1375,(R (R Z5772 u112 112) u124 124),Z1375,Z1375⟩,⟨(R Z2422 u63 63),(R (R Z7743 u28 28) u98 98),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3727⟩,⟨⟨(R Z647 u79 79),(R Z5270 u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1731,(R (R Z6993 u28 28) u98 98),Z1731,Z1731⟩,Z2668,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z5410 u90 90) u124 124),Z954,Z954⟩,⟨(R u7 Z1992 7),(R Z7267 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4949 u90 90) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5625 u96 96) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2228,(R Z7568 u28 28),Z2228,Z2228⟩,Z3524⟩,⟨⟨Z517,(R (R Z5136 u84 84) u124 124),Z517,Z517⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5809 u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u57 Z2518 57),Z7777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5320 u90 90) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1813,(R Z7058 u28 28),Z1813,Z1813⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4828 u96 96),Z164,Z164⟩,⟨Z986,(R Z5479 u124 124),Z986,Z986⟩,⟨Z2038,Z7306,Z2038,Z2038⟩,Z3351⟩,⟨⟨(R u7 Z341 7),(R Z4986 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5660 u120 120),Z1193,Z1193⟩,⟨(R u44 Z2249 44),(R Z7662 u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3613⟩,⟨⟨(R u44 Z553 44),(R (R Z5181 u84 84) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6829 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2590,Z7848,Z2590,Z2590⟩,Z3827⟩,⟨⟨Z771,(R (R Z5343 u90 90) u96 96),Z771,Z771⟩,⟨Z1834,(R Z7147 u98 98),Z1834,Z1834⟩,(R Z2771 u125 125),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4464 u96 96) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5371 u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R Z7217 u28 28),Z1905,Z1905⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4873 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5582 u124 124),Z1075,Z1075⟩,⟨(R u57 Z2089 57),Z7442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3417⟩,⟨⟨(R u65 Z421 65),(R Z5067 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5744 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7711 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R Z598 u108 108),(R Z5237 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2647,Z4055⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5392 u90 90),Z909,Z909⟩,⟨Z1954,(R Z7252 u28 28),Z1954,Z1954⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z295,(R Z4937 u90 90),Z295,Z295⟩,⟨Z1129,(R Z5608 u96 96),Z1129,Z1129⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z7480,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z481,(R (R Z5117 u84 84) u96 96),Z481,Z481⟩,⟨Z1381,Z5779,Z1381,Z1381⟩,⟨(R u127 Z2439 127),(R Z7752 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3735⟩,⟨⟨Z653,(R Z5282 u120 120),Z653,Z653⟩,⟨Z1736,(R Z6999 u28 28),Z1736,Z1736⟩,Z2675,Z4215⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4786 u90 90) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z966 u84 84),(R Z5434 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z7273,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u71 Z326 71),Z4969,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5630 u96 96) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2236 u108 108),(R Z7590 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3547⟩,⟨⟨Z529,(R Z5152 u84 84),Z529,Z529⟩,⟨Z1484,(R (R Z5845 u112 112) u124 124),Z1484,Z1484⟩,⟨(R u121 Z2542 121),Z7796,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5329 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z7076,Z1818,Z1818⟩,Z2735,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z4836 u96 96) u124 124),Z180,Z180⟩,⟨(R Z996 u28 28),(R (R Z5506 u120 120) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2047,Z7342,Z2047,Z2047⟩,Z3357⟩,⟨⟨(R u71 Z361 71),Z4992,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1201,Z5666,Z1201,Z1201⟩,⟨(R u44 Z2254 44),Z7672,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3635⟩,⟨⟨(R u44 Z561 44),(R Z5193 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6842 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3833⟩,⟨⟨Z780,(R (R Z5347 u90 90) u96 96),Z780,Z780⟩,⟨Z1851,Z7162,Z1851,Z1851⟩,Z2832,(R Z4412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4523,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5376 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,Z7237,Z1920,Z1920⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z269,(R (R Z4886 u112 112) u120 120),Z269,Z269⟩,⟨Z1082,(R Z5590 u96 96),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z7453 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨(R u65 Z428 65),(R (R Z5076 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1293 30),Z5755,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2336,Z7718,Z2336,Z2336⟩,Z3691⟩,⟨⟨Z623,(R Z5241 u96 96),Z623,Z623⟩,⟨(R u65 Z1704 65),Z6957,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z4068⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4752 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5398 u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7258,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z304 7),(R Z4941 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5612 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z7490,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R Z489 u90 90),(R (R Z5121 u84 84) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1388,(R Z5784 u124 124),Z1388,Z1388⟩,⟨(R u44 Z2459 44),(R Z7757 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3750⟩,⟨⟨(R u30 Z669 30),(R Z5293 u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1788,Z7021,Z1788,Z1788⟩,Z2680,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4792 u90 90) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5447 u112 112),Z971,Z971⟩,⟨(R u71 Z2013 71),Z7284,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4977 u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2240 u108 108),(R Z7595 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3564⟩,⟨⟨Z543,(R (R Z5162 u84 84) u120 120),Z543,Z543⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5860 u120 120) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R Z7811 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨(R u7 Z720 7),(R Z5334 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z7120 u98 98),Z1822,Z1822⟩,Z2757,(R (R Z4304 u90 90) u120 120)⟩⟩,⟨⟨⟨Z189,(R Z4847 u124 124),Z189,Z189⟩,⟨Z1047,(R Z5512 u96 96),Z1047,Z1047⟩,⟨Z2055,(R Z7360 u28 28),Z2055,Z2055⟩,Z3375⟩,⟨⟨(R u71 Z365 71),(R Z5018 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5678 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2258 44),(R Z7692 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3644⟩,⟨⟨Z575,(R Z5199 u90 90),Z575,Z575⟩,⟨(R Z1579 u63 63),Z6869,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2620,Z3858⟩,⟨⟨Z784,(R Z5352 u90 90),Z784,Z784⟩,⟨(R (R Z1866 u98 98) u108 108),Z7179,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R Z2851 u63 63),(R Z4434 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4447 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R (R Z5360 u90 90) u120 120),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1879,Z7193,Z1879,Z1879⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z5518 u96 96) u120 120),Z1056,Z1056⟩,⟨(R Z2078 u112 112),Z7418,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3384⟩,⟨⟨(R u71 Z370 71),(R Z5045 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5696 u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2264 44),Z7700,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3661⟩,⟨⟨Z584,(R (R Z5205 u90 90) u120 120),Z584,Z584⟩,⟨(R (R Z1600 u79 79) u96 96),Z6910,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2637,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4595 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5382 u90 90),Z864,Z864⟩,⟨Z1925,Z7242,Z1925,Z1925⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z288,(R Z4912 u84 84),Z288,Z288⟩,⟨Z1108,(R Z5598 u96 96),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z7462 u98 98),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨Z461,(R (R Z5083 u84 84) u90 90),Z461,Z461⟩,⟨(R Z1365 u28 28),(R Z5769 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7740 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3710⟩,⟨⟨Z635,(R Z5261 u112 112),Z635,Z635⟩,⟨Z1724,Z6985,Z1724,Z1724⟩,Z2665,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4768 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R Z5405 u90 90) u120 120),Z938,Z938⟩,⟨(R u7 Z1986 7),Z7264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z316 7),(R Z4946 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5621 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z7515,Z2204,Z2204⟩,Z3517⟩,⟨⟨Z503,(R (R Z5131 u84 84) u112 112),Z503,Z503⟩,⟨Z1393,(R (R Z5799 u112 112) u120 120),Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R Z7769 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R Z699 u94 94),(R Z5317 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1796,Z7044,Z1796,Z1796⟩,Z2685,(R Z4273 u90 90)⟩⟩,⟨⟨⟨Z141,Z4817,Z141,Z141⟩,⟨Z980,Z5468,Z980,Z980⟩,⟨(R u71 Z2022 71),Z7298,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3323⟩,⟨⟨(R u7 Z338 7),(R Z4983 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,(R (R Z5648 u96 96) u124 124),Z1187,Z1187⟩,⟨(R u44 Z2246 44),Z7638,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3606⟩,⟨⟨Z548,(R (R (R Z5176 u84 84) u112 112) u124 124),Z548,Z548⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6795,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7831,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z761,(R (R Z5340 u90 90) u96 96),Z761,Z761⟩,⟨Z1831,Z7140,Z1831,Z1831⟩,(R (R Z2767 u118 118) u125 125),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4460 u96 96) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5365 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z7200,Z1900,Z1900⟩,Z2885⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4870,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z5552 u112 112),Z1067,Z1067⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7436 u98 98),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3412⟩,⟨⟨(R u1 Z398 1),(R Z5063 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),Z5738,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,(R Z7706 u98 98),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R Z595 u108 108),(R Z5222 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u1 Z1666 1),Z6920,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z3898⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4665 u112 112) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5388 u90 90) u124 124),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7248 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨Z292,(R Z4924 u96 96),Z292,Z292⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5604 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z7469,Z2136,Z2136⟩,Z3470⟩,⟨⟨Z473,(R Z5106 u84 84),Z473,Z473⟩,⟨Z1376,Z5774,Z1376,Z1376⟩,⟨Z2423,(R (R Z7746 u28 28) u98 98),Z2423,Z2423⟩,Z3729⟩,⟨⟨(R Z649 u79 79),(R Z5274 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1733,(R Z6994 u28 28),Z1733,Z1733⟩,Z2670,Z4199⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4777 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R Z5413 u90 90) u124 124),Z958,Z958⟩,⟨(R u7 Z1993 7),(R Z7270 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4950 u90 90) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5626 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,(R Z7578 u28 28),Z2230,Z2230⟩,Z3525⟩,⟨⟨Z518,(R Z5148 u84 84),Z518,Z518⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5814 u120 120) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2535 121),Z7780,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5322 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1814,Z7071,Z1814,Z1814⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4278 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4829 u96 96),Z165,Z165⟩,⟨Z989,(R Z5489 u112 112),Z989,Z989⟩,⟨Z2041,(R Z7322 u28 28),Z2041,Z2041⟩,Z3352⟩,⟨⟨(R u7 Z342 7),(R Z4987 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R Z5661 u124 124),Z1195,Z1195⟩,⟨(R u44 Z2250 44),(R Z7666 u98 98),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3620⟩,⟨⟨(R u44 Z555 44),(R (R Z5184 u84 84) u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6839 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3828⟩,⟨⟨Z774,(R (R Z5344 u90 90) u96 96),Z774,Z774⟩,⟨(R u44 Z1836 44),(R Z7151 u98 98),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2825,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5373 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,Z7227,Z1911,Z1911⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z247,(R Z4874 u124 124),Z247,Z247⟩,⟨Z1076,(R (R Z5584 u120 120) u124 124),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z7443,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420⟩,⟨⟨(R u65 Z422 65),(R (R Z5070 u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5745 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7712,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨Z599,(R Z5238 u96 96),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4744 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5394 u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7255 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z296,(R Z4938 u90 90),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5609 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7481,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3475⟩,⟨⟨Z484,(R (R Z5118 u84 84) u96 96),Z484,Z484⟩,⟨Z1384,(R Z5780 u120 120),Z1384,Z1384⟩,⟨(R u127 Z2441 127),(R Z7753 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3737⟩,⟨⟨Z654,(R Z5283 u124 124),Z654,Z654⟩,⟨Z1738,(R Z7000 u28 28),Z1738,Z1738⟩,Z2677,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4787 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5436 u96 96) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z7277,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z328 71),Z4970,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5632 u96 96) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2237 u108 108),(R Z7591 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3548⟩,⟨⟨Z535,(R (R Z5154 u84 84) u120 120),Z535,Z535⟩,⟨Z1485,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1485,Z1485⟩,⟨(R u121 Z2544 121),(R Z7802 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩,⟨⟨(R u7 Z714 7),(R Z5330 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z7081,Z1819,Z1819⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨Z182,Z4839,Z182,Z182⟩,⟨Z1023,(R Z5509 u96 96),Z1023,Z1023⟩,⟨Z2052,(R Z7345 u98 98),Z2052,Z2052⟩,Z3359⟩,⟨⟨(R u71 Z362 71),Z5012,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,Z5668,Z1202,Z1202⟩,⟨(R u44 Z2255 44),Z7673,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3637⟩,⟨⟨(R u44 Z564 44),(R Z5194 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6843 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3835⟩,⟨⟨Z781,(R (R Z5348 u90 90) u96 96),Z781,Z781⟩,⟨Z1854,Z7166,Z1854,Z1854⟩,Z2848,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5377 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,(R Z7238 u28 28),Z1921,Z1921⟩,(R u57 Z2939 57)⟩,⟨⟨Z270,(R (R Z4887 u112 112) u124 124),Z270,Z270⟩,⟨Z1088,(R (R Z5591 u96 96) u112 112),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7454,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R (R Z5079 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R Z5758 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2339,Z7721,Z2339,Z2339⟩,Z3692⟩,⟨⟨Z624,(R Z5242 u96 96),Z624,Z624⟩,⟨(R Z1706 u98 98),(R Z6961 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2659,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4755 u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R Z5399 u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7259,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z305 7),(R Z4942 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5613 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z7491 u28 28),Z2189,Z2189⟩,Z3501⟩,⟨⟨(R Z490 u90 90),(R (R Z5122 u84 84) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1389,(R (R Z5786 u120 120) u124 124),Z1389,Z1389⟩,⟨(R u44 Z2461 44),(R Z7761 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3752⟩,⟨⟨Z679,(R (R Z5295 u112 112) u120 120),Z679,Z679⟩,⟨Z1789,Z7028,Z1789,Z1789⟩,Z2681,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4795 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5452 u124 124),Z973,Z973⟩,⟨(R u71 Z2016 71),Z7286,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z3257 127)⟩,⟨⟨Z334,(R Z4979 u96 96),Z334,Z334⟩,⟨Z1177,(R (R Z5640 u96 96) u120 120),Z1177,Z1177⟩,⟨Z2241,(R Z7596 u28 28),Z2241,Z2241⟩,Z3566⟩,⟨⟨(R Z544 u79 79),(R (R Z5163 u84 84) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5866 u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z7818,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨(R u7 Z722 7),(R Z5335 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1823 44),Z7121,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2758,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4850,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,(R Z5513 u96 96),Z1049,Z1049⟩,⟨Z2056,Z7378,Z2056,Z2056⟩,Z3376⟩,⟨⟨(R u71 Z366 71),(R Z5019 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5680 u112 112),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2259 44),(R Z7695 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3645⟩,⟨⟨Z577,(R Z5200 u90 90),Z577,Z577⟩,⟨Z1590,(R Z6891 u28 28),Z1590,Z1590⟩,Z2623,Z3859⟩,⟨⟨Z795,(R Z5353 u90 90),Z795,Z795⟩,⟨(R (R Z1868 u98 98) u108 108),Z7183,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u127 Z2862 127),(R Z4435 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4451 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5361 u90 90) u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1893,(R Z7194 u98 98),Z1893,Z1893⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R (R Z5519 u96 96) u124 124),Z1058,Z1058⟩,⟨(R Z2079 u120 120),Z7429,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3385⟩,⟨⟨Z387,(R (R Z5057 u84 84) u90 90),Z387,Z387⟩,⟨Z1235,(R (R Z5705 u120 120) u124 124),Z1235,Z1235⟩,⟨(R u44 Z2266 44),Z7703,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3663⟩,⟨⟨Z586,(R (R Z5206 u90 90) u124 124),Z586,Z586⟩,⟨Z1614,Z6911,Z1614,Z1614⟩,Z2640,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4596 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z875,(R (R Z5383 u90 90) u112 112),Z875,Z875⟩,⟨Z1928,Z7243,Z1928,Z1928⟩,(R u121 Z2955 121)⟩,⟨⟨Z289,(R (R Z4914 u84 84) u112 112),Z289,Z289⟩,⟨Z1114,(R Z5599 u96 96),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7463 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨Z462,(R (R (R Z5085 u84 84) u90 90) u120 120),Z462,Z462⟩,⟨Z1369,(R Z5770 u112 112),Z1369,Z1369⟩,⟨Z2401,(R (R Z7741 u28 28) u98 98),Z2401,Z2401⟩,Z3725⟩,⟨⟨Z644,Z5264,Z644,Z644⟩,⟨Z1726,Z6990,Z1726,Z1726⟩,Z2666,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4771 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5406 u90 90) u124 124),Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z7265 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z317 7),(R Z4947 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5622 u96 96) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z7520,Z2207,Z2207⟩,Z3519⟩,⟨⟨Z514,(R Z5132 u84 84),Z514,Z514⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5800 u112 112) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2512 57),(R Z7771 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5318 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1799,Z7051,Z1799,Z1799⟩,Z2686,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4819 u112 112),Z162,Z162⟩,⟨Z982,(R Z5471 u124 124),Z982,Z982⟩,⟨(R u71 Z2023 71),Z7300,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R (R Z4984 u96 96) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1189,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1189,Z1189⟩,⟨(R u44 Z2247 44),Z7641,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3608⟩,⟨⟨(R u44 Z550 44),(R Z5178 u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6796 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7836,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z765,(R (R Z5341 u90 90) u96 96),Z765,Z765⟩,⟨(R u44 Z1832 44),Z7144,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2769 u118 118) u125 125),(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4462 u96 96) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z5366 u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z7201,Z1902,Z1902⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4871,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5555,Z1070,Z1070⟩,⟨Z2083,Z7437,Z2083,Z2083⟩,Z3413⟩,⟨⟨(R u65 Z415 65),(R Z5064 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5740 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,(R Z7707 u98 98),Z2310,Z2310⟩,Z3672⟩,⟨⟨(R Z596 u108 108),Z5225,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4668 u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R (R Z5390 u90 90) u112 112),Z885,Z885⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7249 u28 28) u98 98),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,Z4931,Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5605 u96 96) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2151 44),Z7472,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3471⟩,⟨⟨Z477,(R Z5111 u84 84),Z477,Z477⟩,⟨Z1378,(R Z5776 u120 120),Z1378,Z1378⟩,⟨(R Z2425 u63 63),(R (R Z7747 u28 28) u98 98),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3732⟩,⟨⟨(R Z651 u79 79),(R Z5275 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1734,(R Z6995 u28 28),Z1734,Z1734⟩,Z2671,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4781 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R (R Z5415 u90 90) u120 120) u124 124),Z961,Z961⟩,⟨(R u7 Z1995 7),(R Z7271 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u71 Z322 71),(R Z4953 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5628 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,(R Z7588 u28 28),Z2233,Z2233⟩,Z3534⟩,⟨⟨Z519,(R (R Z5150 u84 84) u112 112),Z519,Z519⟩,⟨Z1447,(R (R Z5841 u112 112) u124 124),Z1447,Z1447⟩,⟨(R u121 Z2538 121),Z7781,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5325 u90 90) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1816,(R Z7072 u28 28),Z1816,Z1816⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4279 u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4831 u96 96) u112 112),Z166,Z166⟩,⟨(R Z992 u28 28),(R (R Z5492 u112 112) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2042,(R Z7333 u28 28),Z2042,Z2042⟩,Z3353⟩,⟨⟨(R u7 Z343 7),(R (R Z4988 u96 96) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5663,Z1197,Z1197⟩,⟨(R u44 Z2252 44),Z7668,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3632⟩,⟨⟨Z557,(R (R Z5185 u84 84) u124 124),Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z6840 u28 28) u98 98),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2608 u118 118) u122 122),Z3829⟩,⟨⟨Z777,(R (R (R Z5345 u90 90) u96 96) u112 112),Z777,Z777⟩,⟨Z1837,Z7153,Z1837,Z1837⟩,Z2826,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4485 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5374 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z7229,Z1914,Z1914⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z267,(R Z4883 u112 112),Z267,Z267⟩,⟨Z1077,(R Z5588 u96 96),Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R Z7448 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3422⟩,⟨⟨(R u65 Z424 65),(R (R Z5074 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5750 u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z7713,Z2332,Z2332⟩,Z3689⟩,⟨⟨Z620,(R Z5239 u96 96),Z620,Z620⟩,⟨(R u65 Z1701 65),Z6943,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4749 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5395 u90 90) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7256 u28 28),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨Z297,(R (R Z4939 u90 90) u96 96),Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R Z5610 u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z7487,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3489⟩,⟨⟨(R Z487 u90 90),(R (R Z5119 u84 84) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1386,(R Z5781 u124 124),Z1386,Z1386⟩,⟨(R u127 Z2444 127),(R Z7754 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3738⟩,⟨⟨Z657,(R Z5289 u120 120),Z657,Z657⟩,⟨Z1765,(R Z7009 u98 98),Z1765,Z1765⟩,Z2678,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4789 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5441 u96 96) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z7278,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z329 71),Z4973,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5633 u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2238 u108 108),(R Z7592 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3550⟩,⟨⟨(R Z540 u79 79),(R (R Z5155 u84 84) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,(R Z5854 u120 120),Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R Z7803 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),(R Z5331 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1820 44),(R Z7097 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2741 u54 54) u61 61),(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z185,Z4840,Z185,Z185⟩,⟨Z1044,(R Z5510 u96 96),Z1044,Z1044⟩,⟨Z2053,Z7346,Z2053,Z2053⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R Z5014 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5670 u124 124),Z1203,Z1203⟩,⟨(R u44 Z2256 44),(R Z7690 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3641⟩,⟨⟨Z573,(R (R Z5195 u90 90) u96 96),Z573,Z573⟩,⟨Z1554,(R Z6846 u28 28),Z1554,Z1554⟩,Z2613,Z3837⟩,⟨⟨Z782,(R (R (R Z5349 u90 90) u96 96) u120 120),Z782,Z782⟩,⟨Z1863,Z7173,Z1863,Z1863⟩,(R Z2849 u63 63),(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4564 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5378 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,Z7239,Z1922,Z1922⟩,(R u57 Z2941 57)⟩,⟨⟨Z271,(R Z4892 u124 124),Z271,Z271⟩,⟨(R Z1099 u54 54),(R Z5592 u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),Z7456,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R u65 Z431 65),(R (R Z5080 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5759 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7725,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3694⟩,⟨⟨Z625,(R (R Z5244 u96 96) u120 120),Z625,Z625⟩,⟨Z1715,Z6980,Z1715,Z1715⟩,Z2660,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4756 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5400 u90 90) u112 112) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z7260,Z1977,Z1977⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z306 7),(R Z4943 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5614 u96 96) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2194 44),Z7510,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3509⟩,⟨⟨(R Z491 u90 90),(R (R Z5123 u84 84) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R Z5796 u112 112),Z1390,Z1390⟩,⟨Z2463,(R Z7762 u28 28),Z2463,Z2463⟩,Z3753⟩,⟨⟨Z680,(R (R Z5296 u112 112) u124 124),Z680,Z680⟩,⟨Z1790,Z7038,Z1790,Z1790⟩,Z2682,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4796 u90 90) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R Z5462 u124 124),Z974,Z974⟩,⟨(R u71 Z2018 71),Z7292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z335 7),(R Z4980 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5641 u96 96) u124 124),Z1182,Z1182⟩,⟨(R u44 Z2243 44),Z7634,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3568⟩,⟨⟨(R Z545 u79 79),(R (R Z5172 u84 84) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6738 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,Z7821,Z2560,Z2560⟩,Z3808⟩,⟨⟨(R u7 Z723 7),(R Z5336 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z7123,Z1825,Z1825⟩,Z2761,(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4852 u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1051,(R (R Z5514 u96 96) u112 112),Z1051,Z1051⟩,⟨Z2057,Z7380,Z2057,Z2057⟩,Z3378⟩,⟨⟨(R u71 Z367 71),(R Z5022 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5687 u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2260 44),(R Z7696 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3647⟩,⟨⟨Z578,(R (R Z5201 u90 90) u112 112),Z578,Z578⟩,⟨(R u127 Z1592 127),Z6902,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2630,Z3860⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5354 u90 90),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R Z1870 u98 98) u108 108),Z7187,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2863,(R Z4439 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25803 ok25803)
