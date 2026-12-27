import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125354527146084) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 9150539935839179931724) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 8781532959386884407304) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 1053936878321745964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 1117018059967430756) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 6789149498030877360148) (lf 14832853197) (lf 14832853197)) (lf 3457357)) (node (node (lf 18143888236557) (lf 8412580088802280210486) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 138002265882646) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 8191246166121964421146) (lf 15504007367) (lf 15504007367)) (lf 819740903416971292)) (node (node (lf 11879637157) (lf 7822320312737077985344) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1103489672657010736) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 936849883469054008) (lf 2056439) (lf 2056439)) (lf 85772108546076))) (node (node (node (lf 7158066364012550996100) (lf 864776898818342940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819754100241744018) (lf 1008922872280514644) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 121510330671253) (lf 8781316788803793485836) (lf 121510330671253) (lf 121510330671253)) (lf 3375389)) (node (node (lf 14027202705) (lf 7822284277342989189172) (lf 14027202705) (lf 14027202705)) (node (lf 12953559221) (lf 134699301388296) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973774) (lf 891797393312530454) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490139)) (node (node (lf 221207) (lf 963870383332311094) (lf 221207) (lf 221207)) (node (lf 8412670172896167502018) (lf 134701314785312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040009) (lf 7305703376888051138596) (lf 2040009) (lf 2040009)) (lf 981884783653765174)) (node (node (lf 1450121) (lf 963875881829974080) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1103496271069052996) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 8191246189211708604484) (lf 8523817079) (lf 8523817079)) (lf 900819991233364022))) (node (node (node (lf 11074183301) (lf 1116978477548830748) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 981902374027870294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060220809414) (lf 738667310608580620) (lf 122060220809414) (lf 122060220809414)) (lf 3457325)) (node (node (lf 99516339658901) (lf 954862084565925940) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819284142) (lf 1130514566271811592) (lf 12819284142) (lf 12819284142)) (node (lf 6778806339) (lf 891817184522125334) (lf 6778806339) (lf 6778806339)) (lf 3441003)) (node (node (lf 11476983971) (lf 1053942376819408950) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1103486373316771876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676941) (lf 936839987864404006) (lf 15906676941) (lf 15906676941)) (lf 1117009265149542484)) (node (node (lf 26941055131661) (lf 1035933474928508992) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 693629111150755848) (lf 14027448519) (lf 14027448519)) (lf 1117028512710705334) (lf 918844285347528776))) (node (node (node (lf 7379382255801213173892) (lf 900814490990870572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1107986675685277862) (lf 9150593986731289870426) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900407449987498068) (lf 6051225691885624573972) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3359035)) (node (node (lf 10268868744) (lf 1053941277307781172) (lf 10268868744) (lf 10268868744)) (node (lf 106115490054320) (lf 1103473178103300116) (lf 106115490054320) (lf 106115490054320)) (node (lf 195719848542244) (lf 738675007189975066) (lf 195719848542244) (lf 195719848542244)) (lf 3219847)) (node (node (lf 11611185285) (lf 116556688949306) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 1130514568285077542) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1076488969238724782) (lf 7305793455477668479024) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1117021359777448042)) (node (node (lf 12819243183) (lf 963880279876485192) (lf 12819243183) (lf 12819243183)) (node (lf 1513271053890756680) (lf 747672310840082440) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1126034063100707004) (lf 1117009266021957716)))) (node (node (node (node (lf 1138821) (lf 126454038773862) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8781541966586139164680) (lf 14698602707) (lf 14698602707)) (lf 3318163)) (node (node (lf 1187975) (lf 1116987274044571692) (lf 1187975) (lf 1187975)) (node (lf 12416622745) (lf 9150639029324633423974) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 792714904183635988) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 9150449851752004452406) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 137999044313114) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 891809487940616224) (lf 16577781959) (lf 16577781959)) (lf 85771236130844)) (node (node (lf 11879637129) (lf 9150485886046581620800) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 1103512762401538096) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056419) (lf 7305793463174249873470) (lf 2056419) (lf 2056419)) (lf 94568201453612))) (node (node (node (lf 4630585349) (lf 8634040082585348653084) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869924) (lf 9150611997831264501844) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002017000365523092) (lf 6051225687487578062860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 10403094675) (lf 864790092018352180) (lf 10403094675) (lf 10403094675)) (node (lf 12685058205) (lf 1130493675550572552) (lf 12685058205) (lf 12685058205)) (node (lf 122610177982670) (lf 96760244731926) (lf 122610177982670) (lf 122610177982670)) (lf 3309923)) (node (node (lf 778263) (lf 1008906379606097974) (lf 778263) (lf 778263)) (node (lf 8412670172895966150788) (lf 138000520839200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 7305793448880598712356) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064887177270)) (node (node (lf 58827831877675) (lf 981890279399964736) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 134703462678598) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800679) (lf 999906875724726340) (lf 8523800679) (lf 8523800679)) (lf 1116992773347541046))) (node (node (node (lf 1122439) (lf 819749694074175532) (lf 1122439) (lf 1122439)) (node (lf 34638441930775) (lf 9150593984532266614870) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951430) (lf 792710506137124876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244337)) (node (node (lf 117110136316053) (lf 963869284760207412) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356162593) (lf 1103503963624030216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 107758045659158) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 900825483422728250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1103490771363348516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 855777393594843178) (lf 1957999) (lf 1957999)) (lf 1008926172627337306)) (node (node (lf 1351104630041640972) (lf 9150639008433912496192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 74772696449032) (lf 14966972619) (lf 14966972619)) (lf 136905708437688) (lf 1026930676404617288))) (node (node (node (lf 1663115) (lf 9150539918246993887276) (lf 1663115) (lf 1663115)) (node (lf 35737953558581) (lf 1026943867859796064) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275482) (lf 7231817312605183361044) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506491)) (node (node (lf 101165338624136) (lf 900819985864540214) (lf 101165338624136) (lf 101165338624136)) (node (lf 13356277955) (lf 1103490770289606676) (lf 13356277955) (lf 13356277955)) (node (lf 15369789637) (lf 6789167515727921758234) (lf 15369789637) (lf 15369789637)) (lf 85772108652572)) (node (node (lf 15369281669) (lf 1117015860944044090) (lf 15369281669) (lf 15369281669)) (node (lf 12101460473106039078920) (lf 1103483075184492586) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974947) (lf 7305766438277950718008) (lf 974947) (lf 974947)) (lf 9329164400)) (node (node (lf 16040452267) (lf 1026930673720262728) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 7231952413996934955016) (lf 123709085556937) (lf 123709085556937)) (lf 1040505) (lf 1053959970750283862)))) (node (node (node (node (lf 1204359) (lf 136349643423864) (lf 1204359) (lf 1204359)) (node (lf 3557187603) (lf 112158642667596) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1071931485487562760) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 1695883) (lf 8486322028001467220020) (lf 1695883) (lf 1695883)) (node (lf 16711688377) (lf 1117019159881777254) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8781478922788425629716) (lf 1826911) (lf 1826911)) (lf 3539285)) (node (node (lf 990895282651873428) (lf 7822338321638029361206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377182403) (lf 1130500273828397082) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 101160975794208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567329038380)) (node (node (lf 12416589989) (lf 7896161332227578953792) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 1103490772705525816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763)) (lf 900818891721736244))) (node (node (node (lf 4630814725) (lf 1008892085954936860) (lf 4630814725) (lf 4630814725)) (node (lf 103915996995749) (lf 9150621005030519259220) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 7231817308207136849932) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 945853788618653843) (lf 8265042163909842763828) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356244535) (lf 1103478674856214536) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095056) (lf 828759092217905174) (lf 123709958095056) (lf 123709958095056)) (lf 3506533)) (node (node (lf 1297089473536073756) (lf 9150611981338590085174) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1468220762355195970) (lf 134703328296992) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9224444023324234498250) (lf 828753596807315494) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 136348770959418)) (node (node (lf 129204227498147) (lf 8486511185782886891584) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 138002265997386) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 999907975236354118) (lf 7986798647) (lf 7986798647)) (lf 128653061865530))) (node (node (node (lf 17716813828) (lf 819749698637578284) (lf 17716813828) (lf 17716813828)) (node (lf 105015777091763) (lf 9150621006130030886998) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 7674674273965792755724) (lf 53332287348809) (lf 53332287348809)) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 1008905281033994292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115691421881) (lf 1103478675124649996) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 114355115524118) (lf 15772475619) (lf 15772475619)) (lf 3539315)) (node (node (lf 55528894341157) (lf 1035933474257109050) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1130517866685792292) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 8781541985277836836906) (lf 69826438324327) (lf 69826438324327)) (lf 119856096591962)) (node (node (lf 130303739076749) (lf 1116998269160849472) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 7010456377123196321800) (lf 16040845519) (lf 16040845519)) (lf 2056413) (lf 954875281389813836))) (node (node (node (lf 1207006483456303108) (lf 1008900882047959084) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1405158271937331252) (lf 1035951068054077536) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 122610245001371) (lf 738671705165398036) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 120407060603027) (lf 1053942375476838454) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 137999715434518) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 8781415875692177211418) (lf 15369543845) (lf 15369543845)) (lf 109961364430920)) (node (node (lf 1368103) (lf 126451354222650) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1130512369530224682) (lf 14027399365) (lf 14027399365)) (node (lf 811059) (lf 7305793459875714990136) (lf 811059) (lf 811059)) (lf 85772107989020)) (node (node (lf 1450033) (lf 1035937872975020104) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 7231979435594699227144) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 991345) (lf 1008926173499752538)))) (node (node (node (node (lf 1597579) (lf 8043645193033766928412) (lf 1597579) (lf 1597579)) (node (lf 12148170915) (lf 9150548947436481200212) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 6051198665889813790732) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 11879456909) (lf 819754096684089396) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 136347898544240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 747682203089190934) (lf 69825364451415) (lf 69825364451415)) (lf 3293529)) (node (node (lf 270363) (lf 954863184077553718) (lf 270363) (lf 270363)) (node (lf 125908377247941) (lf 1130525562596212762) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892553) (lf 104459510726688) (lf 1892553) (lf 1892553)) (lf 1116991672963498036)) (node (node (lf 1515685) (lf 9150539929242110165056) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 1103503966845255736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007269) (lf 936853182003937342) (lf 2007269) (lf 2007269)) (lf 98966247964724))) (node (node (node (lf 13221568645) (lf 1026906485403975708) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 1053958869493825620) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 828739301008474124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863)) (node (node (lf 10182981046450943836164) (lf 918833287546896436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 1103489669972656136) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101296848) (lf 855785088431357974) (lf 15101296848) (lf 15101296848)) (lf 3424615)) (node (node (lf 3422871587) (lf 9150620988537844842550) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 138004682096672) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444022773874507946) (lf 7305793449980110340134) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 105562445430848)) (node (node (lf 1053936882281627786) (lf 1008911878103760960) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132620) (lf 5682263782215928414216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712130743) (lf 1071971067906162768) (lf 16712130743) (lf 16712130743)) (lf 954868684320047168))) (node (node (node (lf 10268778629) (lf 8633941012189639344172) (lf 10268778629) (lf 10268778629)) (node (lf 135802505322663) (lf 1117010363386036310) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 8781505939988143390732) (lf 66526963769429) (lf 66526963769429)) (lf 3359031)) (node (node (lf 7822230220957885309060) (lf 1035926877858742324) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 869299194305118384) (lf 1103496267310956556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442787) (lf 765696601867157530) (lf 15772442787) (lf 15772442787)) (lf 3449251)) (node (node (lf 12148056227) (lf 105561572507706) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 1103478676869480486) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407344877742) (lf 7231979457584931782704) (lf 131407344877742) (lf 131407344877742)) (lf 125353654616164)) (node (node (lf 8707709976289488486540) (lf 954873079682203720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 6494001586253917896712) (lf 62128917192781) (lf 62128917192781)) (lf 2007229) (lf 1008922874964869204))) (node (node (node (lf 112711552835717) (lf 8634112148975479734316) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953526455) (lf 1117015861346893920) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 882786895388737556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490121)) (node (node (lf 981870491076804746) (lf 7379562420672666271798) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 138000520839190) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 8781478926086960513050) (lf 61029808136231) (lf 61029808136231)) (lf 10201653360)) (node (node (lf 12282290339) (lf 128651317035066) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1103512761998884906) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 8781532985775163473976) (lf 2056437) (lf 2056437)) (lf 1026906487148806172)) (node (node (lf 167133284139057) (lf 1117002666804641864) (lf 167133284139057) (lf 167133284139057)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (lf 925761) (lf 1117015863091724384))))) (node (node (node (node (node (lf 548869) (lf 1053968766843306086) (lf 548869) (lf 548869)) (node (lf 11879686289) (lf 9150548943038434689100) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 7674737322161552801800) (lf 14698586323) (lf 14698586323)) (lf 3219847)) (node (node (lf 7527046286980976582794) (lf 1053936879261270060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136901614297241) (lf 125352782200932) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853149) (lf 747678907909849108) (lf 14832853149) (lf 14832853149)) (lf 3244369)) (node (node (lf 15944730714125) (lf 8486367065097252634678) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 16442392598) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 8781541976481743814682) (lf 15504007335) (lf 15504007335)) (lf 1053928084040663068)) (node (node (lf 12416508069) (lf 8043681241621995257920) (lf 12416508069) (lf 12416508069)) (node (lf 129206509478091) (lf 1103490772168654896) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 999900278654959672) (lf 2023651) (lf 2023651)) (lf 810742501127651372))) (node (node (node (lf 872488965) (lf 900805694897848348) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 9150593983432754987092) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 693631310174011404) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925)) (node (node (lf 1543675923) (lf 8265006135112823734324) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 1130488177992351752) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373654) (lf 84668301131798) (lf 123160269373654) (lf 123160269373654)) (lf 3539291)) (node (node (lf 516123) (lf 9150548930943806783542) (lf 516123) (lf 516123)) (node (lf 7822338331541218279556) (lf 137999849668640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136354878750920) (lf 792723700276658212) (lf 136354878750920) (lf 136354878750920)) (lf 1008906381418037302)) (node (node (lf 1515657) (lf 8265123235300205346880) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 134703328460868) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 8781541999571487998020) (lf 8121147495) (lf 8121147495)) (lf 1008906382290452534))) (node (node (node (lf 13221666949) (lf 85770363600924) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424645268) (lf 9150566962934502342742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254830145746) (lf 6789167508031340363788) (lf 135254830145746) (lf 135254830145746)) (lf 3522861)) (node (node (lf 117108525703317) (lf 9150539922645040398388) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581121) (lf 1103496267042521096) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 999903577189629974) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 15235080355) (lf 1116992771199991862) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130507971080994852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 792726998811541546) (lf 15906676909) (lf 15906676909)) (lf 1008923973604081750)) (node (node (lf 24741897609229) (lf 9150620994035402981440) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 738665108095549448) (lf 14966989007) (lf 14966989007)) (lf 2039929) (lf 954873082366558280))) (node (node (node (lf 1155211) (lf 9150485875051465343020) (lf 1155211) (lf 1155211)) (node (lf 1107989974287311014) (lf 1117012562409291866) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12691900407449987481672) (lf 6272586620770541846548) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3391803)) (node (node (lf 12349284500) (lf 1116991671688364084) (lf 12349284500) (lf 12349284500)) (node (lf 4765294659) (lf 1103478675661520916) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 6272640667264605274138) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 15369347237) (lf 117655261069370) (lf 15369347237) (lf 15369347237)) (node (lf 12101424440460528091144) (lf 1103496269055787046) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584210993) (lf 882802289893998640) (lf 7584210993) (lf 7584210993)) (lf 128652189614186)) (node (node (lf 16040468655) (lf 1008916275210747976) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 6494019600652427411464) (lf 114912858317001) (lf 114912858317001)) (lf 8523800671) (lf 116558434123860)))) (node (node (node (node (lf 1204357) (lf 128653062029418) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 1035940071998275660) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 936823495189987336) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 1433745) (lf 7527091336166825705524) (lf 1433745) (lf 1433745)) (node (lf 16711622837) (lf 1053968765098475622) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 7231952420594004721684) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 86322065875085) (lf 864791192469504054) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 1130493676758532122) (lf 117111478853827) (lf 117111478853827)) (node (lf 15503777959) (lf 96762929217568) (lf 15503777959) (lf 15503777959)) (lf 819749699509993516)) (node (node (lf 1450151) (lf 900825487046672448) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 1103486374658949176) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 7674728344649111994430) (lf 2056403) (lf 2056403)) (lf 94568201568300))) (node (node (node (lf 1409392645) (lf 963856089681149980) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112869908) (lf 1026937271729553492) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098999269653250196) (lf 6272586616372495335436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211553)) (node (node (lf 12013707411) (lf 9150449850652492824628) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 1103473177297993736) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 828753594659684374) (lf 1843297) (lf 1843297)) (lf 3375461)) (node (node (lf 778303) (lf 9150593966940080570422) (lf 778303) (lf 778303)) (node (lf 8412670172896167501956) (lf 134702522892320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 891802892078989348) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116992772475125814)) (node (node (lf 1342104577746755618) (lf 9150566950839874437184) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 114912724082885) (lf 1103512763877933126) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800663) (lf 1071964470836396100) (lf 8523800663) (lf 8523800663)) (lf 100065759707190))) (node (node (node (lf 1368199) (lf 7084369473998944649260) (lf 1368199) (lf 1368199)) (node (lf 31339772698647) (lf 1008923972731666518) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 7231952416195958210572) (lf 53332287348821) (lf 53332287348821)) (lf 3309873)) (node (node (lf 117108525670533) (lf 981883682330198068) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592289) (lf 1103512759717183496) (lf 4362592289) (lf 4362592289)) (node (lf 15772459235) (lf 1071964470836232214) (lf 15772459235) (lf 15772459235)) (lf 3391859)) (node (node (lf 1351717) (lf 954868679756480570) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130512369127571492) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 8781505956480817807402) (lf 62129856929895) (lf 62129856929895)) (lf 1053962168901124186)) (node (node (lf 97318390292645) (lf 1053947874377547840) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6051225685288554807304) (lf 16040714443) (lf 16040714443)) (lf 2056427) (lf 109961364242504))) (node (node (node (lf 1155085) (lf 963864885774172204) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 9150612004428334268512) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 7305604288900155785236) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522875)) (node (node (lf 1269787) (lf 954863182198292534) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 137999044263958) (lf 13624713411) (lf 13624713411)) (node (lf 15369789605) (lf 7010528444612839030810) (lf 15369789605) (lf 15369789605)) (lf 94568201674796)) (node (node (lf 99517413499013) (lf 123153758814266) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1130504672948715562) (lf 114912455614661) (lf 114912455614661)) (node (lf 974931) (lf 855785090176237624) (lf 974931) (lf 974931)) (lf 136348771008632)) (node (node (lf 12819226791) (lf 9150611991234194735176) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 7305739390291907379208) (lf 114912724066449) (lf 114912724066449)) (lf 1040497) (lf 117657945636950)))) (node (node (node (node (lf 1597575) (lf 819740901605031964) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 1117004866230616140) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 666609712141336588) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 1695919) (lf 8633895980591412068404) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 1117021358502314090) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034775) (lf 882786896731209748) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 990895282651873420) (lf 918834387058524214) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 1130504671874973722) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999717) (lf 1071957873766367264) (lf 16711999717) (lf 16711999717)) (lf 1116987274916986924)) (node (node (lf 11879620745) (lf 8043735284817523802176) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 1103492971728814136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 891817185730150462) (lf 1728691) (lf 1728691)) (lf 963869286505037876))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 103915996995733) (lf 1035944470984310868) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 8191048000041778364428) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 1220629) (lf 900818889037381684) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 1103483072902791176) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101313244) (lf 855780690384781334) (lf 15101313244) (lf 15101313244)) (lf 3539301)) (node (node (lf 2617548835) (lf 1026920779055136822) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558448218178) (lf 138002265882656) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224444023324234498218) (lf 7305766428382346068006) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 105562176880704)) (node (node (lf 783720904639398026) (lf 8634085138372831739968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 134704133767248) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 1071965570348023878) (lf 7986667575) (lf 7986667575)) (lf 10201464890))) (node (node (node (lf 145140366778372) (lf 864785690750566444) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015777091751) (lf 1035945570495938646) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 8781478918390379118604) (lf 66526963769431) (lf 66526963769431)) (lf 3473717)) (node (node (lf 7822230220957885309074) (lf 1026919678603984948) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115691421873) (lf 1130507969470382092) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 1071971067906097174) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 55528894275589) (lf 1053947873035026490) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 134701180977188) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994831) (lf 7305739412282139934768) (lf 131407411994831) (lf 131407411994831)) (lf 123154631360608)) (node (node (lf 6936768500368374268044) (lf 918844282663174216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 693629115311538184) (lf 1712209) (lf 1712209)) (lf 2056381) (lf 1008918476918358092))) (node (node (node (lf 1207006484530044932) (lf 9150593961442522431532) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1405189058732695606) (lf 9150639026026098540640) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 765693303332274196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293511)) (node (node (lf 85772310036618) (lf 100063074795574) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161600707) (lf 137999849668630) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 792718202718519322) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 109961364463688)) (node (node (lf 161631833481250) (lf 126452293746746) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912455598217) (lf 1130514568553513002) (lf 114912455598217) (lf 114912455598217)) (node (lf 679987) (lf 7453367412465659838520) (lf 679987) (lf 679987)) (lf 864776900563173404)) (node (node (lf 62126769446957) (lf 1035937873914544200) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 7305766411889671651336) (lf 941365585509941392) (lf 941365585509941392)) (lf 991329) (lf 119856969007194)))) (node (node (node (node (lf 1335443) (lf 8265006121918684200988) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 963886876946251860) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 6272559594774731063308) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 14026940557) (lf 1053941275965210676) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 1103458883646619656) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 765696601867108374) (lf 123710025195735) (lf 123710025195735)) (lf 3359067)) (node (node (lf 270359) (lf 9150539923744552026166) (lf 270359) (lf 270359)) (node (lf 117111747289221) (lf 1130534358689366042) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711983305) (lf 1071965570347876384) (lf 16711983305) (lf 16711983305)) (lf 918834388870463542)) (node (node (lf 1351817) (lf 954868682575216704) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 1103512762938409016) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 1071961172301512766) (lf 2007253) (lf 2007253)) (lf 1116991673835913268))) (node (node (node (lf 10000375941) (lf 1035913683719208988) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 1117009263874408532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 855760899175350284) (lf 122609976631495) (lf 122609976631495)) (lf 3162411)) (node (node (lf 99516071190675) (lf 9150503893848021368884) (lf 99516071190675) (lf 99516071190675)) (node (lf 12886466742) (lf 1130511267736879112) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 891813885987192854) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 11476967587) (lf 1035927978309894198) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1103473179177041956) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726117) (lf 7674728331454972461094) (lf 15906726117) (lf 15906726117)) (lf 112159515082828)) (node (node (lf 1053937981793255562) (lf 1026926275673751616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854107422429315212) (lf 6789068426640514777096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975) (lf 105563317731392))) (node (node (node (lf 13490004101) (lf 864785693971841068) (lf 13490004101) (lf 13490004101)) (node (lf 855785096552530086) (lf 117656200806486) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865737) (lf 8781532961585907662860) (lf 66526426865737) (lf 66526426865737)) (lf 3211577)) (node (node (lf 47832446984211) (lf 9150620987438333214772) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624304824) (lf 134699570364428) (lf 106115624304824) (lf 106115624304824)) (node (lf 8634112179769926238370) (lf 792718200034033690) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473785)) (node (node (lf 15369281699) (lf 109959619084346) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1130507971215212582) (lf 44535120437257) (lf 44535120437257)) (node (lf 1076488969238724782) (lf 7305766433879904206896) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1117018061242564708)) (node (node (lf 8707709974640019669132) (lf 9150539933640156676168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 7231871349203642138632) (lf 62128917192777) (lf 62128917192777)) (lf 1941725) (lf 1026937273474383956))) (node (node (node (lf 112711552966797) (lf 1035922479812231212) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719513) (lf 1035953266137808996) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956382669815962) (lf 1071938082556870676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 119857170497674) (lf 7527136373262611120182) (lf 119857170497674) (lf 119857170497674)) (node (lf 8338874188302428700867) (lf 134702522892310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 7231979445490303877146) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 136349643530360)) (node (node (lf 12282355879) (lf 136347495825466) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 1103483075587145776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 891813887195267128) (lf 2007267) (lf 2007267)) (lf 1035913686403563548)) (node (node (lf 1369155863667154988) (lf 109959619412040) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5839167571) (lf 7674728314962298044424) (lf 5839167571) (lf 5839167571)) (lf 794689) (lf 123155503890528))))) (node (node (node (node (node (lf 548899) (lf 126454038659174) (lf 548899) (lf 548899)) (node (lf 12953460881) (lf 9150593979034708475980) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 891787498916200456) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 7527046286980775231620) (lf 1116987273641852972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 1117018060370149476) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 6789167512429386874900) (lf 15101305045) (lf 15101305045)) (lf 3342673)) (node (node (lf 18143888187405) (lf 8633941017687197483062) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 138003608223766) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 999883785980543002) (lf 16040911047) (lf 16040911047)) (lf 85771236016156)) (node (node (lf 1368229) (lf 8265042170506912530496) (lf 1368229) (lf 1368229)) (node (lf 120410282221763) (lf 1103496269726875696) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1071957873766629432) (lf 2023635) (lf 2023635)) (lf 900814493675225132))) (node (node (node (lf 1409359877) (lf 9150485866255372320796) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 1008922873220038740) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 76967961608204) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490077)) (node (node (lf 1812111379) (lf 8486367063997741006900) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 134699301470216) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373646) (lf 999883785980035094) (lf 123160269373646) (lf 123160269373646)) (lf 3318163)) (node (node (lf 778267) (lf 963870384271835190) (lf 778267) (lf 778267)) (node (lf 8412634141899923931268) (lf 138000118136864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 8781478931584518651940) (lf 1925227) (lf 1925227)) (lf 1026920779927552054)) (node (node (lf 828759099600830600) (lf 8412697187890150195264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104460) (lf 1130514570432561222) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 936856480538820676) (lf 8121147479) (lf 8121147479)) (lf 1026920780799967286))) (node (node (node (lf 13221798021) (lf 1116978477951549468) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8634085150467459645526) (lf 1499191) (lf 1499191)) (node (lf 135254360342726) (lf 7010528436916257636364) (lf 135254360342726) (lf 135254360342726)) (lf 3178801)) (node (node (lf 99516071190661) (lf 954862085505450036) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356228145) (lf 1130517864806744072) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913024067) (lf 1071961172301299734) (lf 6913024067) (lf 6913024067)) (lf 3285391)) (node (node (lf 12013887651) (lf 100064014762038) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1103489671851704356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906480301) (lf 7010591503803715354666) (lf 15906480301) (lf 15906480301)) (lf 1053959969877868630)) (node (node (lf 26941055082509) (lf 1035933475868033088) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 792708304429301768) (lf 16040730831) (lf 16040730831)) (lf 8120901689) (lf 963880281621315656))) (node (node (node (lf 1269899) (lf 900814491930394668) (lf 1269899) (lf 1269899)) (node (lf 1107989974220161190) (lf 119855224062042) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 6493947549655459119124) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 101165338624136) (lf 98964503134260) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033730115) (lf 1103486372243030036) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 8191102050933888303130) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 12148056197) (lf 117656200593466) (lf 12148056197) (lf 12148056197)) (node (lf 12101460469257547055112) (lf 134701315194918) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856716849) (lf 891809489148756016) (lf 62129856716849) (lf 62129856716849)) (lf 136348770959472)) (node (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7305703361494888349704) (lf 123709085573325) (lf 123709085573325)) (lf 69826438225983) (lf 981902376712224854)))) (node (node (node (node (lf 1335429) (lf 136349643374704) (lf 1335429) (lf 1335429)) (node (lf 3959857203) (lf 1035940072937799756) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8191291192222633558024) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 1695889) (lf 7822239241346715402292) (lf 1695889) (lf 1695889)) (node (lf 136901614280857) (lf 1117019159479058534) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832803997) (lf 7674674278363839266836) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 846763051944411276) (lf 900819988549009462) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289283) (lf 1130494776270176282) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 891813885987192864) (lf 127008828350631) (lf 127008828350631)) (lf 1035922481624170540)) (node (node (lf 1515687) (lf 7822338327135587500096) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 1130507972423172152) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056371) (lf 882809986475393086) (lf 2056371) (lf 2056371)) (lf 819754098428919860))) (node (node (node (lf 2483134469) (lf 9150548916650155622428) (lf 2483134469) (lf 2483134469)) (node (lf 1387137825643986964) (lf 8634112170965712289876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 6789095450437302304780) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 14161191059) (lf 864790092957876276) (lf 14161191059) (lf 14161191059)) (node (lf 864795044384964764) (lf 1103475376321282056) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690018337) (lf 891803990382395414) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 4362346525) (lf 1008906380545622070) (lf 4362346525) (lf 4362346525)) (node (lf 47833655337027) (lf 134702925594656) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 7010528451209908797478) (lf 131407411962059) (lf 131407411962059)) (lf 100064887291958)) (node (node (lf 1342130966025822242) (lf 981890280339488832) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 114912724082829) (lf 1103496271471706186) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 936857580050448454) (lf 8523800631) (lf 8523800631)) (lf 109961363914810))) (node (node (node (lf 1630343) (lf 819749697698054188) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 1026938370301657174) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7305739392490930634764) (lf 48934106603593) (lf 48934106603593)) (lf 3375413)) (node (node (lf 117110136348821) (lf 1008905280094470196) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953509409) (lf 1130493675819008012) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789635) (lf 108857557303318) (lf 15369789635) (lf 15369789635)) (lf 3473779)) (node (node (lf 29140078338083) (lf 963875879145439290) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 1130514568150859812) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 7305793452179133595690) (lf 69826572574827) (lf 69826572574827)) (lf 119856096477274)) (node (node (lf 103915460059301) (lf 1116998268758130752) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 6272586614173472079880) (lf 14966972615) (lf 14966972615)) (lf 2056411) (lf 1117002668952191048))) (node (node (node (lf 42334217805837) (lf 9150548925446248644652) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 1026943868799320160) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610245066955) (lf 693635712381304852) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1026920777309962294) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 16441933846) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 765696604954247194) (lf 15906676933) (lf 15906676933)) (lf 98966248185908)) (node (node (lf 125905692565637) (lf 125352782102586) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 1130507971483648042) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 8191210153817619808312) (lf 974899) (lf 974899)) (lf 774704908015599644)) (node (node (lf 16040452263) (lf 1026930674659786824) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 828737104132898824) (lf 123709085556881) (lf 123709085556881)) (lf 1040481) (lf 1117010365533585494)))) (node (node (node (node (lf 1204363) (lf 819740902544556060) (lf 1204363) (lf 1204363)) (node (lf 3959840787) (lf 8634040113371674230868) (lf 3959840787) (lf 3959840787)) (node (lf 1531272257522516036) (lf 5682263784414951669772) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326217)) (node (node (lf 927837190414745734) (lf 819754095744565300) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16711622809) (lf 128651317084266) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 891794095985967124) (lf 69825498701915) (lf 69825498701915)) (lf 3227993)) (node (node (lf 8117414155484147122316) (lf 9150503894947532996662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 1130507970409906202) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 882809985133166624) (lf 1892581) (lf 1892581)) (lf 94567329153068)) (node (node (lf 1450149) (lf 8265096213702441074752) (lf 1450149) (lf 1450149)) (node (lf 8634058124478226456714) (lf 1103496270263746616) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224480056518695862450) (lf 8781541996272953114686) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026919681288339508))) (node (node (node (lf 10000343173) (lf 1008892086894460956) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 1053958868554301524) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 738667307118886924) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 46732801187861) (lf 9150485879449511854132) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 1103486371437723656) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095056) (lf 891809487940616214) (lf 123709958095056) (lf 123709958095056)) (lf 3359079)) (node (node (lf 2885984291) (lf 8634112154473037873206) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 16442392608) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224444023324234301610) (lf 8191210143922015158310) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1116998270033264704)) (node (node (lf 8633859947400709554314) (lf 1008911877164236864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 1103512764549021776) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 999910174259609674) (lf 16712130791) (lf 16712130791)) (lf 136349643374650))) (node (node (node (lf 145140366778372) (lf 1053936877918699564) (lf 145140366778372) (lf 145140366778372)) (node (lf 135802505339063) (lf 9150639020528540401750) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 7231979437793722482700) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 7822230218758660702340) (lf 1026919679543509044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115691389105) (lf 1103489670241091596) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 130849266401302) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 105560632983610) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1103512761596231716) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411994799) (lf 828759094365454384) (lf 131407411994799) (lf 131407411994799)) (lf 1117015862219309152)) (node (node (lf 8707709976289488486564) (lf 9150503904843137646664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 6272631650169745866760) (lf 53331750395977) (lf 53331750395977)) (lf 2007277) (lf 112160387498060))) (node (node (node (lf 112711552868493) (lf 1008900882987483180) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288719541) (lf 1117015860944175200) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 828743699054985236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408201)) (node (node (lf 981870491076804746) (lf 1116992771199549494) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 138000118136854) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 828746999737548826) (lf 1892455) (lf 1892455)) (lf 125354527252580)) (node (node (lf 161635054706722) (lf 128650377510970) (lf 161635054706722) (lf 161635054706722)) (node (lf 13490495625) (lf 1103496269324222506) (lf 13490495625) (lf 13490495625)) (node (lf 1666396739890462770) (lf 7674728341350577111096) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900805697582202908)) (node (node (lf 167130062790700) (lf 1053952271484534856) (lf 167130062790700) (lf 167130062790700)) (node (lf 1008921229322158224) (lf 7674701293364533772296) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991297) (lf 1035951069798908000)))) (node (node (node (node (lf 1597587) (lf 864776897878818844) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 9150566961834990714964) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785941) (lf 6789068428839538032652) (lf 121510330785941) (lf 121510330785941)) (lf 3195157)) (node (node (lf 11879456905) (lf 98964502691892) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814563866) (lf 1130480481410842632) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 792718200033984534) (lf 123710025195727) (lf 123710025195727)) (lf 3391835)) (node (node (lf 516129) (lf 954863185017077814) (lf 516129) (lf 516129)) (node (lf 125907840311429) (lf 134701180551200) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040037) (lf 7305676355290286866468) (lf 2040037) (lf 2040037)) (lf 954863185889493046)) (node (node (lf 12416589961) (lf 8043744292016778559552) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 134702925807678) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 7674737355146901635140) (lf 2007221) (lf 2007221)) (lf 98966248079412))) (node (node (node (lf 11074117765) (lf 1053928082228723740) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 116556689178708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 882782497342226444) (lf 135804653068487) (lf 135804653068487)) (lf 3195179)) (node (node (lf 117108257235091) (lf 918833288486420532) (lf 117108257235091) (lf 117108257235091)) (node (lf 12886466734) (lf 1103490769484300296) (lf 12886466734) (lf 12886466734)) (node (lf 6913040483) (lf 936849882931986454) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 12013838499) (lf 1053942375879884854) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1103478676735262756) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726093) (lf 882796792335859750) (lf 15906726093) (lf 15906726093)) (lf 1117004867103031372)) (node (node (lf 1417261) (lf 9150611986836148224064) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 7305577260705321746440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781943) (lf 1116998270905679936))) (node (node (node (lf 10268844169) (lf 9150449846254446313516) (lf 10268844169) (lf 10268844169)) (node (lf 9076653869361651925158) (lf 1117010363788755030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 693635708220522516) (lf 66526963769417) (lf 66526963769417)) (lf 3277113)) (node (node (lf 5838921751) (lf 1035926878798266420) (lf 5838921751) (lf 5838921751)) (node (lf 106115624304816) (lf 134700106776596) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 828746997589868570) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 99517413499043) (lf 954875276826345530) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 1103489671985922086) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344681134) (lf 855780692129726512) (lf 131407344681134) (lf 131407344681134)) (lf 125353654730852)) (node (node (lf 8707709976289488437388) (lf 954873080621727816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513262256791060552) (lf 7305658325498614562824) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1941693) (lf 1035944472729141332))) (node (node (node (lf 6346382602072256233604) (lf 9150620983040286703660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136902151184567) (lf 1035953267077333092) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 6789140490831622602772) (lf 15101305051) (lf 15101305051)) (lf 3195211)) (node (node (lf 1286173) (lf 7822284278442500816950) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 134702925594646) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 855768597501820954) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10201653374)) (node (node (lf 15503646887) (lf 8456634426) (lf 15503646887) (lf 15503646887)) (node (lf 1486246156249423938) (lf 1103486374122078256) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2007251) (lf 8191246182614638837816) (lf 2007251) (lf 2007251)) (lf 85772108431388)) (node (node (lf 11879702701) (lf 1117002667207360584) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 882780299661443080) (lf 6107603027) (lf 6107603027)) (lf 3162371) (lf 125354527031396))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1117019161626607718) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 864788446912544912) (lf 1026932872743518284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 1187979) (lf 94566456623148) (lf 1187979) (lf 1187979)) (node (lf 136902151184565) (lf 1053968764158951526) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 6789194534027151147028) (lf 15101305037) (lf 15101305037)) (lf 3375445)) (node (node (lf 1279039888305635348) (lf 864791191529979958) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530236715013) (lf 138004682096662) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040911015) (lf 828753594659684384) (lf 16040911015) (lf 16040911015)) (lf 1116978478823964700)) (node (node (lf 12416589991) (lf 900825486107148352) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 134701986283568) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 8781650079365475319864) (lf 2023603) (lf 2023603)) (lf 954857689203769388))) (node (node (node (lf 2483101701) (lf 900805695837372444) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 1026937270790029396) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 765688905285681164) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522845)) (node (node (lf 1812127763) (lf 8633941016587685855284) (lf 1812127763) (lf 1812127763)) (node (lf 12685058221) (lf 1103472077786349576) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340878) (lf 90162369658902) (lf 123160269340878) (lf 123160269340878)) (lf 3514795)) (node (node (lf 516119) (lf 981884782781349942) (lf 516119) (lf 516119)) (node (lf 8412670170696942895236) (lf 134701985955872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 855774095059959844) (lf 61030076604459) (lf 61030076604459)) (lf 1053942377691824182)) (node (node (lf 1400875) (lf 8486484164185122619456) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 1103496271203270726) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 8191291225207982391364) (lf 8121147447) (lf 8121147447)) (lf 100065759592502))) (node (node (node (lf 7231862348606289805445) (lf 9150395803058917769260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638441930791) (lf 1008923971792142422) (lf 34638441930791) (lf 34638441930791)) (node (lf 135254830145734) (lf 765688908372852748) (lf 135254830145734) (lf 135254830145734)) (lf 3211569)) (node (node (lf 117108257235077) (lf 963869283820683316) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356228129) (lf 134699301928968) (lf 35738356228129) (lf 35738356228129)) (node (lf 106993846205060452603936802) (lf 891820483057057814) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3482023)) (node (node (lf 15235113123) (lf 1116992771602710582) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1130511269615927332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1067481769849749676) (lf 7231952432688632627242) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 117657073336406)) (node (node (lf 1351106279510458404) (lf 1053947873438023744) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 891787497707847688) (lf 13893198023) (lf 13893198023)) (lf 1693419988264353848) (lf 1008916277895102536))) (node (node (node (lf 1400971) (lf 954857686519414828) (lf 1400971) (lf 1400971)) (node (lf 1515577) (lf 1117012562812010586) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275530) (lf 6789095454835348815892) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473723)) (node (node (lf 12349284488) (lf 1116991672091082804) (lf 12349284488) (lf 12349284488)) (node (lf 5033746499) (lf 1130507970007253012) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 6494019610548032061466) (lf 195719848296484) (lf 195719848296484)) (lf 3383707)) (node (node (lf 15369412773) (lf 123152819290170) (lf 15369412773) (lf 15369412773)) (node (lf 12101460473106039095304) (lf 1103512761730449446) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7583965233) (lf 7231979461982978293816) (lf 7583965233) (lf 7583965233)) (lf 9060728944)) (node (node (lf 12819226795) (lf 1008916276150272072) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 7453277314084833198088) (lf 123709085573321) (lf 123709085573321)) (lf 14093884494345342271550) (lf 1008923974476496982)))) (node (node (node (node (lf 1597573) (lf 10201579632) (lf 1597573) (lf 1597573)) (node (lf 3557187619) (lf 1117004865827897420) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 999873890375893000) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 1433739) (lf 8264961099116549947444) (lf 1433739) (lf 1433739)) (node (lf 12953526425) (lf 126452293828710) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 828743701202665492) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 900819989488533558) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 1130496975293464602) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 936849882931986464) (lf 135805189808295) (lf 135805189808295)) (lf 1053936880133685292)) (node (node (lf 1368201) (lf 9150503900445091135552) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 1103489673193881656) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 8781532989073698357310) (lf 1859795) (lf 1859795)) (lf 864790094702706740))) (node (node (node (lf 4630618117) (lf 963856090620674076) (lf 4630618117) (lf 4630618117)) (node (lf 1387139475112755220) (lf 1035944470044786772) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106587159) (lf 7010456379322219577356) (lf 48934106587159) (lf 48934106587159)) (lf 3195173)) (node (node (lf 14161240211) (lf 7822320306140008218676) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1130496974085505032) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 855777391849848854) (lf 6510338081) (lf 6510338081)) (lf 3457381)) (node (node (lf 53330676293661) (lf 1026920778115612726) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 138001460477984) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 7305739406784581795878) (lf 131407411765419) (lf 131407411765419)) (lf 9329049658)) (node (node (lf 1342130966965346338) (lf 8412724209487914467392) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 112713566560397) (lf 134703731114058) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 8191291226307494019142) (lf 7986798679) (lf 7986798679)) (lf 123155503644730))) (node (node (node (lf 1122313) (lf 9150404810258172526636) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 1035945569556414550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 7453313345080875483148) (lf 66526426882133) (lf 66526426882133)) (lf 3391797)) (node (node (lf 117110136283269) (lf 9150593965840568942644) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543153) (lf 1103473177566429196) (lf 4362543153) (lf 4362543153)) (node (lf 15369789603) (lf 1071965570347876374) (lf 15369789603) (lf 15369789603)) (lf 3506547)) (node (node (lf 29140078338053) (lf 1026926274868150330) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 1103496268921569316) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 891806190613872682) (lf 69826572574823) (lf 69826572574823)) (lf 1117012563684425818)) (node (node (lf 95119232770189) (lf 105561572900928) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 6493947543058389352456) (lf 16040714439) (lf 16040714439)) (lf 2056429) (lf 109961364357192))) (node (node (node (lf 1206988891270258692) (lf 963864886713696300) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 66524816023605) (lf 1035951067114553440) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245066907) (lf 8781343814799604269076) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 50031738707987) (lf 1035927976698921014) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 16844587030) (lf 15235326147) (lf 15235326147)) (node (lf 15906676901) (lf 8191120065332397817882) (lf 15906676901) (lf 15906676901)) (lf 10201686074)) (node (node (lf 8412526040113556504708) (lf 1053968763756265530) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1103490771766001706) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 8781505964177399201848) (lf 811091) (lf 811091)) (lf 810733705034629148)) (node (node (lf 16040583343) (lf 8634112164368642523208) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 8781478916191355863048) (lf 123709085524113) (lf 123709085524113)) (lf 1040449) (lf 117657945751638)))) (node (node (node (node (lf 1335435) (lf 85770363158556) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 963886876006727764) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 666609712812425228) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178765)) (node (node (lf 9731940489) (lf 9150404814656219037748) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 1117021358905032810) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 738675003700232214) (lf 69825498701911) (lf 69825498701911)) (lf 3277145)) (node (node (lf 990895282651824268) (lf 918834387998048310) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111478853765) (lf 1130514567479771162) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040039) (lf 891817184522125344) (lf 2040039) (lf 2040039)) (lf 98965375549492)) (node (node (lf 12416491657) (lf 954868681635692608) (lf 12416491657) (lf 12416491657)) (node (lf 8634058123378647646346) (lf 134702523154488) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040053) (lf 909831584239665214) (lf 2040053) (lf 2040053)) (lf 1035926880543096884))) (node (node (node (lf 11074084997) (lf 1026906484464451612) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447573) (lf 9150639019429028773972) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 765688905285763084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260711)) (node (node (lf 10182836931262867980292) (lf 900818889976905780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705591) (lf 1130507969201946632) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313232) (lf 96762929217558) (lf 15101313232) (lf 15101313232)) (lf 3408231)) (node (node (lf 2886000675) (lf 1035927977370370102) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 138003608223776) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224435015574619766954) (lf 8781505954281794551846) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 105562176995392)) (node (node (lf 1053937981860438154) (lf 9150593972437638709312) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898132676) (lf 134706147213400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130775) (lf 999913472794493008) (lf 16712130775) (lf 16712130775)) (lf 10201579578))) (node (node (node (lf 17717329929) (lf 94566456180780) (lf 17717329929) (lf 17717329929)) (node (lf 105015642841255) (lf 1053959969005453398) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 855760900920426508) (lf 53332287332425) (lf 53332287332425)) (lf 3522869)) (node (node (lf 7822230220957683957892) (lf 8634112153373526245428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115557171377) (lf 1103490769752735756) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 738675003700281370) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 11611185315) (lf 1116998268757737530) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1130496976098770982) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407344877774) (lf 8781478938181588418608) (lf 131407344877774) (lf 131407344877774)) (lf 123154631475296)) (node (node (lf 8707655931444491223180) (lf 918844283602698312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 6493992579054663139336) (lf 62127843418185) (lf 62127843418185)) (lf 2007261) (lf 963886878691082324))) (node (node (node (lf 95118293049477) (lf 1026915280557473836) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639157) (lf 123153758945376) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 855765297221861396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457353)) (node (node (lf 119857237680266) (lf 100064014319670) (lf 119857237680266) (lf 119857237680266)) (node (lf 14161633475) (lf 134701985955862) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 8191183115727181119514) (lf 61029808365607) (lf 61029808365607)) (lf 128653062135914)) (node (node (lf 11745419427) (lf 1117021358502264890) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 134701583630378) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023669) (lf 882806687940509752) (lf 2023669) (lf 2023669)) (lf 963856092365504540)) (node (node (lf 167133284016172) (lf 1053952272424058952) (lf 167133284016172) (lf 167133284016172)) (node (lf 1008921229187940496) (lf 855758701897170952) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 925793) (lf 123155503775840)))) (node (node (node (node (lf 1597603) (lf 9150449837458353291292) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 8634085149367948017748) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 14026940553) (lf 7527136372163099492404) (lf 14026940553) (lf 14026940553)) (node (lf 1414162721943142426) (lf 1103463281693196296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 855768595756695574) (lf 123710025162959) (lf 123710025162959)) (lf 3440987)) (node (node (lf 778273) (lf 8486466144289054965814) (lf 778273) (lf 778273)) (node (lf 125908377182341) (lf 137999715434528) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876169) (lf 765702102512386084) (lf 1876169) (lf 1876169)) (lf 963870385144250422)) (node (node (lf 1515697) (lf 963875880890449984) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 1103490773510832196) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 891820484265033796) (lf 2023543) (lf 2023543)) (lf 864791194214334518))) (node (node (node (lf 13221601413) (lf 1053928083168247836) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 1117009264277127252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 7231862344203410636812) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244331)) (node (node (lf 117108525670547) (lf 8265096207105371308084) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 1103492968507588616) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181475939) (lf 101160975794198) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 15235063971) (lf 9150639002936354357302) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1103483074781839396) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726061) (lf 891803991590617126) (lf 15906726061) (lf 15906726061)) (lf 116557561593940)) (node (node (lf 26941055131685) (lf 1026926276613275712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 666607517547266056) (lf 14027448523) (lf 14027448523)) (lf 16577650871) (lf 105563317846080))) (node (node (node (lf 13490135177) (lf 864785694911365164) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974287311026) (lf 1008926170815397978) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12691792317210438565960) (lf 81366008119316) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3309881)) (node (node (lf 101165338624136) (lf 1053941276368257076) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115624272048) (lf 1103472078591655956) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848542276) (lf 882790193923620890) (lf 195719848542276) (lf 195719848542276)) (lf 3187075)) (node (node (lf 12148121765) (lf 1053958868151468090) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 1103490771497566246) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 8781505959779352690736) (lf 131407076245678) (lf 131407076245678)) (lf 128652189499498)) (node (node (lf 11879702699) (lf 963880278936961096) (lf 11879702699) (lf 11879702699)) (node (lf 1513271052884082760) (lf 7674593206973476683784) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 1810621) (lf 116558434009172))) (node (node (node (lf 7526974222789667537028) (lf 1035922480751755308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639129) (lf 1053967665586847844) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 738671708655091732) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 18143888236565) (lf 8265006136212335362102) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 138001460477974) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 8191210137324945391642) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 10201686142)) (node (node (lf 8486322024707295297670) (lf 136347898544186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486246157188948034) (lf 1130507971886301232) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2007219) (lf 7674755362948341383224) (lf 2007219) (lf 2007219)) (lf 1116978479696379932)) (node (node (lf 12953460911) (lf 954875278705459276) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 8191237149027105013768) (lf 6107619411) (lf 6107619411)) (lf 3187075) (lf 1117018062114979940))))))
set_option maxRecDepth 524288 in
private def p21552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62601785d30b1a160416082bd05c2062413040f795fe046c59740b784e22c5401280510c16183436f86e10c6218747128b5b016e2b4c0e181c1168606045bf40b780ca17340858ae7016e03f407b410b80ca1734085402580ca1734011802515a62b9c085c0a9021603e2138c02f0c760af42e582c311ae2c4c71582710cbe197435286c50c2618dc0288e25004e2c340c08b0a91af09e414288928c7700bc31d88d7057900be0f781e1005d235e31e85d30af216342c085cb15f207fc16a82c1047a09840be88df0ab2235c554c54f160d2a7610982b7053525c61e2855c8ce32c3c2938b168c7718ec3384673878a0252338c1f11cd5191604b86728c7b02a470d463b8c7607bc1ca463b83e200ba31acb3302362c0230bcb0915d60464577460f964a046c57a46098da618d2302c6d30c1d00be7338e471cb2066401746038dce19821cac935057900be301863d160e2be42e685cb034600bc6f88b4d158204cc01383950bfe07dc2a581751c6a18c22ffc6490b1318143078050872b06f40df8b3916e500be0d1863d160e2be472385890b0214440178b4d16962aa427c839516a215941aa8a8f13e214842f48a8c872b2aa45a585cd0c12375c5668b470ce100be583863d1c8e04cc0178ac116c22e940ba800306ae2ec2017cb071cc6180c017854b0aa2203a017c1331c8e16042c4851102ea18c42ff86450c2e01a457c85cd0b962bc44b88609077e375c54e839515760714017863a92e32c1c57c8ac50aca07dc4b881bd16722aba578c6310bfe182c401c02700a118ee1cd80728c07391c2c0863d0c760aec2c682610c062bc44018b7295e317342e58069057a024c0f38399003a386c726480383ce0af231dce470c76200c5798af4900718ec31e8e47160e17342e585890b022bc46f8851110062d5c579c1e71cb224d613c82c09007172c2e68df10b1a160440182610582079c5b88b6b09f2092c49a48038b9617346f88e6304f20b040f38b7109f2200a578c11b166518ee7238e590c07391c3018af302362c8a301caf90332180c0df8af1023618ea58fc9c90bd2272a31ecb071c7e149c7298e6b1cce2be408d8603037e18ee0cc8b1e8c0704dc0d6863b0c7a17fc30186450c6639240fa4e63851e09fc15d4e3f9ca638fc59c811b164938fe73585d30b9e38fc0cc81d49c7f38fc0318e530b96079c0dd801b1c362c2608d81211611394e7358e67160e2be42e58e5315ea019c0f381bb00362bbc70d811915d5394e2e985cf0b96069c293813703322bc40ea81bf1cc606b4441854f0c7a394c0fb4e6b9c8e3962734c02500a1399e7238b231c8e046c5794b6196c213e45d246198dc218624bbc5e912ed39962708e318aea38c43554e63826e396c0d68e618c66397e370863c9c5307140fb467380c600cc03e46718046000c02a81750c1600142ff8671066518261df8e28800718c431c85ff0c12182c339800300a9397631c86a50ce525c62e58a8712e206a40fb4e5b826e05d2714c0630b9a172c7144e598ba616342c0826105c20aea594c02300a12be657c811b1651391e2e98e469caf01bc0fa8e558c32394e37086469ca301a41df80949c9f172c479884d035224f2325c6090c952c667278b1902522baa727c121024a2c12001c00306653936587812115e92d1e5a38aa906a22d2a725c5cb028206ea724ce250586091415d4e4783d60b0415e825305c138ce71986309c8b07ac1304e438dbe18c2720c5d3058238b415e4e3f8ba6173c2e581d903ba019c0f3813b037538f636f86709c77173471cc06501ed38de16081e105c138d62ff860b00a138ce36f860a9c631b9c3644e2f83160982716c27905c12ce62e58067167138ae2e982e09c530eb41ca4de780d2379a713c3bf09691afe37186be9673079c0db4b079672046c5834e25826e05ca711ce171c3d38862f588889c3f22242f588849c3b1e2c2f587889c37173470cc06501f5385e2f485f1110d38562c5858106860d141e684429c270f3425843138b360c4c24584229c1338243304e1180ba039a707c0ed020d193e371864e84fb16e42cb827d0b91383609e80208cb31b9c32c4e0b8b36100424680c308493826373864c9c0f0ff420b468b8db21a2a702c6a10d4e19a234dc6e70d35380e21b86870d271b9c3494e0185220b826ffc6230ca31b643284dfd87fe11a26fdc01b003a136a6e8c5890af637426fcc2a50bc10fde0f381b2836b07940da43f187e202341fb4df7889a37d61fd84149be7002c00e8322839b04ec0e681b2846b08d405580d0888f0bc42234df180d20f1c17883989bdf167414282a1047537b615185e09bd701341a185bb068114261a1813f8a0214242ca413d827a04fc2ca4de9809a0f1c1a04de787920e626f2c3d10129378e24383b89bc3160c2c784429bbf121c1de49798b9625e26eec1e30abd111e03483c70721110622385850881375e03482eb1bad376e1e0804d06d60ba41a14dd98092027c1b980609baf0eac1df83909bab123c15585e09ba7162c2be8dd1854a123c2f04dcf828206ca356c6e30d59373624385e09b97164c2c2827f1b9305f41304dc787ce0fbc04a46e58dce1b9207ac0af01e937166e28a21089e291a6e2c45308b2285a6e1c405080e00826e0c14103ca05fa6dfc45107aa36ea6dec3d707b628126ddc32f06c1) (ReplayFast.packedGroup 6 0x1b342ba46018d9215d2263c6a9098d001e30380068bfb180400345338bfa001a0dac06703690fde03383f6846b010411a41cd80ce07321c8c0690721021603180848103018c040423f8b3a08fa120c59d04810e4e0348392872f01a41cb417f8b9614ca025c04b02fd06ee03381ba8367019c0d941b780ce06da43cc0671b9d06e603381b8884b166c21244758b9a11d229bc5cb0a6d11de2e6847688f3173423c44738b9a11ca1a1c04d06850186024806080ff018c03f407d80c601f2041c063010513ce2cc84f28857166c21544278b36109a211c59b084510a62cd84288a6b172c29a45398b9614e2298c5cb0a6108f62ce823c84871674121423b8b3a08ea2e4c5970b9103d603280f481e7019407940f980ca03e223dc5cd08f50d160268344868f01341a34341809a0d0213bc06704ed21661788de88d97012c6e0468989ae0082330c53d0bc1190632986c70c81043e2a085e0821b043c2ef810c8c7315140ea4635859207d21a4c04d069118c60e2802d00dd062600381890c71185e00e800b06e60c9a13bc5cb04ed183e19c844484a700e46ec411f879a1442085c0a10782025207dc0a101ef0f0c04a402583fe0252008c0f70c1e07ac012810b0c2e047c1e48010804b03dc30781eb0582094c15e85d305c203ec07b860f03d6065c0088025023e0f4458340fb8c1e065c58c863101f5183e330810b821603da012c689004a183c2938634823f047c08d8129166d047e577811f1609198636580f68c630f4431840f781ee049c08e8aee8023174c2e885cd002103ee34486608023019471d80fb002202a404a8099022d215671e860a8f6309fc12e465f89f6197c35b467d8dc219f237fc06703be0252365c58d0b02078415e82c105aa098234ec6ff0bd21bea1ccc06907311a2607586168c63172c318463f878612a2318c1ed0c61015602a86050c7d19c60f7855c8cc707a42ae4661804a19c458d465f8dc61b2c2ba463b8bd2255a31bc6050c9118c628385608af30784160419780ce065a1cac5e915050a7670d80a9022d09de0ef81ba832f172c0cb42718dc6198a10ac5e914ad07ce2f589ca832f05040f281ba83131a9430341878dc61a720c1c6e30d11028e106822a805f083414d4025804a00bc0cb80f70ba6028c10a81f30ba616342c085cf04ca097c0bd8e4b030609e40ea8270814707cc2e9858d0b02173c1618271030e099412f817b1c96028a0c3c2c30b96061c0c48978842b0b742e5821484e3172c42a88830566216210ac18712a507ce2e985cf0b96019c03181d90e1d065e017810a8147060c0ea402f804a16342c085cb014600bc0cb8271072a0af4130820102fa22042ac8aa910f1065e051858d0b02172c44182010576067c71741878b96061c15882b71395061e2e5894105662412051c19f014506062fc8a948147174c16d858d0b02097c05185cb030e24144e582b703022bfa0c3c58d0b02097c05185cb030e0acc1588940830f16342c0825f15fe06040ca85cb171a174c2bc858d0b0208ec449826f0b9224fa0c0cb8d0496062c5ad40a38ba615e42c685810b9625e442a820103fa254c15e819f04be23c415a8aff171a092c1348b5b1136060411d40258b1a16042e580a312f200940178271072a09840be897512de15645544025804a028c0c34189856a23c20c3c9790ba615e42c685810b96067c12f88f10c62254c15a8aff171a09a4125889b16b6061411d4025814625e42c685810b9606240f98215004a2dfc0cb818712a5065e2e982dc804b08542e58979004a254c1488976804b08544bc858d0b02172c0128187856a23c40c68264804b06f413b8b6d030e06fc5ad8b43026e065c0d78ab70c7e00942c4421592f2174c2c685810b960b6412f895311e20ad45bf863b171907ce58880a30312172c2e9897503e60b744a941898b9639ac73187b0821700bc72040a38b1a1604051810b04e20624130419d8be22a520c4c18b1cd5042e051802f072902de1068228814708540518b7f033e085431b8b15037a09dc14e8b6c814718dc10a8b1515fe06f413b8b6d033a062433086e70c9a06fc0e08ad302162b9c05180b7041a08a4133829c8c770b345974637842a18da0c3c183030e2d0c0df8b7e8c6f091413880f684ef01942e5863684e300bc1604215837a172c10a8271056e1d8c13b8b0f03720504586824d15d509de2e58763037a09dc31bc1b90036386a13bcaf5049a09245ab818d16d509c615785d30b1a16042e58277056609c431b4277855e0672138c5cb04e209e41408b1e84e3172c1388940831316342c085cb03120abc10a829f042608340ce82b304ee18ec0c188d704ca241231dc5d30b1a16042e5863784be18da13bc58d0b02172c13b88d71bde097c44942778ba615e42c685cb114e241413b823a8c6f0b6c4824215855e172c10a82b70562272c31885d3033e0b72318c5d305b518760c882dc842b0abc0ce82b304290a760ce81bd0b1a160414e4215833a06f42c68581042a0a7612f85eb1c9d08560ce85cb042a09c648282910bd224fa10ac5cb04f20a042f489c8833b16342c085cb1282097c13c8281139617d454b41898ba615e42c685cb05360a7410a8213041a02dc4a088e104ee08f411d863d0b1a160458a82610302391a05bc0b701ee18ec5518189033a065c58881bf1615)) (q (ReplayFast.packedGroup 6 0x1c2e67b8ca504963392380c08f002e145c025447b832210b42e4809100d201942c284a708f50d261a487230bda1cb21a4c7690e56064404880690032019437a87010e4211940768e5d0e3e1c2c24285c90b6a0d2439684a909322c4468284351a011c2e37a870101da1c2c03480630032002403380650e3a30cc243871b00da30ac0d48727127e1c941948c1c9867397437a87010e161cb407684650122018c03380650e3e12a424c8cef186606a403687270e761c6a390c19100d201943908cdb88fa31d623c8c738b0a17223b4c5e90ed1319e1f484b88e7701a4033893f00c60064004853d0e75319615b8de4983b0c2461846a98d521cfe34784148e531a3c35446fb891e0ee2376c55f0a711bae63a8c67020230720c8c2910df606443768729051e1baa39dc3bb07720fa4193472984020a8c133806300ce07640e985db0a8a14fc2a1814b0be21ca43ac875f0e76169c10984bf050a1c5c05b86530c9a1abc30084e507f20bf418484230e7d307e2708c158d5e194a37bc20b045506460c886ec8deb0a94733460f8b76183a376c28f0ddd0a5e2428b4c83230a3c1428191054a2b320c8c2910df639c400a828f00120a1406881bd00d2018c033801700ca306c0d48297182a064437b86ed127e05bc37a815118510a5e1478285002a00240688c1b011e018c14b4c1998e2040460c4297852e0b0460f41918382070c0828cdb0322335a60ac06300ca30540e081c318ca06446304c6383e20abc16e4c37897e138260dc06718c6306c080810318e5306e631806300ce306c07f8c369d0317c43ac446786f6119a364c59708022d342db8b51088a17443644e7780d2019423f8e7698bf3174609810118bd39fe1bd852a9cfb105c73dc22b1cf3195c3484acd80c600540048065159a043273bc40308f11bee14786fa8e6b1cd42f7876a9ceb0a5472e46678d76199a739c2931cb9336635784de98c7018c0338065185633640828c6298ef1aec2944c3b8ea20adc39047538be617c43a94c1f983e31dc0818c3a9ce317a438447698be21da25a5c59d169539be2c4862c9cdb0fd41dc465999fa34640808c56849f169c109826b045619641274e6b854a0b6a733c06300ca122408947398bea17a439c4ab7956e1d52732c5df05c1398e39885f10e5d307e07f8101183d39762db85c89cb310042118443088a0f3455d4e57828a051c2ca4e5396e60aac03f4533826614ca55dc2e91575393e06282429c9b35dc1ad8d80991732341ad8c8a9c970f3c1a341cb83be072c724c13b0365391e01b80609c8317c42f489fa9c7f38ec71f85eb0bde273271fca990bf2274271dc5f10bd217d44e74e35881610f417a85949c5f01342204cc986be0d6c6644e2b8082035270ac52706f937c603381e7012937be26985bd0b2904d609a81bf035937a61e68346971b0f1c5c64de5835215346a54dd99bb20b82146c28d04792dfe2428b7e9bb32a8c25c4dcf897a13826e0c6850d55359625e8e649ac712242594d61890a108a67fc40908e9036605480f281a7036400580d29763100c2114ba5852617225c6c2f106852dfe25c84b305c22a8c16d432b8ae21392190c321001e0caa5b9c09b01012dc632b822896db126c2594b6b88fe100c2124b61880610a25adc5bf08912d5e2df825e96a310042134b4d880210925a5c2a10bc12d1e150823c96870c642794b37899614c2599c481071211ca597c5bf08852c9626784cd00412c8e0668240963f030c2124b1b816a042258cc1e703992c5e106829e962b080416c4b1387fa11aa094c063022504962408478824700fc03f41218246048409241238246327c0948cfe8247049c091812b19492c4657f8ca4824b04940918cc2961f13442984b0d8912045a199c33310ab21540294b0b961635941ae8d6096170d441ab8d62961300cc03f4b058a8a0eea07ac46f01e92c06204847d093611ca49fc53b127d2bfe0798e39015e11ca57cc60b00a52bd601380528d1313643444af389b61652577c48d0bc12bae17a82f30b292b9e177832295a70f041a14acd81aa12340894ac58802108a560c21704752aee1b68342956f17dc3b24aaf85ae1782554c53d0a6d2a8e0f080fa9393157c2ae84d10a6d0c4e200831292f30b8c198497785de0c9a4b7c3d10dc5254e0f78de4927f132c29b48f189ea1b8a46bc20d0531229e245842483af0fec0eb489b87820d02449c08b0579220600f83248dcf165c2f046e383de157a370c537099613640b746df8916178236cc13d02dd1b4e0298e331c491b4630280528d9f0ba41a141d78c0219320e9c1d70bba074a366c2e906da0c9a364c36d0a111b1e04d83b501011b1617483268d8714fc0ec46bd83ee17e40fa42ef85de0bb42ca46598cb21932131c02d038a395a12dc25b0b0e098a35cce5d0665142602685088d4f013470a410b809a042a34ac6d90d7119fe371867e8cf71b4c34a461f8da6187a299c6df0a6519be36f867a8cd719bc33546578cde195a321c66f0c85189e33786268d431a9c350468f8d4e1a3a33cc6a70cf1189635386248d771b1c36146b58d8e1aea340c6c70d0119de36386768d5f1b1c35746018dce1802352c6e70d791a1637386b48cdb19b434244c78d4a131a34bc6c50d2d1976362865c8bfb1b842fe462f8dc218ba2bac6d10ae91aa636785748c0f) (q (ReplayFast.packedGroup 6 0x1a3c764822c9d97058c0ea4ec98ae61062763c30909bd3b1642285ef103d3b0e47385ed119d31ee3278e66984331bc63d810118413b061df83929d7f0bc41e38392948b113c5224ebd89160eac1df8423080a100c1cc4ea985463aa275dc399077e0ef275cc26b125d3ade13c825a8dcf0a8c3734eb59d6a17bc2f489aa9d6b26b42fa8a669d6728942f585e91475289651e85f1147d288651285eb0bda2882512ca3d0bee2892758ceb10bde0792758c99b0bea28fa757ceaf1d6217ac2f48a749d633abc53b85f114f13abe2f685f70be62a62468ceaf119a17ac4684eaf8bda17dc4724ead9d5a26e62f985f50bd226e2756cead0bde17ec53c4ead93a217b44db4d0f9d5a17d46874ead91ce17bc4554eab9d5617cc2fa88a29d57233c2fd88aa938f17d44e34ea984020772704c40b0041235e70488d69d4f1064752c68f0d613a8e2c78583087d3a8636b864f030608ac74fc573082d28d6100816303b928b65168a349917322c5dd4a2d8a9e28b274ec54d0aa227c274dc54d0aa228ba74cc0b50f013a5e20685949d2b17a44104e4d9c9a2fb2749c6510d3d3a462bb85e09d1f165c71f4e8d9d1a266c2f589969d1b17bc2fc8a3c9d17152c5194e89918a17ac4604d6f865e13ea4e7c2b312c526d64da85f90bf635ba4dac9cf0bda17ac4da49cf939e17dc4dc4e8792c617e44a64e85860a37da4fac5f90bf623320f9c8a30bee22a20c0c1f30bde0602237c46f13e907ce0f989c69d07099c2e44e7d84d21bda733c26b0ded05b618e816d09e5396642080b5147506760ce85eb0bd22a4a0cec19d152d394e72985eb0bf222b2729c8e50bde22a2717c5e90be223926f2cd451bc717ac2f888e69ae329b42f58a689adf29dc2f789b49adb115c22c89ea825f04bc08341e58bd226620a0c14103ca06ea6a2c8e50bd2238a69bc0a901ad080e10181dc906b17a441a4d358bd22342696c45708b222d2687c5e911591c86244872097d716a45f540b9814a02e2613c02d184d1c562cd87148eab123c3aa473b890e1cea682c09b1ca52cde29d8b3690f3079443c4d01807a05ba000c4f9000133de2ed84b099df0f440f48094839305440e44ceb85fa3582673c59304c1156e04d808280070f2c0f4852f0ab50006000800299cb010406b4ce3890a1092584c5af0b4a16ac54849ef88de27cc2a589f688df153c2a689ee815f02bc2374097812e2c2266dc40308e933162ca82ef19871354010489b85d2226a65fc505079d06d60a081b48ab314f426b83870a61155e2ab80930ab132f601f807c995f00e41ba8060994b13e40ba4c75891610a2632c34d181910561fe8414988b18cc0b94c3b9a22046c65f4c339a1e046c65e4c2f860a11346cf40b98056040c05c4c2b8b1e10a2613c1c500e53076099817297d7153c27d44498b26161c2244be997d22fac1ae8d7097d30d5c1a78be897c712442594bd582a208bc5b8cc1509cd162601180730b12186a323c5bf1cb118be317864696230a3c0684b07838207145ea4ab783862f8a11bc2370bc11f6e2c7858308891d8e327822e8ec315146f64757871214c23aac54500f60ef2199c15109cd001627683248003001400083328ea316e414185c88e9711ec6e741f78c6e07da3a4c40108891d1e2df8aea8007000c0ba474585c60d3c1984743826605d2396c0d501a21b46246842287bb0f74341c6d10d0500ce019809700c1004e00780130032007c6e18426879f0f3c1a1472b85d60e42237c46f1c311c9e055800d04320342044c089010e0bac02180208e4b0c7c02084f28e4712c47178dc68e430aac0898b0d0e3f02a470c46dd8cae1b742e3471b8f2a1de405a87da8e2b10042df85948e1f16e414085c88e1b0c14385c4bf09bd15ae2b5856d1cf91c0e24484b48e030c0c26f46ef8bba0b72376c5cb160e07bc2ac4563807e02122aec5f70ea9128625f84e108f72dc435943498692064404782c10dde1c7416f434983220d2423d84a10e0215742e486ed0e1e1494048808f0b6a1c342b082c10e2a154415b8cc51ade092c69b455d83221c0437a808f00ce158c390870303520b0438482b70ab9158e0c887011cba024404780650ac6119407685c90dda0b04254870b0e3606a43a284990ec51c6e033806519d2338c1238cea8ac7064438d856303521c7c390c5c90ddb0244047806900ce160c2da86ec8e3f01a40328cdb0e951c6e61d847d00d2019463a45638e02023c03382c10abb34b4657824b1a89128623d86f506921da40c88091011e019c38987070942121c3b285630e9e39dc39d82c10ed6157463287608ac71c4c3b286f50e0e023c033801700ca03b438d8761035233a464d824b19c6012c283818b19e2158c673471b80d2018c033893f0a7a378c29b83e909a2148a250c08f00d2018c03380650e7a01b425081a90ec224fc38f871b0e9d1c7e3ad873d011e018c00c80091cee1d0419482c10ed60c2415b8c548943023c031806709411c6e0768c23185a09241608c2e88f71da423d8ab68943310c61382490582311223dc1911cba11ec3a185ed0e8d11ee23d82a50322023c16082da88f710b41a481910122023c00b806508f6128438d85b500960b0438f870b0e420adc61d80ed0e111c866b68cc3049634d238fc71f0e92125c3a8471f892612643ab471d8342039a38dc1910b91) (ReplayFast.packedGroup 6 0x1140b740bb8432008405d823c85f3163c23a847905f23c1a702c3c907212b066e1842284eb0a8413a4abb8542059c13a49c3871e11ca49cc40d0889236e13d82de84eb09d456046639c0a11a221ec939138609a446d443b887a10ec72b43318a162aea07bc09f009203da0dbc2e70661051e0db81b3028e14c2297c52f0cc53e4e265817e99b711fc66d4675830619d235cc1330d713e462c8858304c13e3e10686009f1b01fc0ee4f8b9cae06ea0c4c1330312307251ac2a314693dbe03d8f6e98cf121c6334b1f891a2c7a0b6c54502d92d0e2a08b4299ff11f467f4f6d89063db2652c1e3040d1ae627c86b919493e2601480529f0f121425c4f85806a01827c1c6ad09cd3dee05a80a2825301940944f0b80c601a41dd4d5f888a3bac221421b9eee086a6a5cf0b121609ac4564c599a9631640e08d5e816316142c380b09ec7251c4e8826911cd346652e89fd089a28fa3f3c7e71aba0b3468c488f8ada223a785c26d04de226245fc8bf0f51097e2c8858304bd29467b185e91ed516862d08a50961b0a945864e2b87fa10626b5c117022602a471540d580860352524ca491ad6298217dc40b05f5350e2df8f0a9a47030c259810d015e109268fc1a9038d33fe24d8cfe98930cbc52e4c4780d23dea620cc411a8631240e18d22988331040df81c5188d310662081c11a3d212615a82b31091129e1e184a69edb03c47b64f8183be06da14ec5e1053a044a7bfc1df03c605fa7bec1df0365290e0d48298827704ec0dc4a039486280c52a4f7b85d600827bcc09303653cee0f381ba85ef0bdc1c84a5196122942450c8a108f13bae1e683429d2f3a5c4444a1d9e763bac50e4f038b7a3ddc2ca48e9856623a23e2c7c51e053a5e54b81a912fd086e2df8e968433086410d80209eef08747bb46c7807e1b1a439c86310e6115c4344f77843e00827bac7c308b21f1a6b5c497148524164828551120534462df840d043e1652685c48d1b86008405f8424931316fc13046fb80f61bea3cfc79f1312266422b89b68f3f1e7c22d84591309252e6b58d55059234423f3c2c5058e342a3f2c7e50fe212643f347f38fe6124c3f748fd92960adc47e4495935612544db4f73815602b42ca4f718a7e172c2f049238b42248a7b7c48f16093db620884749ed71f8c3e7844d0fdd3da652d845513f53d9e7b385f90bde203a7b3c7bb0bd61efa7b1cf630fc122fe45f85c304d61ea242dcf670bde17ac42d4f67910e17e442f4f658bd61f3a7b1c7cd089a1fb27b0cb7104513d7e2f889449ebb12fc3804f5b8b42169452d4f598b42169c4a249c78be2271a295c1a70a553d5e23c84a894a316a45284f558bde239a295c3790a553d4e174834494070dec5014f518b860672520c3fd07f6290278cc20b1e313cce799823a933b0ff41fd899c9e7b0c2479e4f4f8bd622da7a6c9fb0bde261a6b7c54b1add3d2e442815111c53d264fe85eb13f13d167a28a6685030a0472e4e358b2a111471a850115a53d1e2f58a589e8b17ac53149238b5616b44914f43891212e2791c4bf02a2082c7914f41811a12a279fc5ef0bf229924d4c9ad0bd626a279ec30513a93cee1fe83ff14313ce61f683e501291e9624684248f2b1e943ca447b88f61382661c5bb0b2a134e2698cc29e6f0c342144f358ae611a2799c15902ca0082798c33f0a213cbe2df827f04c13cb634d89809ae335c42f685f715053cae2f589289e5339e420c4f279e1219324e9c309060a274a792c4bb09c91ca639484189e4718043558c369e3f123478f4f218cf21ac278fcba50b0a2c7a78ec48d15893c6e24a849714811f9624a84970fc93c660a884a09e2f1064752870a9e2b3a942734f138a3a3aba252c443088a0f342524f118222044c01d80d48d5316bc1fd86a89e1f16cc21c4f0d811a129a785c40b0b293c2634d84689e0f0f241c94e6d860237da696c28f01d126061fe84689257003400f8322917f09bc47e48a388b2116c3e3488f914609b444748b5899e056c279479f8f3e2652458ca6107fa288a457c8af116a233c22b88c2915f22c4696845d115d22c6458845b117d1e7e22e89808f1f1fe43e684570fc11e363cf878d0f1e09b43cd48a18792129a446c06300d2021c0488e6c8f53230c450826d111915b62b6892a8f3f1e7c3d487bc9e0b130c2a585288c3b187416d47c588a611743e24f038f8e11543f34f0180ca018c08a47a984de09a43d4479f84d609bc3cf4ebb9d760eea495c92b04d226da77fc3191df70bac1c948ff891a3bea2b6c26b04de23fa1cbc2eb072d11ee2b6847a9dfb369c6d7835118193bee061842a976311fc5d84ef98632108a77bc57104593bd62de84d50b293bce01d809900f9292624c849514911e9613587a49de311fc201842316d60bac777c043064920ce2fd88328d8309a442746958b76165227ec2470d821a5427e4eed808a0104214473f860a1c3439f86b09dd70fec5214ee980960692773c5f314d93b0e059822c9a6b34d47614ee5808a0c9a73dce7b08353b8e14782e09dc3130c2a88d6e9dbf082c1144edd88122d6a76dc30508353b662dd8339087d3b5e01e80849dab082c1358228874f01b41d34d358be634d2769c5e9147120d62f988349da3195c1164ecf841608b2766ca850bda29aa762cc1504593a5676285f51d293b2635886b30cae)))) (q (q (ReplayFast.packedGroup 6 0x93c016810319b914ce0e286090c921af2231c03b16e50a762468428850f0fa4756424f820a00b20e0c9c512a20adc481413187820d1a053c48b085501ce4cf89cf14b501c6038810301fe30f2038cc31020a337a028c7090bd61c12026cc69020231e2016cc3901fe30b2015c75b0e26054438c4005802201cc002802b058612ac098862d0c56186430f84630d2e013414e82870b36121425c84b3078618a430280d9005a01440218b4b1bda01c437880d10eda006c3c2806b1882029c5eb83571a41029e0e08b0706ae3472038c287090a166c6f68b4b00e6001401582c3095604c4316862b0c32187c2318697009a0a7425c84b3078618a430280d9005a014402182fd00e2099c14780d10ee21dbc00d80b7036606e432981e9166e14c43578f250ef101c607382df01a2006c1fb406f80360342028c485097202842cd84b3078602cc17e83f3063200445a58aaf01ce1dc43b78779041a2dc4116402d805a01c41cd8699005a01bc0de86310cf601441278bcf17ce2f9443c80a705ce14cc5ec4287853a0134231861f050e00aa33dccb7178a0d5c65a446180320c92143c485096617742cd84b90786173c14382dd05c2107c06c847907660f0c1f9808b1e820b0412a8444853b121401584b3017e01ac07a859b0972118c1e182a51c360a1c14e86ef05c20ecc1f9808b126910ee2f482d78be2203a055c5f10f1101362318485005612e4259806b1136126c026871f01e901362cd80ab0022118c1748485005612e425983c31bd6107c6ed8043000a0b0c25581310c561864011807107360c9426485951ee6013416b80d10dd2086216bc59b0156004423182e9090a00ac25c84b3078637ac20f8ddb0086001416184ab026218ac30c802300e20e6c19284c91ee601bc44d804d00e601ac0738ba505ae118421d80211ce21c1a21dc43b027a3102230c89b085a0b0c098862d0cf6104c23086f38bd217c442140ab890a12e4231889b085a0b0c2558005026218b433d8073082602ac37a87090de617a423040ab890a00ac25984b908c6226c24d82e9078637ac16184ab000a04c43158619083e01cc2cd871f0e4e02ac0088e348e4f01ac07a811b05d2013402180211136376c1e18deb0022331421d813d0e4e2f0c07382d7049d1bce08d8bc88d2f01cc37886f308c61a5a379c00508c6121401584b909660f0c039859b00221bcc3ba87cd054a0a1c70046f381ce030c149882481f7132c29d80fa8c3f121425984b91bae0014035847101ea187c37987808f433dcc06846f38bd61df230fc0730de10146016805081f73dfc07d424f805a18c455b806e81eb0a9408940b99cae06ca015c073000a01ac586824f082612ac161811b005604c4316861f017203d45e0402b89560b0c127802b000a39bc098424f80d62c3408d80f50232317207ec4850965001607e8101020a3e1c127834b000a0a5c44d86f301ea31b41ab8c6a8de7001403980fd0202041407a8bb888bf17a42f88a5a800b166c2428f87049e01cc37984b3083e001415082d108bd1e162788f948c6f395c1fb445f81fa03641e180430202004407380d10156117a284c63703e9117e00e834b0236142422f4005890a03f406c859b1f0e093c03981010022010c2f083b302360d2c22f82e9000903d624284b301ea1092379c4850966093c1a58f87020a040407e8073090a1bcc14b8425113603d46358bb906ae31b2379c0fd01b2040408d811d193d117e5e08ca306ae328216bc2d7050f17841d98698849f317c22f80c91f0e093c1d985dd090a12cc1e184630d2e1a6414382e08d3302841f94287850e1f3234bc5e90f9d118e1b88f8688bf093c7c3848518be12cc20f810100e612ac209811b0de62f046518c9d0c221a5c231845f085a0dc41d983c309521a6477884788de7093c2ee86f305c2317c02180fd01522c42379cf87049e0ecc24284b3078602841b883f28de30a3c07346998a8617a4611424f9f0e0dc434c848500e6040462f80fd0b3603640088b4b1bda17847c38105023a046c58c8c9f01ce1bcc3c286f10f5a1e4479c824f05721e8258cc2d1193d1a6624280730202317c07e859b01b200442f082c30956104c5e984630d321a5c3258611023a32745e882d3179e07d40e081c5179a2c645e54bd385862f4c01180530c26192c08e8cfd05a633cc0fa81c1038a33b458c8ce0993b008c0294c5f98be338a3c2c7c100da1e1262fc10501fa01ac24284b301ea046c62f4c9b877e3bea64cc811192f17ac4064c2390ca01b44eb437380160dca37fc213053501ce2428073013e12e21b9c01d0649070e00f801d0385094e3bf85f10ef9070e11082ee80e701242428253051e01cc0328b7f054a03647cd40738232121425c84b307860dcc1f9848504a63d5c08d84b91c16070c61184b31ce60f0c1b9839b063201cc0cd8c9680e70124039861b0c12063c2918c9909ea1d0a0e1c3b5012d01ce613802d193a01cc37f81c319353d5e24284b909660f0c1b98f57080612a27abc3c31f3a0eac7ab4f9d87860fca699c3ab07e534be6998d2f049a35a2699c24b049234ca129c25309713e6e14780e29f3314840194f9785d63c1a7c9c53b1f252c5614788fb85462c5244fc0330349222e24e8e2708e515a62b488fb04de222a2b4c26d04d6227a23dc56908f507de0fb80529f2b) (q (ReplayFast.packedGroup 6 0x1a6c79a822a9c07177c259477f8fc21dfc05a879a9c030a8c7008e3e8fcf1f9c05188aa9c0338042db84090936110a700c2a31369263e1338e5c922b062c0a081d2917716dc22245698ad222ec4c782691229215e73c822c90a7214c42b4dfb856600ba6fac5f30be2291a6f5c0f308f1379e49185b3128d376e5248a669bb302f40638020979b0a3c708494f877e253a1c2c59b179904961c28124911711f44454761890e1d82067c2a7019d37562458f36870311f41c0452f879614ba3a2c4310e8918ae200862a8fcb026c3f24dbf890a10aa6cec21f04c1348e2448d229a67087477a489b90b2226c1dc4ce780823832602c4870971300e1df8d3297f70b4c2f0447188e2379a5fcc58519cd1bae5fc86eb06ae0d4c1a78bfa97f330145fc835d06b2300a5fccd9d06be2fe2602cc051b3d36ee06580bf09a535b67908dbe9a970a9462f48e1890a31c246fc8e111bd348666c8e849a3f12241528dd91cd534760be8eb68b6b16d45d248e18bd6238266cccd90d1930166028dac99fb150c15182011d9533ce05a810699db0f6c6dd4c1589c2305464f4cdf94ca03b44214a8994ce03b442249cd939a22a4471826d112927364e6890704de250a4e6c26904d627322a8ca89151a15445494a898a9a153c5444cdd9a963d8a66bca911532152c54b4cc58b76111265bc99b016a208265ac5370a62328e0f4855e9943122c211485f89362c0442f84b68d2b132434a4c9f841a08b264ec1a5193707ac0254c79847610762c385c8846f165c2c2858b083a08dc2e44c7188022d342118043064a31b61748444920314ec4804c6b88122cca634c1510d5a193c77b84e098c30544356864f110322042704283850639724ffc27b05c1274e4e989d9060627fa62fc20505c131762e18eae987b1d4471f47dd9836136c6fd800d01a115d625e85af0ae91e5e1068f6086832bac1a0477b8ef61f7405a87969873111c6188376986b0ac415b898a98630efc1c841b786a206da42ac113007604420dbc855036d30b60d48f04815b02b47044c2184fe05ec333c2b904b514a624f84b70782110214cc5290cce0a62467c0a901f1224e01d807e83c316ec0be826104b6164c2c6857f0b22110c2228893079a0cf404a8f0303c2016461081a4911f223c4674c2b949229e2467c56d119d1d5e29e87568ec315dc2c087608ab3007c0d981b903d21562611c31b18e93086020803701c9306e00e800f01a130661f48dde982f124c52d4a5f94be3c6c5324c058dd60d6c60241c9854a03ca081c20d02a20a7c0d481c9020608b2609c4010d79302e2a184f296470aa45914bfd8a7a14c25f3c1a90c092f5e0758b1696af0e2455440cf82d6033c12046fb8a8a1bea12ec5910b0609724ccc2a505b90b961728e1492e7155c2af83cb0a6d143e2878c1287bf00a41ad83de92db145c71f494f86e234ca480c4cb09e51e3e174878e91df0fcc24383f48ce70284339450f8236305a286c50d0a1e1652339c1e30ce523b600780609147093460e462f890a10a20aac62f02a9217e1d58c9a8f1f0db465f46eb8dd62ff41aa8da48dd70d341a88c0a88bb1e3c7ba88a308ba1f62016c02d0dd507060e08973056224ea42bc933137e0ac44b6485390a6240415b894e90a70ad415988ec9097070415a82b311dd2126424884b10a60adc42f484990922144158885692972ac41648ab48fcf266440f80b511551e1e5eb87e28f073ddc5ab476d8f0e1db405a87828d071f9c4a543df8d060f7a194c04506510ebe01f85990b360eba5f2c04301ad0ebe17583ae87bf0e741ef4bd981ae2a7a3bbc03f0eed2f5e74c879c97a7027c7c248e9856a23a25e8c91d12c20ac44cd4bcf92ca249415889a096972d2c15280d2979b100434a4bcb819a0aa42468f00978b0fec2278416978702d46104bc18a822f023afc06300ca0434382875f18352f0624583191e152ee618a8ac4946b150c51a4191811e0b040c846c380c6019c3614b738a8a37521d4c06d07512dc660c8c60963330d466b810318e119063208d1e96231d942f5876a83230644588475d8bd61d72588c8fb0691064613c81908ebf1c443af81a90e5d2b4e5c68ad307712c1e245831918562d0a092c01d081e03cc0924381870212742394aef80ce01a449f409983b6026403f49298be617c44944ac187961b8a55bc35516912abe0be852294d7144429149cf8bd2268209cc133027208a24a8c5f1105522062b8822885af22044a885e911020b5c4a8c59719310eb61d6809b077e0fca49ac7990bd61e7248dce3109bd22fe0a8874a915f165c75748819d1e0a3c2ec88731d1e0a3c05980e890e70684170482586ba0d7c5d047f389723ab21d7c3af06511f961da81228f5322fc3d4891b04d226623ebc5d709651eb605a882c8f2703840d180e28f1316742cb859b115e16644398151145235b4535478584fe03923bbc5990b361b123b8ca810bd62a123b7c27904b91c9e22c87f68e3f1e4c3bb80b50fad1c4e3f287f30ff50a7e10681a9053d1c262cd82ab15dd1bbe00688808dd300ec04246bd89163be210dc21b00411a6620482f68a1314244014697880219ee2df84448ce3166c2e6847f0bc107662ed85df03b118c62468ac08c5b1004597462b852e1214314c0430845187e6fa83fb1c05181615b82130531093e1e88670805b) (ReplayFast.packedGroup 6 0x26e60248aa2812b012404a49b78092371a010c049004126c60248dc28f2302d43c849af86121f024d6c68f178926ae42c8510934f2bfc23b49a58a8a1b9a4d1c6570ae9265e2a2807b03b52656076806d02111c9618f8725085100f60428563007a24024c9c9db1e7a27aa4c7c049081e270c01046898b2a0124344498580923cca4c1c5dd169526062a08dde92d30c3465046b9898635ba171c2e30d71255e15082da924f35ec69884f91b091be615282e084831be412041118a7e05fa024c04902211cce18284bd1a41012639980490de124262c98ce291c311fc5b046fd9c862be237cc5930851044637c85eb0df904360888d05021922ee155807b0a8a07723b3c3fb0b5e12f4182891a8e671ccc2f787330bf21d9a458c4bd065e137c6e08bea8e6f34bc66042479a5e33041238cac8e671ccc39b489d816610aa399c5eb0e65040e35586b30c06190c32b810290670a84170481f830a29aa05cc5310a6e07a405c481d891a10aa082c5e91dcd03fe5b88b19020a03fc614481b8bb20b822f2c5e51b312066036850e8fe317a44fc47e78e721cd23eccdc30851086e6a1821a8f9b376421347bd87fe264a3dcc7b9058e0b2465847b999720b3465944118bd217c4508440f8822103c01047af9b0a15946aa479f933e1df62f78a5a87c315941f0470185460b8236fc4cb0ee632d2141c4cb05051a8e6e28a7514b2112c51d41ad94d2293424b8a82826f04dc0d646a180ce33ba1eec02707b91a2e2cd86de8a0314046f046758bd6204a332c77d016a1e62323c8450bd62102313ca590bd629722fdc5211c7d15b623e849d08ed12be5c685bb088512b605083f4892b1f143e6441b8aa2335a1dbc3b9197a0eda1a0c07b0a8a3aea165c44d1bee19d41b0428382c6302a0f9c4bd0e01079602e81a483870d04288412f8d7a163c5a1412d855607943518283025a20cc0f286a31c0204b414181f3124e0a8c2ef81c312d22984076812f0ada191c51188b1016a0b2c33286690d161894350841916362c4c17e83a100d60de45828a04859703b46fd8a78825f177c09782cb01662382165ca6101da028c32686550c06189401782cb1c1d04be53080ed016a3dec32686550c06189409741c38bf60a0a096c2830bf638040f282ab054e249c14181f3025a39d43f8412d8ba617642ef81c3025a39d43d7412d913a04b473a87d8825b263c09687b8850707cc49386a303ca380415582a70546177c2ec85d30506268c40d89b71362070c4ca83fd016a106c28e89ae883712f42908985060a336420c42839c020a8c15581f3124e1a8c15385df0bb2174c14189ab1032269c0e18993092a269420d85211305106e25e80b508ae0c1466c841a892b0a0c70082a30d4614744d54283854624242fb85d30bb2177c15182a70556249c14181c3132d0a0e0f982ab054617dc141881d0bee02d470386870d221a6c313895501da383c2578980850717dc0f982ab05460a0c72e8267103a255407687b91ef612b4796864c8507104c35181e51c020aac15382a312ae207c3cf87bd01da12544c0869f0ca21f9c13386fe83e7079415382a303e60a9c0f289f48387274414185b708022b1445d89ad038626e24e8c401169a2b1445d89ad183626e61b68eea935b16dc4adc4010885125624a89d0924f0a8c28b890983ca3ab2097cdfb025e29e2470cb4d144522762fc88308f3b100421186970c4618b237fc05f01cd1a8e15181e5137119ae6138e551c51188e1748eea8a2710045a686971bb20ba4211446191d2256a14dc00908c1079615582a70546079414d85130bea188a1e5c3cb0721188e05982971a1e17bc51f80b51089144e28981e50d460ac4109829b1c020aac15386231eaa09a4115864d0c062a2437f46238bea0792289c1e50cd60a6c2f785f5128d0a6e33581e51c020aac15385df0a261e7447b8623053612ca311c0b3052e38c214dc4911132083440a892701da397413380a30c46193430182cb05351e762898e5d04ce079470082ab054e1a8c14a879d05622274051864d0c061bfc2fc8cde913b02cc14b87869043018c0e947db8bbe0f04709466b8cd6079428985f9101d1a8e0f285130bf225f2289c5ef03c9082600e800f01ad07960f285d30bb2177c15182a7055638041048e3e8a033bac3ed42099c1a0bf414b80b30c5610042db8e5d1176099c1b682e908863bac2898501198a23847b9820901a20a0c11084b91cae375c554882104561a8c45648218302194c357870b137e17ac4dd41e583ca380a3dcc0ed1ef637fc67947738aaa2c3a0f2ce0105560a9c151849103ca26a43dc87730f7e20842f5895490430ff407684690d3e194441085e90f79208672e82671ef61a8e2f588a883cb0794335c283054638fa0f2ce0109220aac15382a3104239d40f2466381da0ff479380a28c7703b41fe866283cb0aac151863b1d2a07943358eb48c770a8c31d466b87fa03b423486a30cd62a744844821921620844ac88ad135a266c65b83fd01da11a434f86510dee099c72e8cdc8cc7198c37f4783811e3ddc3c14817913a205c05a89609c63226440a80b512391b3602284f10d992a262f78a88921317a44844e1582ae05840104e119be62f923c1c5bf1c8a1e0a15ec08f0579331620083850a023312706c4011ac1382679f89ac8c47041c31186210ca2))) (q (ReplayFast.packedGroup 6 0x17b44044493949230ac6ed849314b9281e2908eae92af074c0ee853f1f1520ce57584448583281c51342a1803a335a142c2a1050a0b840ca82851066255c0ff82c092af0a144ab4be18a4e314a5efcbdf17c1332625c84b317eb02847ce4bc98ffa0c143ef47d397921f4c1a8835b1b212f266c58bf106aa3622395c72b19690e162e584d10709279600e832693ab108c2ed84f2858309d4160497199a233245e447c791d23aba1ecc9f913aa0f644f243df9b5236d41ef8db68f831f2c3e083d90f8d1f4e5f9834d17e90f5e28381a487ab0f543fb83d70fa51fe642c8d3a8f8b35fc4a144958f8a12523eacca1178226c2237c97108dd0f561ea83db0fa91f163e287f89bf7122c1dd4df9890a37b26fbc20105c137c6034838701752f762f58a1697b72f741a78bda9a8314fc7544d3b9c9614e25efcd4117be0d7469d4d4186be0d645ed4c6592e605fa603cbff18ca301a0f4c1e9036534f6021832697c32f8469e835b1a8137866f08be08bff17fc0fc4de79882385a6f0cd3d06a234fa6ecc0f7096537561508ee29b9307bc1604c9d8bee279a4b8c9ef12e1275e2f589d685b3327416c4dc7878612ca6e2c5eb14251fe63fc84510fd9370e099853302e936ee2a0868a9b0b17dc5254c178bee24b22a6c54d0a96294a52fcc1714bd291e52385ed14b535fe2f589469aeb16f46e44bed97da35da6b9c5eb121d35be2f588009abf16ac77049719d3a27ea127c24f12e212da6aac3d5141d297e5238a770932297a60bcf1b182e297a6a1c5eb13cd34c604982c09817106c6054bed97da0d446bd4d2f860a3c54742446f88de27da165c3d706020b2a535cf41096d217e42f8e0c89a737bc2698a6a9a4701f41f684b883b7019c03181da9a4310046504c35825a19c24cec1bf0a1103d64ce80f4944712145dc444f889e1f2a3aac5eb13151bee3aa8a230df52416482890a8ccb19943ef4c0b8aae36125b6ce0d1d590bce1a282f308452ce62648c34942b16946f349eb88fa2db24c1c5d3130504160828ecc936710146ea42778ba6173c0ee827703b518de14a80e2836f00a40db443d967218da136c26d087903ee57780fa8d7316bc35c452b8fb214ac7b744c185fe130426f49918be626ca0e1c5850385080e2a280750405245601d8035122a06920fec1dd03b607f40dd4393978a0e4c06c8c0a8fa30c1418187d0930b116c3f1495d8bd227aa48fc30506062572481c1a10de123ce4fa84b48f7b17a4407444f88b61f7a144c5e9043308644f0844f13b9086622a845b143503d63de899081770a2410c80ba8153122458680a901e902ee05d801b13092296204849b1db1224615182011dc5212e10588f288b311642298a148b4700340ab8f8c8383212c0e044678b46247a137c3fd08cd09b6137826b04da2292137c90304de224268fc5bb06721d22688c56f09c9273e2fa89ce923f16942d3891e9a1f126c07e4d0b816a39ea678c08b19e134165e28b6a99e715143454cf185822662120c59b048133be57c8b4c817b02f46584ce7807e2c3266fc20d10ad336e23e8dea935b3dec05a89ad0ca9281e1808a06937717bc4dd4cd99d72234a4aac5f512a9335e2068c4681d703ac14f4cc5880e32c2661c5c31d6532f62448df8997306a40768cf09577379455d8e3e996f080437c4cb38a8637b2393c7270fbd32c60b4815b004132b64d88cac93730b8416d84b3137212e210dc30f043532b657c8ce298a30f44258447f958a11fc2524c4b8b32172c2658d10988f16fc6af4b618b7e10045b04c35899a1402502c30b140930a623e85e08103002c0404c0b99b60f245e2485590aa020407a4beb828e14d25e2c40308fe2dfe6f580a908f12dc64d8859496c3166c2ca85d108492d2e3148020964b00d42144b1988e6175c2ca4b0f8076077254ec12d03b50c362458a9d084a108c1868af8953b122c20289b115f20c6c21546298c521092544c62b064a38324f5c7ef089e1f8a0f0c27f03c11c0e24d8edc873f0e7c0514395936e12e21c5c5f107290e0624e847307021c0c1c5838d1d81270e46a826f137d215e1fd80b510ae105a10dc9eb043526ae14788e882130a3c4e14005852e38340598004820f0ff479480a2800b041c0028108895f02d45ea4441895e11024cbc2ab00f6123c08949498bda278a44fc201113e3aa247cce411e9123a637a8a9d1ac515562a985550129118623088f908c230d44a4446188c20ac4474890e874726ac58743a1851e0b7a1cfc0ed1e4d09062008a8882d726c4212415d854e10a41208407080a05ac0ae8020873b0e841d1839f073a312a1d1cd730746313a1d0cc511afe0e846ba40af815e1c0a40ece1901e91f6615589968f23027403041c38b1e164c0e1410d891a348c58f80c3103a12e4259803f076a02bc08647758f221dd2012c2050049012602487d88d430124350440f8092103a10dc04904351f3602487cc8a2701242894b058092339a57fc0491c292be60248dd88f0701243c14aa3809236ea54ec0491a3d02b602480ac89a701242694a898092330a0f0c04903c129e60248e508ce701243394a6b80923c0a530c04916490096024802481f7012407d4631809218c205dc0490175288e0248c46940b01246854219809208624fac0491e7127ae0248f7693a301246f849c380922dfa4a9c04912a5) (q (ReplayFast.packedGroup 6 0xc7c5b58d051ee603447c38bcd129d088628a84fb1c221e4c52840b98a2a170c2e0851f0a76240426585cb0046166405c892b1be610f423e81b30442022c049859507e61b7c23684b4887b145428f890101720e36495853b099608c205cce3b0a2a170c2e0853b1202132c2e5859909f6100c05c838d08ce099c21e8f931582377416f443d9cae10f47be82de88cf145423385c70dae19fc2e1890109f616642e585c10a76132c20180b906f20bf42f485f11c2e10441d3884289f714ec258c4850622132c39584fb166e375c70284b089f70f14628446f8be617c46fa845513c511862f985f1125209ac466444b87121d5c2408cb507a2269a191cdf312560c8c2078538838323f4230832f038110761c48757196a03141e283b6882b0264449808b0375102e2f489850f9d0f5622d8414879f172c34442ef85de0aca1c3c3870b290e8e00b801909b50e1e0a489b0810b021400580f2826f389473081368683156c25c42f589a20e8a159c13d15e50ac62f8897485530fc46c042a786f224fa146ca45143d0a2e52a8a73089628da121c48f068108fe01f81fc8047008c3878cda847716bc1194239989227f211bcb7f1e0e036423a4233865e08ea039c073132508c60d980930e55081e0bc817b036507965758a0e80e3102c419404d80e2013428740ad815a110a0efc3d50f81060604f81a482ef079404a416787a232d20b2c5f112a9056629e868a8047008c1458cda82770c247538ec681eb010c01d8d268097024c02540c98f8626bc3e4402398ae0a1401180c19e9a17ac050c5f91315008e158828500460aec15380a102b2059c0b280c901ea155c0dc85231cba0f3c09d832705d60604060891e82770a1401182b10142059c0648cd10a4639741e782bb033604843ed834681eb032401180a1046205940b3815905620a1415d82a70ba617742ce828d01ea38fc72e83cf0336048611982f517ed03d64bb813b064103260508167004608e41588cd10a4631cc67140a199b6077c6688cdb1cba028428e828500460a9c15485df0bba010c06483211a7a0074175812501e6348c1dc83e5057612a409040c181ea17e42f580c081eb1e7c2268e8c819303247b340a199b6077c15880a10aae334466d8e5d0a3a0a1401182bb054e0aa42ef8237079e03d432284b90262063c0d080d90cb205dc1a78d950e6e0b3448240f5850a008c15382b119b614746688e5d046e0f3c05082bb056604c4119820701e908ce6c48bf106ae3632103c55705ea0c1405d8d9a8143336c05081df883a08fa050ccd119b6397428e82b1050a008c15d82a70552177c2ee8233046e0f3c050864503be0eec1c384b883bf19145c681a101b219640bb834f1982046c68b417799f6046468a40a19cba0f3c15d82b3014205dc29a8879028e077c0d2417784860f1426c8cb481430aec72e83cf056605dc1df80a10b061722050c17f040e21e41f980a10349081e0bf8879040e06921e7c853038223ac39988fc82ef14b40bb8242846f177411b8d6082ef14bc4b9817702910e1e04f833b9f3a12ca17ac35d069e2fca166cd171ab60b346b442bf89a21dcc724853682770c9c2c1813a851b0f3c14684d70ff1081e7bf8ef3040e02841de42b38fa60d1c1a28093011a007c66b428d971a0f3c17a833b196903064d089bf13361ccc4e240238046263406080e2848703146528cd703da069211ec093057d08ee25e84fb1b82138205dc0bb1d3628b20afc4d7027715641c340c5811602342af40bb947a3a2c51c40238046057c63c8cda813302640ea4073940228245144023850a08ec4c68cd1004602ec243823d04860a141588cdb1cba31e429085c9029604ec0ca8587051a02cc69180f50aae0aec0398e8d10b6060461b86ab0d62180c34780c508de3162062c3051d0a3c5c7438573148501ce42481c111d611846e786ab12120604352844d1d0e30b403940bb847a090c6f8873b018a02ec0ac84d703d1008e14280230477147471f4023850a008c07ac0f5150617e44df40f58bd626ea011c98d19a208f414282bb0b3a0ac401185470aae38fc72e85210b9224441908587051a02cc07a8e8d0302275c78b8d8f07f6153452040f588c208ec4758305089a060478b8e87179e0acc07a4023850a17ec158898d04860214668823d050a0aec1908cdb1cba31e42e48159033606542c38583051a1fe40598e8d12da275c6c68c551ace2fc46c48d5900460d5c16787550bfd275e4e983050612275a4b6c4610476113447ecbcf0bd601ca475cbd111fa0acc15a88ea85630a144b6423d819208f2121c1651c9d08ee1588460818b172c121823b018a164c2c385911a9107a629e8aa903d214c2504c301060a2822500c303060a28021eccdbd07b135262ce8df10a7a02e2693c3e90a7a377a62bc2850bf519663418d2718ae357432c82629a77027c7c34c298bf217bc4fd498d850a3d9a48fcd971a92149c6cd46618b961982488c5cd18510ac642981c1121212f426f81f3060a247c48882b113192426358868f1db63a3211ec9090479336e1428e3e879f0d0c1e78b8d01262faa345c5cb0d152fde5fb83511b25335e1038ee899a30a144da47f9868e3de43fc41b38366319229cc38f19b50f1e1e38538985739ac2bc86f886ef066c1bb4387870e2aa2450c8a108e92bae1848a3a9493) (ReplayFast.packedGroup 6 0x17c4448880e814f38bc05385e90be2251478c8886814f170c0ce837b014e04241518158814f31741bd8e2f1ea217a40848e170a7a122c630815108f617c436b897d0b8e1e5c17e8e0d014e3da407a8d23183111ee0a8847a86f731742f88f590212319c1bd4109804604221eac30507a9042608484108207040c61b41099c7617a4084826b9c5e09ac7af41098bd238bc0848c5c85ef083442541098a8e1214118814b0be2170c4a2876904163b7c3a584a10ca62a3c0ce86af0f7a153427380fd1f0e042417e83c30bba108c5d882f7057d151e118814b0b86151a156c12d0559105620a81fc89f70c2420c44af80ba0252118ce3b01bf317421d80ab0462099c37f838b0dbe08c4133843b0e6e12bc06f889101560c842f485f10822385c42189d302a201b461f40df91221ba404b80de895f1b7c13a8e2e81931f4406442f996022e3438142318dbe10ec13a80ab04f208c439b82f884631b7c21d82790dfe1b7c21d889104ea12bc11884fa895f170c2578de48f071214706862b169a0c2c06880150f060e523b9caaf03490be62f482f88edf09e407180e70542016406b475f851e1bfa36fc6df08761d5614787379f0e03f41e180e70e03017c35a46df80461b7c05587010dbe0884135843b112217c448c891310262134184872b816a054476483328e0317c466c46df81560e2c21d8221112212be2f885e9147a28444218887061212ba36cc89108751ad604f83f28d4b170c291468b936e12da344c4250c52108c1b980d08cff09fc37f465986321f522adc53b0ab517fe2168a148bf7177c4c145d3880a25a22b9c041122911fe200847e8ad7008c36c45638b9a2c6223bc477131d156e04986de8ab3176c0fe439788b60e5a2a3ceb304460c2427386b30cae151a1c0c6f509120e0404a454d8b36172c29f8df88a8f02dc40b822e8a73156c7c342f99072235451583971002116c17c89ec8a5f0c24273452d88b63aca23bc06500d211da237c5f10cc9113e6e384b8882b00ec20a440b88021f321ffc4850f390e4e1ff8f8e815738ec28f80aa85f309ec37f40fb9e862fd46b140d59a0a2dac5d882eb072502e6200862d0d2e3bac59c831113a902ae62e80ab04620352055c0ab081602e406a827b0e39035606a852d015603ec05c844f08de1a5c17c8ebf1a09113e28a844e8a5b170c75780b90156102c27dc9ff0bbe12e425983c3179a0fca054c48d0196045a040c0810151133e24482a510a912962f485c3094908c607e8bf51f0d02ae21d80ab04621c72258c5db199112962f88de51d660e5c421446d8be21d7a233c15511c102ae28a80ab01ab035405c445d84f20b7a055c0fb017202ac2e18eaf089f121407e8f870f3a0f0c191838d1f2e2ec2191c0fd1f0e341431f42f9880216fc2524251880209445a64255852e1004128cc1b188d02ae0558c5c846309e405c418184f20692055c0b90156035613c86f881531224054881c815702e405585dd1c5902ae06a80fb017213cc2c88583099e02ac15181d502823cec3b740ab81aa02ac11881810ab629ac041418181f613cc26781808463035459c84f2815702e413c80d501f613cc2c88583099e06e4266858f08fa0be411b808504c2063c06f8c410155035605c80230b3237cc11882a509121be44cc89ff1e22094412a80d51c36339c573423181720c8c07d8563125606060dc8de681bf09e406f40fb98ba132c480853b0b9602e42cc8231090a0c546fc851504f2113c201888b040e12cc25c80fb03020fca227c53b0a2a12c44804231817208c421ec201064709e438042318a76172c2cc8cbd0996240457780b90a3e14544958279040e08c40d9832303fe00e40d243a584ce23a205cc5c31d5e02e471d8d631e860f0c244851f199233c41f94397816a15ac75085c686f717c42e18eb311f2379422d837a813b02740ee438d895212ca0aacc1b072502e671d82c3004613742e180b9037a150c7548cfd0a2a080404b86cb034a0a3c28f838d01a60e5c22e85f10cca2efc6418c8918fe009c099815503f10e5e1c68e3b0172150c75480970402145467e86cb0a3e069414782670546008c2cc89110be219942278f590b8e1b5c3278183072e1bdc1158e9f12310e5e4608e0711950e3671d80b918ba150c2cc80111bf102e628f80b886f717a41c68843128a1b5c05a8c7a8443008c71740b9844202e42e183419986116c47c42218172008c2f885e9147a2844421894511ca27ec180820b04d6342a05cc5c31d5e17c4110851f017238ec1d28411090a0d042e185e911f2385c0ce85c51086299422a806d06f6296c4078e0d051e0e5c62743a588062dac4458bb11dfe2f12110c5c31d5e104401185f11eb20e3471d80b90a3e1454110438d8bd2171c4a2826b11c908861108d0f1eb21b5c36d86b5071a20ac421882310763b8441e438d8442343c2e185e911f2385c6f2894514b62a3c036838d04d60cbc2b18f5308760a3c62642219eb2170c2f48e17033a10446f28a6510862514036826b06f6171c36b867f04420e921c6c64f090a2274733422187a63e1a05ccc5d0172145428f853b120238ec2cc82211be60e3448881c919fd0e3628f80b9120214541c682219a1e13ea05cc5c31d5e14542e185c10a3e24042658aef0b9638ec01180b9044210f47088a51064600e4696443d8b32))))) (q (q (q (ReplayFast.packedGroup 6 0x5a40ad840f07010a2615285990022043a07bc711074e01cc133841d01ee131414480ab029603dc2e18abb0bd217c436c44c58e221b7c1d3441d809a0e2c03943a7887601ca1cac48507290dee26586e9120101662a0805900420c3c0cd84f280e701cc25742f9890a144a039c71104ce01cc1bd851f010b23a472e851507fe0cfc3bf80d3083a191c17c84c50a1e00f4042841b0aae3d141d38c6e898b387c03684999b8a283a20ec8e90a2a0ffc19f80d31cba1dfc17c815f0836155c71c8c6f1e8a191c1d3c0ed0325057e243854111d2132c625856d02be32d445a83ab09710dee03982671cba1bb20acc2a51cd614740ac837a86ff034400d866680e701cc28f80730a4201341338a810dfe01346b740738e220b0c13382450ea61d44139865b0cfa1d5c2cc851501ee01cc20e82cb8b9614ec65e40738ea203dc28a8073059627e44428a5911c6210454c8a8d141e28ec4bd85ab065e0c042268e6d041a187c354868d0932130c262868106fe0e9a165c5eb13fa297451f8a1304720b2a039c75100e6107620d841d0836239c52e8a91147e25fc54b823916120fec10684c30cbd10762d085eb110a29644718a8d152628ec4bd84c303520fec1068c770c0d01ce2a08487099615b420e80728eaf1d4c3a886ed809a1dc207bc48501ed0dee1bd841b0dda36ea3a9c7530a3a204428e8c968e9b147428a854106321c3445a83450eae106c2ab81b90e9a17ac4fe8a5d15223a5c1978d508e9b27e44428a59151a25ec549832f0e991d5e2a08319116a132c3334753809a09f46b78a808aab19142aa4667840e199c0d9474f89963192082c04d02091aee35d8c2c863b17a44e1415f82be0084658831d12011af62e9812f198a1af23a6c1a91aa11d2e2f5882a821f123c08746e9925606ca1c7c83911aa02d451541c38a7e0e3c0b381c28aab1ba407443c789a2155404a83c70a211276076802e832725fc2f5897a809b1274026819319311cfe1518df68d5f1abc25747359d8a373a398c5eb1b091cbe52487f48e1b306c4d943918abe2fac1c8801f09ae06ca267c5dd05c10a7614e84ce8b73128c24983f107b212546db429d81960c5c14e45af8aaa3cc212ac02304aa0a5c31580ff01a115b629e808d07060f941db41598a9a0a940ac837b8df2352c0ff837b01010956474878304a908ce0a882328abb1fbc3e787e30e6620222a9c30508ad12be71f849d8b723a0a236c5af0e1a37047704303860635b40f9423b914e0c9421340ff843e35d2026c04d00d2018c00a8009002e0194011819309ba08ec23687510dea224438c87310e0e00ac0b780ff041a02cc06b8bc5182a08b407e874f0ade193424880ed1e1111b611d846d0b722e92236c193009a1d9402681930ab908ee02681930ea21cd2026c71108da064c1338c3d009a08ec19fc0230cfe23a43b7423b84ce064c2368711187a013444887510dfe064c011823b1bca23e43a581510e5e34bc7a3423b947e28c451d89db0a9e08ea026c04d05eb16f4610833e809b1d44759804d090e03da039c487004a12a446d84b5057227d2026c5bd02fa367426e85190ea22244011807311d203cc02684af093a287417a8de511f2067439f87ad1e2d0bd626885530a220bd41e683c119ed127623e849d1c4e15b2257c02511b6069415c84ae809b137403983210296339476b804d11f234bc416410382a2040a11dca31118621a411d8a188e97218c436873310f91cfe1fd844d0e7d1cee0a888568e6f12f460a472f93fa34bc52e47178e66292a388c6af136908ee0a8823a8b533cec12d449790ca054445b445788ae16a419784970c3d1c1642c889b07751c0e26b850088db099c236848501ee30f2236c46d0d5f09f475743d987b229d46aa89f88d43395c04c45c596661d5c5ab8f0d0d4108e611c8a9088db1d4475641938e0611dc0c986af0b8a13740048017004605bc37a8231002a1c1406b873b08d91c1601186f51cee17c426e8009002e05bc03287110e2e1d34382872f02a203b467047038ea6064a357c739032710ec1338e3b0d5e317407b85df090e0b84118819301cd03de25984b9184203dc07346df980a0f941f68c2101290cfe6e5833e8db33acc4218a5b19be25f2357ce3b04ce23a462e46a5843a05e44c442bd8f0e17ac33240a980ee02a20f0c17d04b60af40f0433f979a111419f80948b4f002400c83271e15151e033882080b701dc0b0805b062e032c0234261843a05e413044cf940a18c2250c1d50282069223bc6d91c75118622c8e3a82cf059c2984459804602ba146c4590519070e2418f6d08ed02be05381c3074a02ba0e1c461015d042671b82da815f04242cd80a7015e31740e18f43076612820e1c10918ba029c2cd81c30943004465e41c38942042462e80a7015e166c2e78c2b1c1a319c0c6819f133234c46e481c31ac1128662e80af18ce1374352447b840203ea084c10918b90d062c08e908213029c057848f021201ec2a282a5112235ac7544109815e029c2e181091e860fa41a041099c5e042436b8c611c2d04262f485c70b4e11ec42840fb854a3b8a057c5c31d5e1b6405380fb021208140ff8081099e1bd41c089b7015d03ee05380fb02110dee20183808103133c0408e188213029c1528ee3087503d62e1802319b9029e01185e904d638ec01185e9014e) (ReplayFast.packedGroup 6 0xb6e13c820705a6176c4dc425f840e097c13c8e65057212e45e68a7884bf081c15c8205004a29e41e484b6840f09e447d82db0bba09e475b825f1a3a081a060c0c111f10dfe5e086bc818303041bf8319050a3d3a1c0ce6509710dfe133837f1cba0be21bfc517063217dc18c842d06fe3d9413380c10632350c78f85c90b0a12146b08f8701fa0f0c073809f071a300c682437f86320dfc18c80c10702082c2d983fb0bd60a144f987cf0a3a22444f684971ac90e060268d7286ff17ac4ee431993f60c643f8433f83520c7e46b80a2863327ec4a4851d13d227ec6148987050a1c3c459890d041616b43e58e73174a16d417c858513e2224443081511aca373c1fd86b313b2195c7618ce285f327842f589de85eb17b43d142a989ea370a11fc045047d0a0e0318069077109b6026878c84c30134136425d8a7a112a12dc93f0ab6392212cc0b501da327c7498b12849f0544127425787f615d20acc59902b1093e0118896846f04b425681dc8433141472541c9843234620dcc3fb027506ce4f485eb13d9065e00589e482f726c421341598a8237320aac7df089a1faa08fc347068a0234476407797d22fb2039c7cf10120cbc3f7406f878a157a023c1050a3e09e4026806f00ee011c4748072808f09e403b810500de011c5fc8155090a095c055811f17a60c64019898082ab13c46b0411f8b3209e40d280ab0a822d0c5fd825c80ef3c4c082407381a60be2037c279020a011c5fc8077009a14740378072821f34ec723407394a223a4069877f191d01be13c8105008e2fe403b806f090a34ec03940778a3a09e402684950a2a05ec0e48c0b09961712037c279020a011c127851d090a065c5fc851502b21d34037815b02d213ac27784f1009203641bf8c1b037208da037c2790a2a056428e848517f206940ff807700de3e040aa406f899614ec0d9872500dd01de242859917f218bc2768bfb04b5011e0c781050a3e011c082851d0b3209e408f8a5101a617ec474807704b2061408780aa84b309e40be851d009a302c265853b040d047e08282590d7a047a12cc17d020a09e41278485032e05640828259008d05560aa88cf0505096660d8279049e12140cb88790a3a05f40c2874d01b2096418f841f09da13a41bf8237846e0a0a12cc90108ce0a0a127c51d04f2013424a86bd02f70f641544047820a147c082851d04f201340238a51191e05ec3e3846e82f71474528817d02f605e413c804d0efe23a460584cb0a7606cc03bc0770402058c45d404782f204141278485008e098412bcb070155011e13c8105049e12140cb817d02b209e4082824f090a065c0bc818b08ba095c12c84850b3206145838539008e13a418f8b70808f011c024426182d205aa127c51d04f2013424a86bd16d6072408fc1850155041613c811f049e0e04082824f067e09840d082790a42013437c82f904f20b0c02682450efe320464382bd037a07d43248609183a066c63e42bd84f201346438c810c8a143c0268245033631f42998c1c84c309e408f88e9020a047c127833f1d6e0af415c89b704f212ac290834b009a09842378bbb191a065463e80df07360f72130c04d0a32098215ec24f04f2013437c82bd05ea093c13c81050a42047c19f8eb70df20af402682b9136e3234643856710190cfe127811f020a09e419f838191d2034a19fc17d04f2148402688e904c20be623782f592ba323a130c77f100e1f843da87ff0f361fb41fd820d1346028a127c279023e0414127825b05720e52127c11f020a05ec1ca41c98946124c6c1411f940e0412085c27911f5041608581a102160bd413c810505720b842ef8dd90971042e17a827905f216f413081050e7e0fdc0be82b904fa07241028025078e3e4408f824f096e042c288411f87a2047a129c6f30c8d072613c873f0b7a09840be804d05c21be40d2816f1a02002c02081c9005a094a17cc27d0a450bd613e8d1d0a45041613e8495009a09e461d408f8cca1e1c2a7877a80e701846578b24809b008c25782f5011e1454039808f0a2e0134740875a811f099c082808f067e19fc1ff408f80e60be457781050dea09f403483230ed2005400480d70122023c2b0806300ca1c643b587410aa22f0c38342f9820a224403986f504fa002400b804d0eb605bc06f8c670a450416789827d02090bd603982f50a3a1a7217ac073009a1d743ac4073804601ca141c41b0aae387c3238193033a32e47a2421b8b32043a091c1231df905b6237877e8247301c1aa835b1b41004e60d801280b3048c0b1851f0a86080451a807902da227c0e181a50d4a298402c416d99fa05e40bd81bb0b32172c265828302da086a144c697066a2be20e1c5bf1b3903c64de85ef038501ce0788073112230f20e1c9c3150903c60e1851f01e1070e357807304ce03c428e82890912070a144c07301e20a2428e82671c7e048e2a182a3040233f451a88fb18be168c09182831e750a2635780f10a3a099c0398487038738fc0cbc54302c6166467e889f032e37b2078c04d1ade1ff203bc1630156150c28a8cfd146a227c2dc807702f205ec241840f114206ec07884cb0386008207bc485195a26c4188842280e703dc71d807281ef0e9c388826701ee23a433f86a505ea0be43b740f7883a147c20e871104ce01cc07b86f91a9607fc14480ab0102)) (q (ReplayFast.packedGroup 6 0x113c0448d050719032628b813b145e04ec28b80c911222012064c13b0192023c28b8e5d149e21ec1fd82d31416147453d815105190b4e28b827d126e03242e4859f04ba2a1c28e8f2314f504ee28e80c9011e17242cf85171cba09f42f58a53127628cc53e83fb0416202409d84bf15160974506828d02a2224443f425d9cba23a42e485830a2e1d84243825d085a0e3209dc13b123628341828c6713e50b2e53885eb14dd032601180c8851b0c2478a84fa82bb17b40ae40c98a2e03220efc4b30e3a3992064c1df11b9023e04780b301c5023e064808f0b92161c0598b470a2e1dec474872e83bf17ac46c40c9816617242c2808f0a2e338c0648a7102bb17dc54740c9816617242c2808f0a2e338c2f585ed14dd023e72e808f051a172405985850192338c3988a4681932f7450d408f851a02cc04785c90b0e2d1c2c28e8919c62342047c28d016617242c2808f0192229c51040c98166397428b85c90b0a0a34290808f01c60fc45108b6b084e128c7a98381065e077c3898dae811f147429085c90b0e02cc5a3858511d2338c04782cb0cca057438d80c911621e1a047c0b30b92161467188e90a3a14842c38b470b3e145c3b080e3011e057438d82330ed90b2e29080e900ba0684732833b05250a3614682cb016a0b4c72e882f08aa1fba169c413059602d414685c90b0e02cc5a385171cba148428e82ed08aa0b4a176c413104e1ccc1c742cb851a17242c380b3168e397446485210a3a22dc39988d4851b0a342e4858701662d1c0718934851b0b2c1fd82ed11d2104c14685c90b0e02cc5a3859f0a2e397410580b50a4214740718779011e0e6425e865e85970bb447482cb016a39743a542cb8b92161c0598b471cba0b2a176c5c90b0e02cc5a388d105da397405a85eb105611543f542ed8bd60bb405a82f50a42147422a83191062154c41b42f5882614841c0851d0fee2f2422b42ed8b92161c0598b4711a10a3622f827d05ea0a3417680b50ce90bb6241845f04fa0bb217ac8e908aa117c13e82f4890717242c280b304fa338c22f85ed1e550a3613e85c90b0e02cc5a3828d08bf17242c380b3168e09f444c8585128a117c40a80b5123a338c60b445f84fa1eac22ac2a510e6039a02fc43b1c760a3c22f84550876039c02f8e4081ab26ac07e8f870c7e0c8c75e80d488ff0fb47c344539bea114c2f485f114ed11be051839c88d724dc197892088cf30dc46f40cd97960332186c01b002a0c340cb409780c60c3404b445d8f6e17ac3d9438187a21f3a097c12f0155032638d834b01910a4e149838081530aac054444b89a21c0a216c4870ad9107e0268568883b013466e426d8b8609b2207c35d1f110fde13f86a481eb013407a432393560c8a1eec03b1a450f66706847e87af009c37e8c1c87a317ac18c4397872e28821e3c73314410e9e0268459111d0a76200829c848f099c123439d92d617ac4b3424f849e213a16dc80b0a9620220f9ce851d4a07ca136c2db04d90e660ae877b065e1c7a1cac4cd09e50e462cc8694849f093c498437b8ba62d2a1bbc5ab07f61ca214cc1a9042616c4261854b185a13f414c432980462252176c5eb12310b6e02684590f290b4e2ae8800859717ac463426d804609b2042c0850f4d0afe2cc8cb2815f170c02680af13990af602689cc822b123c155807b022a1f620b7c01700ce0024034816f0a7e14da09ac01f001e05ba02ac135004e0152153c5f912890a362f5889485170a34145425f88ca0e6212ac4850641081e01180d0840b1c9c40641cd9a0e046c65541cb8c8202da08ac115034e2f5a0aec7750f85033624680cd02b90016312800482fb16641654177834e0a9c235416d951a17ac54840898756375c60186ef06420dcc0448b6a82bf166427985cf0b29037e48085150aad03162ab81ed0d963192046c04d0f5102163cc82690f7501961e1809480b3013466c8a8080a3013c0734047804a05da016c2790046172c10382b9018a00b40238e5d00a20814012849f00ca0164345852280b3081c01680230b9603140238051040a00940328279040223a416982b90a76147c04281590e9e072c06f40518046172c062802d008e081c15c82790df2095402884cb0a76147c28a805918ca057c724837a80a309e439f805080cb16fc04640518046172c062802d008e16fc10382b900a20254032808d89a205f42d7406584f2081c15c80c5005a008c2e580470df209540288065012a3974069816d0a46023443c82bd0349023624f8723066e176c7518c6480cb025424f85bf1cba39240328523136e1c8c19b8377090e2d6c176832880cb05f41e340518046031413c86f90b9600b402382070572317c2ef84b9011a16fc72e802313ea26dc04f87730bb217742e581cd00a21b8434c856a80a3002c00780f319fe0e4461882be805b1bd40048023018a0054068806300ca09e4026802d00a1031610382b904f2008c3a88891018a005c00480690dea2bbc0b7825f05b62fac29e823116210b6e5778091010e01a403180190012019c0268ddd1392146429e832507e608c41ce873c84bf02440348067099e27245f540c59122081c15c827904be0b6c2678e6509722fac1e2809500ba031415f83d685b7097c448820705720b6c33989f5136e12c45f542db840e009412f889105720b6c5f583d1096d) (q (ReplayFast.packedGroup 6 0x397401188c680973974025808900de148428e80730632293450b830500ee23a4448882b0e5621aa03bce5d0096291c039c06f0112012c06485c90b3e145c290851d063201cc03b844d1442039c448826310ce02ec11940738a4201bc04485171cba03040398de903be2882039c04b00de14740608a270192148418c832f011201cc28b827d1b3e274c51080e704ba068414680bb1b650306064804b0a420c64197851d0182082c0378089011e1d9c07282c101ae32546b888e901ce224424383dd0342066c02e82df10ee113c4e88c4081af012c28e8a830a42022428b8e5d1bd2077c06b40e5811201cc02585171cba367c6f481df035a36a2060c06f00e6012c06485c90b06145c72e827d128a248448c85210a3a0c64497846b089a0c140f9846d1b3e244c49e8b8d1c962ff2037c073009617242c285171cba01bc290831880df35845d884a314be32841a5806f07e2048c5c680c107be303a060c0c106ba0d6460640c19b4e0d7c5ff408980e6012c11185c90b0a145c72e8521063202246b0842719422ec4368806f07e2297c2518c1b068a048a044c04b0a420c6472e81550096148418c851d00e6088c047827d01122f2464940899856034a039c0730096088c064808f0a2e3974290851d1ea606cc5268a83065e1ff40608077192a022406bc5ed14d10226474813b17c901de72e8a4d08a21134534813b144d01ce17e804b0192023c2e4859f0a2e397413e82c3097a01cc4a2873f109a31a40a88333182a1adc3598657045a083c19986b30c86054449084bd0a420c642358d5f09fe05cc31986091cbe19240d781f9038d01ce10580c9097a0bf404780731d8a138a039c04b0416032425e82fd011e39740a8873f10d6221c1bb8867027617b4438404b8bd6148403980770ff6397428b804b1ea601cc03b8381019217242c283db0fde0cbc2288dad07e20eac25383b108e61c4c6d8407781ae068403980770416032404785c90b0217dc07284cf0dce21d428e808881cb068473240d78bee01dc02580731cba172404780c9041632742c0851704fa039428e8a6d01d21cd40a88421029621d41518201134a1bbc16c40c1861a0dca044ca6d02a21cd2039ce5d0a2e012c7a9808f0b921614474808900e6068406081df02760a4c02e863f1cca147430b894f1bd50306111811917a63e1c0694073811223a472e851700963d4c03b8223011e09f407381190086034400d8073199a35ec124824b1b26326c69f408991d2012c111851d011204ec07381970072035c31b40898b92160c2c28223009614744748e5d0a2e3dac24286890ec212cc25c80890766059c3c0845d0f162004081880a80ef147472e827d124a012c17e80c9126612f426f86b10cf214844878077125a11446764077819209f449984bd00960bf426f86ab0d0a17242cf8e5d124a1484487832f09fe05c435c894100ee09f413187aa80ef032413e8933097a023c03b8c1511ed01de0a58151034a0804428404b819217242c28e5d04fa012c2f589250a3a24cc03b8521121d01de03b892d1ac21ccc48e40778606245c3998ca11239012e2fb8521044601dc08085eb00960304064808f0b92161428b8e5d00de0394474811101a6047c7b5811980e63252088c1a111d2030406485171cba09f40ef826311220a4c6f4828d099e399432283c3071a1c0409283bb08e204441978a5710de0a644b241119a06046468d41018446145c2e480c900ee012c060820b0b0a39742a7854b00de0394474810104160b6c28e8f990fc620047b587810fde066c6a0885702a23872080c5171cba147439f82630176295c53f883f1106113439d40e594960f1c28e8a6c80df068412b404b8182032404785c90b0a145c72e827d00de04042a78111068a04c4025801d001e2f7c125897102ba109c0728f6a8223030408080c10586075c08886cb043204840f78d4f030a062c0f18d2a84331bc4039412181822f1c5de82490242326c006801b0de21cb20f7c6cb06ba0d5c6a68185031634a40f1c99d1615075e12584f9199a2f1c1ae8cc6822337845ed835d06ae34e2037c0c10a2e397410c86eb00de07bc0f182de820304040888db31b560d4460841118222368c1ab8c0082230d3c1ae8c08820304c40258bdf0496332c66a835919a501de28b8e5d020204440eb80770262392c7268bef06ba35e20ebc5c90b0a032428e808f0b3e39740d982f9097a17ac10581d68223040413e85170b92160c064851d0416088c047859f0b0a39742a78111039a13dc16582f903af279c6b089dd03ae1bda165c08f0b92161428b8e5d00ee0d14098801d001e322c0aec0e70e5904462a785490d96012c03b81b313de044445f886480970d141a3801f009504062e485850a2e032428e8223011e39740d0819b04ae0b2c080854f0a96057452b89f714fe1ccc05d410184ae0404648805d1a96034a165c51704fa0a3616f8d310dc5095e732842282bb1474105808f045603242a78e5d0ca6195c33b815d03660be412b89dc82bb03240c781cd09f2153c2a481a1009e39740ae8f6b04c629b438b8a2084c7068412e829303be0f0c380415d8f5e0d9a080c2c31922355c69280351f0a1cfc7328d1301f619142118d3718a633e408082628193032428b815d05950326064813b890a17242c28d6111d239747c385210a3a) (ReplayFast.packedGroup 6 0x5dc58b40ff88b20e2a078c5eb01c9033e06789b081cb299407285f114cd03960258e0881af141429140d18046002408240c98d46152c14540c780f62c32060c0b3022902ee2f88d451eb61b7411740b98bd62702054c4070806101400980a9004102b62e180230be60e9a04cc2b90129023e23788d080e30ba47774069863a03c201dce0d1d5d004e00f853f09b2004a00bc0670205004e0d88102801f121475740098022004c03480090172003c00b803b0b7e10042cd851905dd00ee5628b511e3a174438a8d1f0159004e009800f017210042468eed0b3616fc0048011027a01a401d82ef0e2a0e8c31840138076005c00780b9001201a42df84010b36004415982ef0046004a01dc00f02c200440968cf3080200242cd80111bde16fc0078017017204b4192803b085201c45828129040d00ee00b848d0076081c038c0bb018100ee20080090b3600446f780b9064a2d4200bc009002e00ec00886970802166c2868f2e807718b434b83cd0b361e741a185d10e8d005e34b800f0172002403485bf0802166c307833500220aca007c0b9001201a42df84010b3600ec03880c90c1e003c00b83f7051101c6047803b1c1600242df812d0802166c5a88423018e176c2e881db013201c472b8af88193023c01d869701721bbc1b9829b05d22be4010803901c1023e20083130a8a3484453831b011d005e00b8063074609dc2ca403b80760302056c0230fb9003e18980b9001201a42df812d0802166c5a6810116a22d843d285db0ba20c5c05681db0482003a01dc03b062602e400480690b7e04b4200859b0192004438a80d1169a04043d285db001d034603480110076002406480b90e2a0e8c13a87dd053a050c78e837504020602064c51900770044064803b017200242df812d0802166c6f780d10bb615142148325007e0304100810b0572255a068c12d00760a0406881d504020a5c75640d18192002438a85030802166c69980690b7e3cec132403b819202e401d8545080200242e7859b1bde2a241408eae819302e41408522807701a4096803b01a2032434b80d700121c5403480b909b610042cd813e81af0024064871501a2135428040d1801203242df859b00e1032604784010191023e09681db001216fc2008445165e0ba477580110802166c38a84d31546023a064c5d1084500ee006803b03f902e628f8163001203242008391017103262e88bb90802108c188851508021a9c33d4097811e0342007c4db056600343504009850200245a880c9012e035c007409780120874034812d0802382c0738423012e066c2ac40d780d203242b982011c7d032613c800916d9003e004821f042e100439640098012087410f800f00c60392007c009043e085c034800f052e217c39080d1112219fc13f81e107fd003e004821f043a16fc200800f18da0082007c0c900d2085c10e821f001e00240968067053619fc56680d1169a176c0ec819503f9032610e8069025a150c0b181fc801f1004189848b0a8a22341bd4009843a01a4004812d0802151403c8c23008207f2004c00f001204b420086290bb6123411f840b16a208d420a40698192087410f80ff01ae01a401082f10d2d035e06b812d0b3604442108f70822314fc06485910a6e019c07f821d043e008431682fb067a059a07fc0d70a7e010c020803b0c5603fc189848b1bf60ef41c1823681ff035c0648043008214fc2c8803b01fe2a7401a800f0802044461c85310cf60ce419b8ca28223032406b80430b22031c07f862b006a003c1c08119088e044208cc3f10a7e14c465f86ea81af14fc09686710d2e032406b85910802308c29f84470a621e3c5a841119c0a1122081c17f079614da07fc53f186903a629f85cb0e11035e064821d043e04b429f80e903b6008406b80fe813b00cc04e806081ff032410e812d0a7e03a40ed817a81d303242c8802301fe03a2080c30b16a103fe577816e81d3032410e817b0192087410f80e58042035e2df840118d9032e11488d08193032420080cb16a2172c38a84d70b7e166c222844b066e02b418b86c90fce0f3a065c0c90b961c5426b84cb025a10045a880cb008a08ec05680d6819703245a884010a7e16fc096859b03b6032c0568317079d032e1c282a10195035e10086c315fd032e064853f0b7e04b4200859b03b60f3c13c82011a8200fc7328428819303042df80230b961c5426c84d701ae080409684010b361b0c57c83cf0196032206bc0bf011e16fc1ec40c98a7e1b0c2e58c1b160a2c3c06840c1850238fa047c0ad011d02ee13c80fe811f023c01180d30842087c01180d30b3609442df8939081a004409f40ad8b7e0db449c408f84fe070c005801b002a16fc49c80ad079a0cc2044cd531ad20b24686407f885600e40b54073924617fc52e404b8522012a037c07300dd01f62008b51088a188c221407780fa01fc096863880e7306c0698eeb12b501be3a480d28097008c02588d10192012c039851b00de235425e8e5d1192023c09d8c67118a06e445e406f8bd601ba039c06f0bd6147402588b711a2012c46a8e5d1192032409d87331d1101be011852100961474469807311be239403780c9063211b4468813b118101ce0258073004614744694073804601cc02588d080e7032425e806f0096023c09d825d118206e445c406f8096)))) (q (q (ReplayFast.packedGroup 6 0x2ab40ea81bf007e2b2c0f68972807f16642cb8565110a21dc0a1887a806300040b885990bb2165c2cd85d50b3a00c402c80631586142c2838519031a061455e8acb01422acc0ee8aa7069a15940b08ab91a8a0af40cb803f044e03ec5ec406380b206f401880010a16141c28c818d030a02840328063172a0b3c28440638b2e16741aa8bab1722159428482c305790166285805880a7009c2cb859d0aca35142cc81f700a6054430a8a810cda17cc1f040598002018c01885070a3206340c280a100ca01645d583551769019655b8b4e80b302842cc857b0b36175402c8ba706a22e8440183210c1618341cd866f0c32309c56c83af0a622eb40da82e706fa149c5ba40598b32165c2ce83550aca01645c84063806200042cc85970b3a2b0c283818d030a2b2c5598aa70aca016602c80af1e9500c60008171170a2ac42858b8306aa00a628c80a08007106c5c48b55037e2de2000c00100060f9c457400180c6000c1a5800100522d4c1b8836f174601945b2818d172e00c40b04065804e014c3058e3d17520f5c4bc80dd160500a6001802900ca15dc2cb857d0a32111402f816c80cb0dbc0014031831a039a014c8af000200a4001806306e200c4478834b02e217642ea83e907de1f5c4e881d5011a126c0328231010238ea046c05f00cb17542bd817f02e217640ea84f50b2e106c5c48b5516f206fc71081f680c7000c014836f011a018c27a86e30b2e000c1b7808d00c613d41b88ab9158e00a42eb857b0aee166c2ea857d159604fc0f5818d156601340d686cb07d20fac785817f00ca10fc064408d957a2b1c2bd85770afe165c2ea857d077e0f141e183e307ce2afc2988ac9087e158c22984311405018e001836f06e20004014834b02e217642cb859d0a321b8c565808d031a2acc1708260800700a400081710bae16642cb80a10a4613d40018ab1158e2a9c04a8ab9069e2af41e085050a162b2c5558743023a370c3198a9b0cfa018c04d83ad07e62afc1cd82e5155a079c03284b2812b2a9c56381711562175c2cc85d90b36175419083b50736169c0ee8a9b01ae309c1f283ed0c36182404a874303d62aaa001c0010142049c0998b5306ba2d14001804302b104ce2cc8597000205c429184f5024e142c09980030eee010c16b813d15c504ce05080290b32165c000852309ea049c282850b02660d745ae8af10e8504ce1e08171170e2edc5b287431b8618cc56d867d01360eb43bb83f3175e2e8c1cd82e513a22dda093c0a102e216642cd813b02ee05d2014c0290a3204cc00081710b32166c050813b024e2b1c0bacb8717520d445d18321076a0e6c0ba8ada824f049c0bbc0a102e216642cd835d06ae2e7c5c18321076a0e6c56b8175838a162209dcaa716920d5c5a94133800216642cd836f014204cc5538b5306ba2d141748d3d02b104ce014859906de028428583c109ea166c0bb813307e60c8404d813b02e22ac41ae8b808267028401484f502e204cc5588b5906ba1d0c5c08e43076a182c5948ad0826700a405084f50bae16642cd85d502661c1419e82d7027a34f409dc13b06ba2aac6e18a9a827b2b846e1850e82772d746e18ad4826702843bb813316ba0d74555413389ea04cc0ba8e430c16200c093cab5024e2a8208ec1710bb20fd41f882030136035c5c38b651b862b6a06bc0a10b3604ec3c4408d95722af455382e3155500a601481710b3217642cb852305ba0a1c00080310b32165c291808d02e2176416e82d701ae047455c8aa5156a2a9c0cf894b15660634555813d0c9218244518aa0827b18d409e81bd08c62a6a08ec1951682047458e41958b32165c291834b00a6182c72181710bb20b740ca8b31165a067c595818d1642228c5764195823a046c57e4177973a047459a40d795ca047456e408d82e2176416e800117022ac45c38b7d167a103c3058e43011a067c5bd818d16b2228c57b408d8b2e0a1a018c195157200c45534001833200040d78176805316642cb83710a45000e2cc859b06d61b12000c001171e2acc2cd83710d9a02845c88357172d00062cc85970b3616740d78001011a067a000cab3000606140e6800106de02841ae8b9680032e6c2cc857b0aee165c40f8b9106960002001c003035e06c2001c18501ae2acc0e68b9100520d4405080530a32182c5cb8e3d0e8a2e644b78b8b0366000c5b486d3049a2bea0d9cb9715662e4c0db843515f506c62cc85970b3616740d6808d80d202341828287014106be0b8881a835b05c42ec82e1033f16642cb859b0b3a01a40468309083d035e2cc859706de035a0cac029004e2d120bdcba706ae2eca0b8c1a102f605c20c5c359158d0606230838a82f7067c07341778b3a165c15e85eb083905ce2f88c9882e3067c0b7c1611656046c57d416b84923c3a0b0c59d0b32165c0aec26d1931056616b8ade82ab165c2ce88470d8221720a1c5970b3a013405784590a9e107209fcaab157a13e456540a186320f44050804b11f104f60e281f48277116c5104129950221047a58856824b2a046a2897b1e961cda091c90301f502261668089058a0b1c684412189f235f208fc2a50022056208cc4870223004415f410b8bd22582023ce3b0b863abc21d827b0216039c3b48529031e30840cd8046821717c40268f5b00be171a082c5fd18890406301869b01da) (q (ReplayFast.packedGroup 6 0xac2005c0190442118402386d70c9e034c2a2800b016600d43b180a30296005400e82ab0186027200ec0e508c2034c02386d70c9e088400580b3014600543b1814b0032088c356801d003f0bf438582b0803b122c01a801d04fe108c0c78bf8803b1c3401b401588c2011c36b81830032028401383d50215002e072801901a6151426e801f0036002c00e8015064e0084019879100c23aec04581bb03b1008600a84610032039400f801d01a6137400583270486008201bc545013a00cc2ef8eba804309fc0c78d9d1c7202c200ac01f002a006c245807e803f013c01380190142118402386db0cee1b5c35680d309ba00dc17e80390e163e0c010801f064e002402f83650442054c07280190142118406982b102f208740a580470dae09c432786d5022a028c02481490976160c064882901da1fa4029802e809305e412281a7162e02940768829065a06240d181cc8043118402386d70d5a1c2c0c180190142009c1ea80e501a63b4c02386db0cee1514004848b1366017c010836907a60a0a01bc461008e1b5c0c180190142009c1ea80e50442193c35680d30a8a01940a5803702ae30dc05b804912bd0196069806500f603e42308245008e1b5c327822100320284072803304fe068401380750282073409c807900be03bc115821100ed03be13f81cd014209146bb80f119e901e60a0827f07ee16a203bcd7705fe0c1c082407588c20064019827f01a601d403d8079008e1b5c05082210c9e1ab412281bd00ee017c0c781cd027203bc6a38c8519d203c617f8307014a0412077c1371c4a1c2c31984c1060e397c2fe81ab01de33d2032c2210446006405080f1091e121c245806481e3034c00c80e50a8a3aa423080470dae060c050802707aa170c75d89b31d6101262458f0b009103962e18e3f0b96034c0438c5c81c3080415184a081bb22940134091854a123c04840d381a6385a06bc473004d034e71d8459009a011c36b8c61044103262d28392818f220423340c586020282060c0c109120442060c43d01fe32dc148847b193102f622680a0811b099c4748e3e80530c14014403f889a00fa043c545090e021a006c00d011902ee0968080815f054411740ad980a095425c409b8136267a055c0b70146052c060409b8bd62682000c0011ee10256000838681230004330408d800225da043c0011bd9020600085e08033148400c4045809626d200ccc671d5d004662e80690302056c0c08069002200dc0228019195a1964043809107e63e1a00cc01f003203da022c011021e01a2008c5c31d5e0004034818102b6058c0b48e3b011a020401185c3090a13c427585151c1a00442e083490089023671d818100d20234188816301c20d2405e408d80d2052c02c80230b8631746df8e0d0166017c05d40819c76170c75789ab087501a671d818100d202ac2e1811f1d5d01a60c0812f00b2008c05085c30a5a1292032c5c31a6a0e5c41a40638902009a02cc0230bd209aa02bc001018e2dcc31e899680ab0c140504053855e1ec2022c7a10091009e79f89a901e2009a01fcc67014100c61848d1109f5009e0258a630bd20392000c05503460002001c359014100060008031004e000a018c0530b2e05ca001c001000600c401f804500a605c40d280a10a3205bc02b805902e2176477140598c2219740a585990b2e16742fc806300d209846e786b30cae019402c827304160b5c1164059809a0162032c59d0b2e22ac2f580f480c7159c5ca405582e2206c7474053806200fc02280570c26192c0fc85ef0bea165c54c4045808a05c42cb859d00aa014c559405580aa0004013c5d70b2e009a02ac001008a0b5c54f859b0b3a034c2cb8ac71e860812029c81b0579011600080310ace2b0a01fc031000600042cc8597069600fc5618aab008a2ae402a8aa70a4613d46e18a9b0eee014a02ac34b0b32166c01f8045157200045618ee505d2014e55e8353158d0116000803f03162b0a01fc001007e01144128bb2808b000401f834b02f616642cd83210002000c5b180310bae175417487771dca2b4c56c82a9169d00fe1a58031000616642cd835b06aa00fc5ae8b5f06421ddc366878f07362b3c59d8b670aca19aa01fc35506be0d6c1a580010b32165c01f852309ea2e8c2eb85990b3617542ce8321032e3b9402286cd003e0bac09a83b90df6073c1048b6f15d2396c7198e68807f00c41af834b0b32165c2918b5309ea0d541af835b06961d0c3198619174616642cd83210736309c5d4877715b500c60b88af702362c9a013c28f0fe5000e0188001007e000c0b88b850b3217642cb85d50a4606340c2834b172a2d3c57a804d0c261b2c3258b7503aa06fc0fa82c300c5000e0c6818502e200fc01885990b2e148c1a580270d96000c0328b7b167e2da40298055173614942ab406582e217642ea81d500020b84031c5990b2e1674034815500b3029c7a180ac80070614018803f004e016436581710af6165c2ea80c502fe000a02cc171103638ea013c5990b2e148c1a58171009a2dec59f802700b206f40df887916d1016657a86130c9605c45bd80590bea07ea013c5990b2e148c0268b3f02e22dec1a58027009a01660b8856716f5009e01385990b2e16746a28a8102a207da01fc001158605c455880310af617642ea818d030a2acc553804d0d96) (ReplayFast.packedGroup 6 0x1cd40a88046800b254c00283c30792008c09180171dc60b5400d8108802f024c2ee85df05a2051c29a83b71a62067404180d1009a310c5f08c4e800b02642bc80fb0af237541578491002e02ac6f2808b04a601d4076849d0c7619a40028eb2802f124415785791baa0304045801f002e00d40038f8700160c8c6b083ab0ea9007e04580b71c46034c052801f1d65006e026802d1bc9003604b84d1003607a428a85850b26002c00640b78ebe0382052c00b015203843c987551f0e03641f68d61180602da01bc075056e0a1406980a917c6007e03980150bd6379405e83fb05ee00bc20b80870d0e1b9430185e70c0a2f9c2a481a70149001e0398047006e289410983fb010238fc06980230ebe007c05e841710ae1a1c3488151029e053430186930c02195c21c84370dee036c06180cd02d6001c52184c681df195434784fb1d6502be28f800080ff054460f80ae8043000403f8c15004100b615780d3005a0674711833f00e903461298e2300da01e2012c1ff004a127c06840e9803e02d400b40e584de0672071c0ab09650386025808081a702cc02587930101018e0908d86803702c403181e9016e006c07940d1890e23ca050c3630141033e1b080a0819b0cb405040cb869a0282064c3530141031e1a780a081870cbc05040c188ca12a205dc4651c31009e23a8026816f11e401340b18712009a055c49b004d02a623e8026814f102401340978b9a009a021c043012d02160268084814b3e4c0ce409d814223f40e088eb185e214a04acec91c56139434885711da100060008770811f0004092408b80021f12043c001025102060008c9880e70004039407f8002093a03dc00102d901e6000849880ef000411c40758002064a034c0011e95019e0008e5880cb00040f240618002106a015c0010055017e000871880b7000452c40598002283a029c001108101260008884808f0004444404180022a6201cc001142500de000897e806b000452e40338002251a017c00112f5008600088f4803f0004473401d8002250a00bc0011089005600086268023150418783948017100c01340019c7631740058f8700160004008837f07150046008827911d2011c36b864f004608c40a58015002209e40058017090a113c00cc6b501cd00460058011002f147c00b400b88ee31742f485f1002e007400c814b0442002c4a2888705ee25f476a864d0c06007c71d8a951486072c15781f10742203a00fc01712fa007400c814b19860884005825b06f238ec0be884304b226b401389eb14b50076110800b008e1b5c32785f112fa028c059880f04fe038a00cc51f00d1005e000838a802b002c22e80b71269004e63580268017013402c400180020134230400181a6170c00580190002163c2c984050806118402386d70d5a193c00a82310296139c27082fd0ae2007400b853f0026040c03380cf136201041148dbf1d55005e23080470dae1ab400580150462052c27085710c9e008c00b401d8046118402386d70d5a002c00a8231029613842b8864f0032034c00e854d0195007623080470dae1ab400580150462052c00f40178452119a00ac461008e1b5c35680190002002c06982ab091a005c019801509ce0bf406684670ec602cc780802f03a2045a00ac0d30032118426e814b003a1ce40a58021006a118402386d70d7e1ab400c80010806009c2c9858f0b16161400a80d3097e3d7473f80a1034e016c4d88179012900d6000801901a6002c00b89c68043034c23d80208067034c000858b0e120062017c0010b26006459180d30016005c23080470dae1ab461b84e708ce0bf43b185f5016623fc6df89910043118400c80d309ba034200bc403080a163c29f80170151004e5d880128003006400580d309ba00841188461003a006400580210462123406982ab008e1b5c35680010032271c62e8ceb0e1500860a5802101a60064074814b0032029c02386d70d5a139c17e8d61014e011c36b86ad09c215c43278023019500860118461008e1b5c356801f8c9e031a00ec2010a8e11ec068401988c2330c02386d70d5a002c06985c31c760054297814b0462030475740158822002e00584810b9a034c2a280bb0032005407282148033005400584810b9a08841118461008e1b5c35f86ad01a6151425f870b186e0bf40a5852b0bea020415182ad013500562f4800b01a600542e685f50be60e740438958802b118402386d70c9e088405180b3003202840c18e850016120406985450b9a02041518b6b1d19002e072822108c2011c36b818704e2193c36a80d3004e0054055800b019212fc2f4883f01da37f4095802e8017088423080470dae193c00a827101a602ac013800b001225442308221008e1b5c13880ed005e0abc2f4846101a600243f7846101a6002458a89ce8017118402386d70c9e088400a80a30166002c0c180190142009c1ea85e90f0a1f8a00ac22108c2011c36b801d01661d8c0a580e501a60054004800b0a8a17d400f894d04f2038200fc01f003a02cc23080150442011c36b86ad0e160bf425f87630042328200fc0e50561007623080470dae0394356801f003a00540728c75056212fc23080d3001200842f889628043162c1fc82210446118402386d70c9e1b5406985a50c0208942f9808f010e059200ec461008e1b5c07286ad186e))) (q (ReplayFast.packedGroup 6 0x194c2f78677101e01440504011800600140058023006200bc01a8011004a006c098803d0b0a030c6bd80bd003200e40048423084a039c17e80b3009e1bdc03780a08023008c021800b005e00c40018005004a04c400780c301ce013c01d80108007009400a800107a6004c0058049000e12dc25c8de9001202a40018d310181012600983d3015a001a008c247031e0042023c0bd0031003e01e892104d2231a001c00f0006364c6cc80cb1b19000e0018d91018e362a001c00301923622022c03f01cd003e007809c8087003c0424041801e3d9a000c70f000100fe14a8000807b003c04d403b801e0aea01cc00f0f7500de00787be806b003c4544033801e22b2018c00f138100be0078906805b003c485402b801e272a014c00f1389009e2f78a8e800b003c0028027004630cc1348e52804f0014619804d054e17bc002401f8a7a019a002c0010a2e000472e800f000a005400f8c33009a026c0138dad0186003c05c4027801e392c6f483471b7236dc11e85e4800b00040078015003e271428e89bf004a026c0618dad1ea600146d280551d19009672e8000803f00540008e5d001e026c05e8e8d001212e40034005801200147a982f2803b003c729401b8b92000200cc00f1d19005e2d8854b0986030c32f40158a420002009c51d000100465e3824917e5003e0258000801b07344938063086610c465d400b8a2e0002004c001009612144da4007808a000671f80011d5e00440048001001e002c757800701c235847c389ab016e1d541d5800c8023038400280d4801f00047578485000a0082003c0070a3e005a003c001000e0dfc2914007800203843aa8eae8003008c0008de30025000603a80130bd6006c1118e3f1d5e3acc12980190012388c003800f0002005c0a880290129003e07683fd041a00f4310864d0d0e265458d822d083200e4035814b05fa121c2a08010800f004c71f8eaf002a17ac0048e23009a00cc00d82230032094c759820d0152003c05b803500e6001c0e483fb0922215c20b84b50296054434683d3000219dc340802500721504038851505fa01dc0674015802617ac00d82231c7e01fc7598eaf04a600647118f7b0caa1894347801d00f22654007801507f6007c077802a803b121c01d80350966124433180aa80273abc0168eb31c7e034c24380231a8a00c408c8541009200bc009817d054a086c6e88dd3033a0d042c6809703520e94083831f05fa0abc30e815e802738fc2a0802f023201240118d45090e034c759805300260134633801d01da00f4310864d0d0e2c6c64f8e2b00d6052c17e801187760044480844f04bd007671f801d00923acc02080e3006d004e2a0802f0232012424380d301461934301803b00b600f400980a7015606740758026807b180c1fe80ed0202011a01dc0d30146195434783fb007e105a018c02d004638fc7598031005e00ec02d80011a8a083401e815d00121d7c05e8086807b0fec06980a30caa1a3c6338055083100ee0008d4501a6015c152808d01220124034802f033a06a40e58c63063d00c600080231a8a38fc0698eb3005e00c46b1808d0156041c6338054806338fc243801700620374055805e806338fc7598487005e008c1fe8be300a603b46a280d308d20e7c34f804d0ca2002401d402d804638fc00480811c7e3abc02185710ade351401880d31d660164016814b045a195434784190ebe0312016cd451c7e145403d84c3033a05f4480851f007a3844016404380623abc032814b1c7e038402180491a8a016475988e90aaa014c016806d0a3e031470889010a2a037c0308c5a80cb3514032820d005d019602c8eb3009235140188e3f1d5e034c020822d0c9a195434d862500ca016c007802f07fa26547c782530bc605f4072406587f616ac30040319c7e034c75980590002019403f80231a8a01a40188ec9065501fe0048e3e80fb02f40618d7a80e313cc48084bb0992067430386bb00f5007e05a801e80bf029c22080d68027132c2e580b1002624fc0f48167028a017a037c6790ca9019e0588cb480bf029c1c84031861208b476486550d1e00c2021c28f01c100ae05780c4804b03141d4401981d22892007c0a901c5002644880e0800b0064015800f00be38fc00283f1090a005c2dd8c70800b00140158080800b122c0158e3f00123abc259847f112206440128005074100667c38042801f304c0158e3f00560204147802b00be02040078eaf097214a400c400f8056003a02fc02b0086288c28c80171c7d00ee01d8000808700ac757403b80d23514767801c805700ec2908517005500ee28e85b70a421d24021803b00e1010e73a8521004616dc78e851700dd00ee20085b70886174c2db87490a42145c775402b8b6e01f2004c0090a3a00243168697079a00ec18a85150d9d00260118281001e0a045a6802b017e002471f82a51d5e383407e8f4301561b1c05d811280572d340158043158900ae004804d158a1a5c17e82e900560fdc677402b8002398c015879700bd011e14f819c805b016402980671032012200dc01b1d5d008601084b28037006c71f4021889e030200fc3fb0831005e0708891004601ec069808f004601ec00b8de4803726ac070401781a600040708891097a005c03f8e22802f03844488001097a034c026802101c22244069820b0bd6) (q (ReplayFast.packedGroup 3 0x17e4004c0230022004c0218025001e0024023803b0d06068402240098046004c021800700361614012800f000600140058131002200240868423089e039c0d087e50d6a066c1cd803b0d06022421a87b9184a32a43358ca68027001c0058013004e0042009c025002200740128003000a002c0988013003200446bd804714b60ad401d8d688033248403e89188027006c2c28003000a002c01281310022004c0048423084a113c17e80b3003224bc194892117aa030c42687a7163e039c3f2805d033606840e989d101110066012801100320076061877c8033008c00e80090036161421280b308460bf400880031cfa) (ReplayFast.packedGroup 2 0x41007e00540008025000e003c01e80050186000a002c00f0012002c2f58028800700440c78003000a027c00d8583001e00f400581310012008c2f5802d0066082c00980171a620f141e182470019005e47783f30042007a009c5570056152c00b8db3085e333a008c00f0012039c2f58036801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21552 : (runProg 6 (evenMask 217) (s21552,get4 s21552 0) p21552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h15 h64 h75 h80 h84 h93 h108 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4893 u12 12) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1219 84),Z5715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),Z6862,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨Z296,(R Z5307 u120 120),Z296,Z296⟩,⟨(R u84 Z1429 84),(R Z5860 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),Z7097,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3675⟩,⟨⟨Z654,Z5437,Z654,Z654⟩,⟨Z1723,(R Z6212 u75 75),Z1723,Z1723⟩,⟨(R u116 Z2642 116),Z7380,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4064⟩,⟨⟨(R u84 Z997 84),Z5588,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6502,Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z7759 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4750 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4990 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u93 93),(R Z5771 u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2180,Z6900,Z2180,Z2180⟩,Z3451⟩,⟨⟨(R u71 Z370 71),Z5342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1539 126),(R Z5962 u75 75),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2449 u79 79),(R Z7181 u75 75),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3739⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5478 u120 120),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1759,(R Z6298 u80 80),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7515,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4340⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5624 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,Z6610,Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7800,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4801 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5054 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1339,(R Z5793 u120 120),Z1339,Z1339⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6955 u108 108),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3531⟩,⟨⟨Z478,(R Z5379 u120 120),Z478,Z478⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6008,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z7258 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3805⟩,⟨⟨(R u65 Z849 65),(R Z5505 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z6366,Z1813,Z1813⟩,⟨(R u126 Z2815 126),(R Z7623 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4584⟩,⟨⟨Z1079,(R Z5644 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z6748 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3069 u127 127),(R Z4838 u12 12)⟩⟩,⟨⟨⟨Z189,(R Z5255 u120 120),Z189,Z189⟩,⟨(R Z1391 u75 75),Z5821,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2265 u12 12),Z7054,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3589⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5414 u127 127),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6118,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7316 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u84 Z902 84),(R (R Z5550 u93 93) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1839 u52 52),Z6428,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2877 u127 127),Z7705,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4716⟩,⟨⟨(R u71 Z1163 71),(R Z5679 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6814 u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R (R u126 Z3210 126) u128 128),(R Z4866 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4897 u12 12) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6868,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩,⟨⟨(R u71 Z319 71),(R Z5312 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1434 84),Z5864,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),(R Z7124 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5441,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R Z6236 u80 80),Z1729,Z1729⟩,⟨(R u116 Z2647 116),(R Z7437 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u84 Z1002 84),Z5596,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,Z6530,Z1905,Z1905⟩,⟨(R u121 Z2958 121),Z7769,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4781 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5025,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5777,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2187,Z6918,Z2187,Z2187⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R Z5349 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1545 126),Z5976,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7191 u75 75) u80 80),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3773⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5491 u120 120),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1763,(R Z6308 u80 80),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z7539,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4360 u120 120)⟩,⟨⟨Z1032,(R Z5629 u120 120),Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6638 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7812 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4811 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1347,Z5800,Z1347,Z1347⟩,⟨(R Z2241 u75 75),(R Z6988 u108 108),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3547⟩,⟨⟨Z482,(R Z5389 u127 127),Z482,Z482⟩,⟨Z1614,Z6018,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z7268 u75 75) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z859,(R Z5509 u93 93),Z859,Z859⟩,⟨Z1817,Z6374,Z1817,Z1817⟩,⟨Z2825,(R Z7656 u108 108),Z2825,Z2825⟩,Z4624⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5648,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z6760 u75 75) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3120 u108 108) u128 128),(R Z4843 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5275,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1395,(R Z5840 u120 120),Z1395,Z1395⟩,⟨(R (R Z2318 u46 46) u61 61),Z7060,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5419 u93 93),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z6142,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2589 116),Z7333,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3976 u12 12)⟩,⟨⟨(R u84 Z906 84),(R Z5570 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1844 u52 52),Z6454,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2939 57),Z7734,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4728 u120 120) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z5695 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z6840,Z2067,Z2067⟩,(R u64 (R u62 Z3265 62) 64),(R Z4872 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4903 u12 12) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1245 57),(R (R Z5751 u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z6880 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨(R u71 Z326 71),Z5322,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1438 84),(R Z5868 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z7136,Z2401,Z2401⟩,Z3715⟩,⟨⟨(R Z701 u80 80),Z5454,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1746,Z6252,Z1746,Z1746⟩,⟨Z2665,(R (R Z7449 u80 80) u108 108),Z2665,Z2665⟩,(R Z4244 u120 120)⟩,⟨⟨(R u84 Z1007 84),Z5608,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6542,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7777,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4787 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5039 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1319,Z5781,Z1319,Z1319⟩,⟨Z2194,Z6924,Z2194,Z2194⟩,Z3498⟩,⟨⟨(R Z436 u75 75),Z5356,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1554,Z5986,Z1554,Z1554⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7238 u75 75),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3782⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5497,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6318 u80 80),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2766,(R Z7593 u108 108),Z2766,Z2766⟩,(R Z4416 u93 93)⟩,⟨⟨Z1056,Z5633,Z1056,Z1056⟩,⟨Z1961,(R Z6660 u108 108),Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R Z7827 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4822 u12 12) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z5221 u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1368,Z5809,Z1368,Z1368⟩,⟨Z2247,Z6996,Z2247,Z2247⟩,Z3566⟩,⟨⟨Z487,(R Z5402 u127 127),Z487,Z487⟩,⟨Z1633,Z6058,Z1633,Z1633⟩,⟨(R u121 Z2544 121),(R (R Z7283 u75 75) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3841⟩,⟨⟨Z882,(R Z5516 u93 93),Z882,Z882⟩,⟨Z1822,Z6384,Z1822,Z1822⟩,⟨Z2836,Z7672,Z2836,Z2836⟩,(R Z4648 u127 127)⟩,⟨⟨Z1121,(R Z5652 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6770,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3198 126),(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5295 u120 120),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5846 u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2336,(R Z7068 u80 80),Z2336,Z2336⟩,Z3642⟩,⟨⟨Z632,(R Z5427 u93 93),Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z6180 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),Z7342,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4002 u12 12)⟩,⟨⟨Z917,(R (R Z5578 u93 93) u120 120),Z917,Z917⟩,⟨(R u116 Z1856 116),Z6468,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2946 57),Z7741,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4737 u12 12) u93 93)⟩,⟨⟨Z1182,(R Z5699 u120 120),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z6848,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3275 62) 64),(R Z4876 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1270 121),Z5759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6887,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u71 Z363 71),(R Z5326 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5872 u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R Z7175 u75 75),Z2413,Z2413⟩,Z3730⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5470 u120 120),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1755,Z6284,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7457 u80 80) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4308⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5615,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1923,Z6558,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7787 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4796 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5046 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1331,(R Z5785 u127 127),Z1331,Z1331⟩,⟨Z2212,(R Z6936 u80 80),Z2212,Z2212⟩,Z3505⟩,⟨⟨(R Z462 u12 12),(R Z5370 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,Z5998,Z1584,Z1584⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z7248 u75 75),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3787⟩,⟨⟨(R u1 Z825 1),Z5501,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,(R Z6348 u80 80),Z1799,Z1799⟩,⟨Z2771,Z7605,Z2771,Z2771⟩,(R Z4468 u127 127)⟩,⟨⟨(R Z1074 u93 93),(R Z5637 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1974,Z6732,Z1974,Z1974⟩,⟨(R u121 Z3048 121),(R Z7845 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4828 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5243,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1385,(R Z5814 u120 120),Z1385,Z1385⟩,⟨Z2254,Z7008,Z2254,Z2254⟩,Z3572⟩,⟨⟨Z492,(R Z5409 u120 120),Z492,Z492⟩,⟨(R Z1654 u128 128),Z6082,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2551 121),(R Z7295 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861⟩,⟨⟨(R u84 Z892 84),(R (R Z5520 u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,Z6406,Z1829,Z1829⟩,⟨(R (R Z2873 u120 120) u127 127),Z7697,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4684 u120 120)⟩,⟨⟨Z1126,(R Z5669 u120 120),Z1126,Z1126⟩,⟨Z2044,Z6807,Z2044,Z2044⟩,(R u126 Z3206 126),(R Z4861 u12 12)⟩⟩,⟨⟨⟨Z292,Z5303,Z292,Z292⟩,⟨(R u84 Z1425 84),(R Z5852 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2346,(R Z7074 u80 80),Z2346,Z2346⟩,Z3658⟩,⟨⟨(R Z650 u93 93),Z5431,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R Z6192 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7361,Z2632,Z2632⟩,(R (R Z4038 u12 12) u120 120)⟩,⟨⟨(R u84 Z945 84),(R (R Z5583 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z6490,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z7747,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4745 u12 12)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5705 u120 120),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,(R u64 (R u62 Z3279 62) 64),(R Z4887 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4894 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1220 84),Z5723,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6864,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3320⟩,⟨⟨Z297,(R Z5309 u127 127),Z297,Z297⟩,⟨Z1430,(R (R Z5861 u120 120) u127 127),Z1430,Z1430⟩,⟨(R u126 Z2384 126),(R Z7103 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3691⟩,⟨⟨Z657,Z5438,Z657,Z657⟩,⟨Z1724,(R (R Z6218 u75 75) u108 108),Z1724,Z1724⟩,⟨(R u116 Z2643 116),Z7382,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4108⟩,⟨⟨(R u84 Z998 84),Z5590,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1900,Z6506,Z1900,Z1900⟩,⟨(R u121 Z2955 121),(R Z7763 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4768 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4999 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,Z5772,Z1288,Z1288⟩,⟨(R Z2183 u108 108),(R Z6901 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454⟩,⟨⟨(R u1 Z389 1),Z5345,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),Z5968,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z7184 u75 75) u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3741⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5479,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1760,(R Z6300 u80 80),Z1760,Z1760⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7518 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4344⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5625,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,(R Z6614 u108 108),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7802,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4806 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5055 u120 120) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1340,Z5794,Z1340,Z1340⟩,⟨(R (R Z2238 u75 75) u108 108),Z6972,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3534⟩,⟨⟨Z479,Z5380,Z479,Z479⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z7262 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨(R u65 Z853 65),(R Z5506 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6368,Z1814,Z1814⟩,⟨(R u126 Z2816 126),(R Z7639 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4596⟩,⟨⟨Z1082,Z5645,Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6750 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071,(R Z4839 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5256,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1392 u75 75),(R Z5835 u120 120),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2268 u12 12),Z7056,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3591⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5415 u120 120),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7320,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3875⟩,⟨⟨(R u84 Z903 84),(R (R Z5556 u93 93) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1841 u52 52),Z6430,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u64 Z2887 64),(R Z7708 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4720 u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z5690 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z6818,Z2057,Z2057⟩,(R u64 Z3217 64),(R (R Z4867 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4900 u12 12) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1239 57),(R Z5744 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6874 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨(R u71 Z321 71),Z5316,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1435 84),(R Z5865 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),Z7129,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨Z683,(R Z5442 u127 127),Z683,Z683⟩,⟨Z1740,Z6240,Z1740,Z1740⟩,⟨(R u116 Z2649 116),(R (R Z7440 u80 80) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4196⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5597 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1908,Z6534,Z1908,Z1908⟩,⟨(R u121 Z2959 121),Z7771,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4783 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5026 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5778 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z6920,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3470⟩,⟨⟨(R u65 Z421 65),Z5350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z5978,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z7217 u75 75),Z2454,Z2454⟩,Z3775⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5492,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1764,(R Z6310 u80 80),Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7548 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4364⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5630,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1951,Z6650,Z1951,Z1951⟩,⟨(R u57 Z3030 57),(R Z7814 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4812 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5209,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1349,(R Z5801 u127 127),Z1349,Z1349⟩,⟨Z2243,Z6993,Z2243,Z2243⟩,Z3550⟩,⟨⟨Z484,(R Z5394 u120 120),Z484,Z484⟩,⟨(R u64 Z1616 64),Z6026,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2538 121),(R Z7271 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3835⟩,⟨⟨Z864,(R Z5511 u93 93),Z864,Z864⟩,⟨Z1818,Z6376,Z1818,Z1818⟩,⟨Z2826,Z7659,Z2826,Z2826⟩,Z4636⟩,⟨⟨Z1103,(R Z5649 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6765,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4846 u12 12) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5282 u120 120),Z247,Z247⟩,⟨Z1398,Z5841,Z1398,Z1398⟩,⟨(R (R Z2320 u46 46) u61 61),Z7061,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z599,(R Z5421 u93 93),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z6172 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2590 116),Z7334,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z3984 u12 12)⟩,⟨⟨Z907,(R (R Z5571 u93 93) u127 127),Z907,Z907⟩,⟨Z1845,Z6456,Z1845,Z1845⟩,⟨(R u57 Z2940 57),(R Z7737 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4732 u127 127)⟩,⟨⟨(R u71 Z1172 71),Z5696,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6841,Z2069,Z2069⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z4873 u12 12) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4963 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1248 57),(R Z5752 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z6884 u75 75),Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u71 Z332 71),Z5323,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,(R Z5869 u120 120),Z1439,Z1439⟩,⟨Z2402,(R Z7148 u108 108),Z2402,Z2402⟩,Z3716⟩,⟨⟨(R Z702 u80 80),(R Z5461 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1749,Z6256,Z1749,Z1749⟩,⟨(R u116 Z2694 116),(R Z7452 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4248⟩,⟨⟨(R u84 Z1008 84),Z5609,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,Z6546,Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R Z7778 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4790 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1320,(R Z5782 u127 127),Z1320,Z1320⟩,⟨Z2196,Z6929,Z2196,Z2196⟩,Z3500⟩,⟨⟨Z440,(R Z5360 u120 120),Z440,Z440⟩,⟨Z1557,Z5990,Z1557,Z1557⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7239 u75 75),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3783⟩,⟨⟨(R u1 Z814 1),(R Z5498 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6328 u80 80),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2767,Z7598,Z2767,Z2767⟩,(R Z4458 u120 120)⟩,⟨⟨(R Z1070 u93 93),Z5634,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1962,(R Z6674 u108 108),Z1962,Z1962⟩,⟨(R u57 Z3034 57),(R Z7829 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4823 u12 12) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5222 u93 93),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1372,(R Z5810 u127 127),Z1372,Z1372⟩,⟨Z2248,Z7000,Z2248,Z2248⟩,Z3568⟩,⟨⟨Z489,(R Z5405 u120 120),Z489,Z489⟩,⟨Z1634,Z6068,Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z7286 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨Z884,(R Z5517 u93 93),Z884,Z884⟩,⟨Z1823,(R Z6386 u108 108),Z1823,Z1823⟩,⟨Z2863,Z7690,Z2863,Z2863⟩,(R Z4664 u120 120)⟩,⟨⟨Z1123,(R Z5660 u120 120),Z1123,Z1123⟩,⟨Z2030,(R Z6775 u108 108),Z2030,Z2030⟩,(R u126 Z3199 126),(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5296,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5848,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2342,(R Z7070 u80 80),Z2342,Z2342⟩,Z3649⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5428 u93 93) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1700 65),(R Z6184 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z7349 u108 108),Z2611,Z2611⟩,(R Z4004 u12 12)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5580 u93 93) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1857,Z6472,Z1857,Z1857⟩,⟨(R u57 Z2947 57),Z7742,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4738 u12 12)⟩,⟨⟨Z1197,(R Z5701 u127 127),Z1197,Z1197⟩,⟨(R Z2079 u120 120),Z6849,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z4882 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4984,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1271 121),(R Z5760 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6889,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u71 Z364 71),(R Z5336 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5954,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z7176 u75 75),Z2428,Z2428⟩,Z3733⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5471,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1756,Z6292,Z1756,Z1756⟩,⟨(R u116 Z2706 116),(R Z7473 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4328⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5616 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,Z6566,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7793 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4797 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5048 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1336,(R Z5786 u120 120),Z1336,Z1336⟩,⟨Z2226,(R Z6937 u80 80),Z2226,Z2226⟩,Z3517⟩,⟨⟨Z469,Z5371,Z469,Z469⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6000,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2507,(R Z7250 u75 75),Z2507,Z2507⟩,Z3789⟩,⟨⟨(R u65 Z843 65),(R Z5502 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6350,Z1802,Z1802⟩,⟨(R u126 Z2803 126),Z7607,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4544 u120 120)⟩,⟨⟨(R Z1075 u93 93),(R Z5640 u120 120),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1975,Z6738,Z1975,Z1975⟩,(R u121 Z3058 121),(R (R Z4835 u12 12) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5244 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1388 u75 75),(R (R Z5815 u120 120) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2256,Z7015,Z2256,Z2256⟩,Z3582⟩,⟨⟨Z509,Z5410,Z509,Z509⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6086 u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2556,(R Z7296 u80 80),Z2556,Z2556⟩,Z3862⟩,⟨⟨(R u84 Z894 84),(R (R Z5531 u93 93) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R Z2874 u120 120),Z7698,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4688⟩,⟨⟨Z1127,Z5670,Z1127,Z1127⟩,⟨Z2047,Z6810,Z2047,Z2047⟩,(R u126 Z3207 126),(R Z4862 u12 12)⟩⟩,⟨⟨⟨Z293,(R Z5304 u120 120),Z293,Z293⟩,⟨Z1426,(R Z5854 u120 120),Z1426,Z1426⟩,⟨Z2347,(R Z7081 u80 80),Z2347,Z2347⟩,Z3661⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5432,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1706,(R Z6194 u75 75),Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z7362,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4044 u12 12)⟩,⟨⟨(R u84 Z948 84),(R (R Z5584 u93 93) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z6494,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z7750 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4746 u12 12)⟩,⟨⟨(R (R Z1208 u8 8) u20 20),(R (R Z5706 u120 120) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u57 Z2086 57),Z6858,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z4888 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4895 u12 12) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1225 84),Z5736,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z6865 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨Z298,(R Z5310 u120 120),Z298,Z298⟩,⟨(R u84 Z1431 84),(R Z5862 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),Z7108,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3696⟩,⟨⟨Z663,Z5439,Z663,Z663⟩,⟨Z1726,(R Z6224 u75 75),Z1726,Z1726⟩,⟨(R u116 Z2645 116),(R Z7392 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5591,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1902,Z6514,Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z7765 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4772 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5000,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R Z5773 u127 127),Z1296,Z1296⟩,⟨(R Z2185 u108 108),(R (R Z6902 u75 75) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3456⟩,⟨⟨(R u1 Z392 1),Z5347,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R Z5970 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7185 u75 75),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3756⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5480 u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1761,(R Z6304 u80 80),Z1761,Z1761⟩,⟨Z2719,Z7530,Z2719,Z2719⟩,Z4348⟩,⟨⟨(R u84 Z1017 84),Z5626,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6632,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z7808 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4807 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5056 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5798,Z1341,Z1341⟩,⟨(R (R Z2239 u75 75) u108 108),Z6973,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3545⟩,⟨⟨Z480,(R Z5381 u127 127),Z480,Z480⟩,⟨Z1611,Z6012,Z1611,Z1611⟩,⟨(R u57 Z2521 57),(R Z7264 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R (R Z5507 u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,⟨(R u126 Z2818 126),Z7643,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4608⟩,⟨⟨Z1088,(R Z5646 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z6753 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 Z3090 64),(R Z4840 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1393 u75 75),(R (R Z5836 u120 120) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2295,Z7057,Z2295,Z2295⟩,Z3593⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5416 u120 120) u127 127),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u1 Z1666 1),Z6134,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7329,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u84 Z904 84),(R (R Z5558 u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1842 u52 52),(R Z6434 u108 108),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2888,(R Z7714 u108 108),Z2888,Z2888⟩,(R Z4724 u120 120)⟩,⟨⟨(R u71 Z1167 71),Z5691,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6832,Z2058,Z2058⟩,Z3231,(R Z4868 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4901 u12 12) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1242 57),(R Z5746 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6875,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨(R u71 Z322 71),Z5317,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1436,(R Z5866 u120 120),Z1436,Z1436⟩,⟨(R u126 Z2393 126),Z7132,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨(R Z699 u80 80),(R Z5451 u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1743,Z6244,Z1743,Z1743⟩,⟨Z2655,(R Z7446 u80 80),Z2655,Z2655⟩,Z4236⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5598,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,Z6536,Z1911,Z1911⟩,⟨(R u121 Z2960 121),(R Z7772 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4784 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5027,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5779,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z6922,Z2189,Z2189⟩,Z3471⟩,⟨⟨(R u65 Z422 65),(R Z5351 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u93 93),Z5982,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2461,(R Z7220 u75 75),Z2461,Z2461⟩,Z3776⟩,⟨⟨(R u15 Z761 15),(R Z5493 u127 127),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1767,(R Z6314 u80 80),Z1767,Z1767⟩,⟨Z2757,Z7569,Z2757,Z2757⟩,(R Z4368 u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5631 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1954,Z6654,Z1954,Z1954⟩,⟨(R u57 Z3031 57),(R Z7823 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4814 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5219 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,(R Z5804 u120 120),Z1358,Z1358⟩,⟨Z2244,Z6994,Z2244,Z2244⟩,Z3563⟩,⟨⟨Z485,(R Z5400 u120 120),Z485,Z485⟩,⟨Z1623,Z6048,Z1623,Z1623⟩,⟨(R u121 Z2541 121),(R (R Z7274 u75 75) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839⟩,⟨⟨Z869,(R Z5512 u93 93),Z869,Z869⟩,⟨Z1819,Z6380,Z1819,Z1819⟩,⟨Z2827,Z7660,Z2827,Z2827⟩,(R Z4640 u120 120)⟩,⟨⟨Z1107,(R Z5650 u120 120),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6767,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4847 u12 12)⟩⟩,⟨⟨⟨Z267,Z5283,Z267,Z267⟩,⟨Z1401,(R Z5842 u127 127),Z1401,Z1401⟩,⟨Z2332,(R Z7064 u108 108),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z609,(R Z5425 u93 93),Z609,Z609⟩,⟨(R u65 Z1694 65),(R (R Z6174 u75 75) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2598 116),(R Z7339 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z3988 u12 12)⟩,⟨⟨Z909,(R (R Z5576 u93 93) u127 127),Z909,Z909⟩,⟨(R u116 Z1847 116),Z6460,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2941 57),Z7738,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4734 u12 12)⟩,⟨⟨(R u71 Z1174 71),(R Z5697 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z6844 u108 108),Z2071,Z2071⟩,(R u64 (R u62 Z3267 62) 64),(R Z4874 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4965 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1254 57),Z5757,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6885,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5324 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1440 84),(R (R Z5870 u120 120) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2404,(R Z7154 u108 108),Z2404,Z2404⟩,Z3727⟩,⟨⟨Z703,Z5462,Z703,Z703⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7453 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5610,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1921,Z6550,Z1921,Z1921⟩,⟨(R u121 Z2964 121),Z7781,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4793 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5041 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1322,(R Z5783 u120 120),Z1322,Z1322⟩,⟨Z2198,(R Z6932 u80 80),Z2198,Z2198⟩,Z3501⟩,⟨⟨Z459,Z5361,Z459,Z459⟩,⟨Z1560,Z5994,Z1560,Z1560⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7241 u75 75),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3784⟩,⟨⟨(R u1 Z817 1),Z5499,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,(R (R Z6334 u80 80) u108 108),Z1793,Z1793⟩,⟨Z2769,Z7602,Z2769,Z2769⟩,Z4464⟩,⟨⟨Z1072,(R Z5635 u120 120),Z1072,Z1072⟩,⟨Z1963,Z6686,Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z7837 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4824 u12 12) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5231 u93 93),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1374,Z5812,Z1374,Z1374⟩,⟨Z2250,Z7001,Z2250,Z2250⟩,Z3569⟩,⟨⟨Z490,(R Z5407 u127 127),Z490,Z490⟩,⟨Z1637,Z6070,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R Z7289 u75 75) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R (R Z5518 u93 93) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,Z6398,Z1825,Z1825⟩,⟨Z2864,(R Z7693 u108 108),Z2864,Z2864⟩,Z4668⟩,⟨⟨Z1124,Z5661,Z1124,Z1124⟩,⟨Z2041,Z6794,Z2041,Z2041⟩,(R u126 Z3204 126),(R (R Z4856 u12 12) u120 120)⟩⟩,⟨⟨⟨Z289,(R Z5297 u127 127),Z289,Z289⟩,⟨Z1421,(R Z5850 u120 120),Z1421,Z1421⟩,⟨Z2344,(R Z7072 u80 80),Z2344,Z2344⟩,Z3653⟩,⟨⟨(R Z647 u79 79),(R Z5429 u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1701 65),(R Z6188 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7358 u108 108),Z2613,Z2613⟩,(R Z4028 u12 12)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5581 u93 93) u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1860 116),Z6474,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7743,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4739 u12 12)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5702 u120 120),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2081 u120 120),Z6851,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3277 62) 64),(R Z4884 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4988 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z5766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2169,Z6891,Z2169,Z2169⟩,Z3413⟩,⟨⟨(R u71 Z366 71),(R (R Z5339 u93 93) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5956,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,(R Z7177 u75 75),Z2429,Z2429⟩,Z3735⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5472 u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1757,(R Z6294 u80 80),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7505,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4332⟩,⟨⟨(R u84 Z1013 84),Z5617,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,(R Z6586 u108 108),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7798,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4798 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5051 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1337,(R (R Z5787 u120 120) u127 127),Z1337,Z1337⟩,⟨Z2232,(R Z6938 u80 80),Z2232,Z2232⟩,Z3519⟩,⟨⟨Z470,(R Z5372 u127 127),Z470,Z470⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6002,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7252 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R Z5503 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6358,Z1805,Z1805⟩,⟨(R u126 Z2806 126),(R Z7608 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4548⟩,⟨⟨Z1076,Z5641,Z1076,Z1076⟩,⟨Z1976,Z6741,Z1976,Z1976⟩,(R u121 Z3059 121),(R Z4836 u12 12)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5245,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1389,(R Z5816 u127 127),Z1389,Z1389⟩,⟨Z2259,(R Z7037 u75 75),Z2259,Z2259⟩,Z3585⟩,⟨⟨(R u15 Z512 15),(R Z5411 u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6110 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2560,(R Z7297 u80 80),Z2560,Z2560⟩,Z3864⟩,⟨⟨Z895,(R Z5532 u93 93),Z895,Z895⟩,⟨Z1833,Z6418,Z1833,Z1833⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7701 u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4692 u127 127)⟩,⟨⟨Z1128,(R Z5671 u127 127),Z1128,Z1128⟩,⟨(R (R Z2052 u8 8) u39 39),Z6811,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u126 Z3208 126),(R Z4863 u12 12)⟩⟩,⟨⟨⟨Z294,Z5305,Z294,Z294⟩,⟨Z1427,(R Z5856 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z7085,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩,⟨⟨Z652,Z5433,Z652,Z652⟩,⟨Z1712,(R Z6198 u75 75),Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z7366 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4046 u12 12) u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6498,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2952 121),Z7751,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4748 u12 12) u120 120)⟩,⟨⟨(R u84 Z1209 84),(R Z5707 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),(R Z6859 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317,(R (R Z4891 u12 12) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4896 u12 12),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1232 u120 120),(R Z5740 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325⟩,⟨⟨(R u71 Z318 71),(R (R Z5311 u120 120) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1433,(R Z5863 u120 120),Z1433,Z1433⟩,⟨(R u126 Z2388 126),Z7118,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5440 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1728,(R Z6232 u75 75),Z1728,Z1728⟩,⟨(R u116 Z2646 116),(R Z7413 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4116⟩,⟨⟨(R u84 Z1001 84),(R Z5595 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,(R Z6518 u108 108),Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z7767,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4774 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5001 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1302,(R Z5776 u120 120),Z1302,Z1302⟩,⟨(R Z2186 u108 108),(R Z6905 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3458⟩,⟨⟨(R u1 Z398 1),Z5348,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),Z5974,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7188 u75 75) u80 80),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3763⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5487 u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1762,(R Z6306 u80 80),Z1762,Z1762⟩,⟨Z2735,(R Z7535 u108 108),Z2735,Z2735⟩,Z4356⟩,⟨⟨Z1023,Z5627,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6634,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7809,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4810 u12 12) u120 120)⟩⟩,⟨⟨⟨Z87,Z5206,Z87,Z87⟩,⟨Z1346,(R Z5799 u120 120),Z1346,Z1346⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6978 u108 108),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3546⟩,⟨⟨Z481,(R Z5387 u120 120),Z481,Z481⟩,⟨Z1612,(R Z6014 u108 108),Z1612,Z1612⟩,⟨Z2530,(R Z7265 u75 75),Z2530,Z2530⟩,Z3830⟩,⟨⟨(R u65 Z856 65),(R Z5508 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z6372,Z1816,Z1816⟩,⟨(R Z2821 u120 120),Z7644,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4620 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5647 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z6757 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3095 u52 52) u58 58),(R Z4842 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1394,(R Z5837 u127 127),Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u61 61),Z7058,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3594⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5417 u127 127),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),Z6136,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7332,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u84 Z905 84),(R (R Z5569 u93 93) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1843 u52 52),Z6446,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u64 Z2898 64),Z7733,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R u71 Z1169 71),(R Z5692 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z6833,Z2061,Z2061⟩,(R Z3237 u61 61),(R Z4869 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4902 u12 12) u120 120) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1244 57),(R Z5750 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z6878 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u71 Z325 71),Z5320,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1437 84),(R (R Z5867 u120 120) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2394 126),(R Z7133 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨(R Z700 u80 80),(R Z5453 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1744,Z6248,Z1744,Z1744⟩,⟨Z2659,(R Z7448 u80 80),Z2659,Z2659⟩,Z4240⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5606,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,Z6538,Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z7775,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4786 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5028 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5780 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2193,Z6923,Z2193,Z2193⟩,Z3489⟩,⟨⟨(R u65 Z431 65),Z5353,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨(R u64 Z2464 64),(R Z7229 u75 75),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3780⟩,⟨⟨Z774,(R Z5496 u120 120),Z774,Z774⟩,⟨Z1773,(R Z6316 u80 80),Z1773,Z1773⟩,⟨Z2761,Z7590,Z2761,Z2761⟩,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5632,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1957,(R Z6658 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7824,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4819 u12 12) u93 93)⟩⟩,⟨⟨⟨Z141,Z5220,Z141,Z141⟩,⟨Z1364,(R Z5808 u120 120),Z1364,Z1364⟩,⟨Z2245,Z6995,Z2245,Z2245⟩,Z3564⟩,⟨⟨Z486,Z5401,Z486,Z486⟩,⟨(R u64 Z1624 64),Z6050,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2542 121),(R Z7277 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩,⟨⟨Z881,(R Z5515 u93 93),Z881,Z881⟩,⟨Z1820,Z6382,Z1820,Z1820⟩,⟨Z2830,(R Z7669 u108 108),Z2830,Z2830⟩,Z4644⟩,⟨⟨Z1108,(R (R Z5651 u120 120) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6768,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3197 126),(R (R Z4848 u12 12) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5284 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1407,(R Z5844 u120 120),Z1407,Z1407⟩,⟨Z2334,Z7067,Z2334,Z2334⟩,Z3620⟩,⟨⟨Z618,(R Z5426 u93 93),Z618,Z618⟩,⟨(R u65 Z1695 65),(R (R Z6176 u75 75) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2599 116),Z7340,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z3996 u12 12) u93 93)⟩,⟨⟨Z915,(R Z5577 u93 93),Z915,Z915⟩,⟨(R u116 Z1850 116),Z6466,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2945 57),Z7740,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4735 u12 12)⟩,⟨⟨(R u71 Z1175 71),Z5698,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z6847,Z2074,Z2074⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4875 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4978 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1265 121),(R Z5758 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6886 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),Z5325,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R Z5871 u127 127),Z1461,Z1461⟩,⟨Z2407,(R Z7174 u75 75),Z2407,Z2407⟩,Z3729⟩,⟨⟨(R Z704 u80 80),(R Z5463 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1753,Z6272,Z1753,Z1753⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7454 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u84 Z1010 84),(R Z5614 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1922,(R Z6554 u108 108),Z1922,Z1922⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7783 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4794 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5044 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1326,Z5784,Z1326,Z1326⟩,⟨Z2210,(R Z6934 u80 80),Z2210,Z2210⟩,Z3503⟩,⟨⟨(R Z461 u12 12),(R Z5362 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1566,Z5996,Z1566,Z1566⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z7244 u75 75) u108 108),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R Z5500 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z6340 u80 80),Z1796,Z1796⟩,⟨Z2770,Z7604,Z2770,Z2770⟩,(R Z4466 u127 127)⟩,⟨⟨(R Z1073 u93 93),Z5636,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1971,(R Z6698 u108 108),Z1971,Z1971⟩,⟨(R u121 Z3047 121),(R Z7843 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4825 u12 12) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z5234 u93 93) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1378,(R Z5813 u127 127),Z1378,Z1378⟩,⟨Z2253,(R Z7005 u108 108),Z2253,Z2253⟩,Z3570⟩,⟨⟨Z491,Z5408,Z491,Z491⟩,⟨Z1643,Z6074,Z1643,Z1643⟩,⟨(R u121 Z2550 121),(R Z7293 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨(R u84 Z891 84),(R Z5519 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z6404,Z1827,Z1827⟩,⟨(R (R Z2872 u120 120) u127 127),Z7696,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4672 u127 127)⟩,⟨⟨Z1125,(R Z5662 u127 127),Z1125,Z1125⟩,⟨Z2042,Z6795,Z2042,Z2042⟩,(R u126 Z3205 126),(R Z4859 u12 12)⟩⟩,⟨⟨⟨Z290,(R Z5300 u120 120),Z290,Z290⟩,⟨(R u84 Z1422 84),(R (R Z5851 u120 120) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2345,(R Z7073 u80 80),Z2345,Z2345⟩,Z3656⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5430 u93 93) u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1703 65),(R Z6190 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,Z7359,Z2626,Z2626⟩,(R Z4036 u12 12)⟩,⟨⟨(R u84 Z944 84),(R Z5582 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1866 u108 108),(R Z6478 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2949 121),(R Z7744 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4742 u12 12)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5704 u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2082 u120 120),(R Z6852 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4886 u12 12) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4989,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z5770,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,Z3415⟩,⟨⟨(R u71 Z367 71),Z5341,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5958,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R Z7179 u75 75),Z2432,Z2432⟩,Z3737⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5476,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1758,(R Z6296 u80 80),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7508 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4336⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5622 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,Z6602,Z1928,Z1928⟩,⟨Z3018,(R Z7799 u108 108),Z3018,Z3018⟩,(R Z4800 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5053 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1338,(R Z5788 u127 127),Z1338,Z1338⟩,⟨(R Z2236 u108 108),Z6951,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3521⟩,⟨⟨Z473,Z5375,Z473,Z473⟩,⟨(R (R Z1604 u79 79) u127 127),Z6006,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z7253 u75 75) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨(R u65 Z847 65),Z5504,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,Z6362,Z1808,Z1808⟩,⟨(R u126 Z2807 126),(R Z7614 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4580 u120 120)⟩,⟨⟨Z1077,(R Z5642 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z6744 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121),(R (R Z4837 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5246 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1390 u75 75),(R Z5820 u120 120),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2264 u12 12),(R (R Z7038 u75 75) u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3586⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5412 u120 120),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6114,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7299 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u84 Z901 84),(R Z5547 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,Z6422,Z1836,Z1836⟩,⟨(R (R Z2876 u120 120) u127 127),Z7704,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4712 u120 120)⟩,⟨⟨(R u71 Z1158 71),(R Z5677 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6813,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u126 Z3209 126),(R (R Z4865 u12 12) u120 120)⟩⟩,⟨⟨⟨Z295,(R Z5306 u127 127),Z295,Z295⟩,⟨(R u84 Z1428 84),(R Z5859 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),(R Z7091 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3672⟩,⟨⟨Z653,Z5436,Z653,Z653⟩,⟨Z1715,(R Z6200 u75 75),Z1715,Z1715⟩,⟨(R Z2637 u52 52),Z7367,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4048 u12 12) u127 127)⟩,⟨⟨Z969,(R (R Z5586 u93 93) u127 127),Z969,Z969⟩,⟨(R (R Z1897 u5 5) u39 39),Z6500,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2953 121),Z7754,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4749 u12 12)⟩,⟨⟨(R u84 Z1213 84),(R Z5714 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z6860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318,(R Z4892 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21552 ok21552)
