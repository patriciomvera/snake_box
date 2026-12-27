import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s31577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 1071978769453793374) (lf 90117)) (node (lf 12013854883) (lf 15435874358) (lf 12013854883) (lf 12013854883)) (node (lf 14027448525) (lf 1144046255204073536) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 792710507210866700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 614411) (lf 17046790270) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 9150639019429028773972) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 1080981565829988406) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 9372063008604333998182) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 738678305724858400) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 954846689523875864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99739700883462732043010058) (lf 1144037459110920250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 738665111585325064) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 8191210143922015158310) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 3539327) (lf 1071961172301643838) (lf 1335431)) (node (lf 126455045701766) (lf 13690830912) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 8486484170782192386124) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 7674521155976508391444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385055) (lf 131950724382774) (lf 385055) (lf 385055)) (node (lf 1515699) (lf 139654083887216) (lf 1515699) (lf 1515699)) (node (lf 52232909840411) (lf 9371972927815693402198) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 792716003695263766) (lf 1040507) (lf 1040507))) (node (node (lf 14295441557) (lf 1026943869671735392) (lf 14295441557) (lf 14295441557)) (node (lf 55531042086981) (lf 1080989262411497526) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 96765278486576) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 101165807894560) (lf 3277089) (lf 3277089))) (node (node (lf 1279072873855746060) (lf 9150503878454858579992) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1679437) (lf 981896874993221696) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 792708307113869320) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 891806191687614506) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 1053925884748972056) (lf 1071971067906293840) (lf 2483200005)) (node (lf 58827831894059) (lf 126457528238156) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726248130400632900) (lf 9150621000632472748108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 720657311219318804) (lf 958515) (lf 958515))) (node (node (lf 1695919) (lf 128652189450298) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 119852807749686) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869901) (lf 8855473103149164445786) (lf 6241869901) (lf 6241869901)) (node (lf 140204243271870) (lf 891795196571336726) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 13745439023113) (lf 1117024658043895920) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377247941) (lf 123151745286202) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 5682263782215928414216) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 747687704002871332) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 9371909843336049639448) (lf 10671579287) (lf 10671579287)) (node (lf 114362968260748) (lf 1144030862041055296) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207784521898) (lf 5903624713299868942348) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359079) (lf 855780693203468336) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8855419056655101018196) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 7231979442191768993812) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 131948912050187) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956087) (lf 1117004865827602486) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 9150666047623862812768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 7010510430214329516058) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 136349643374616) (lf 101715094462601) (lf 101715094462601)) (node (lf 127008023044291) (lf 1117009263874179130) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369781412) (lf 6125012661583527231496) (lf 15369781412) (lf 15369781412)) (node (lf 3162439) (lf 828759099599880230) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954585) (lf 8634112137980363456536) (lf 123705863954585) (lf 123705863954585)) (node (lf 14966989007) (lf 1035951066443415616) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 6051225687487578062860) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441009) (lf 936853188446388286) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 891817185730150462) (lf 286731)) (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 8412670172889455689804) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 101164465717260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1663115) (lf 9328656438) (lf 1663115) (lf 1663115)) (node (lf 7583834161) (lf 128658162139236) (lf 7583834161) (lf 7583834161)) (node (lf 66526963769429) (lf 9372062998708729348180) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 720658410730946582) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 1008923973604081750) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1026940568519524406) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 9372063014101892137072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 747685504979615776) (lf 3490073) (lf 3490073))) (node (node (lf 119857371897994) (lf 1143997876692008984) (lf 119857371897994) (lf 119857371897994)) (node (lf 129206509478091) (lf 1117018059967332410) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071983720075411622) (lf 828753600028393480) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 891803991590617126) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 8781587036667273412678) (lf 1597579)) (node (lf 7046750245) (lf 15033172032) (lf 7046750245) (lf 7046750245)) (node (lf 14295916739) (lf 8412724216084984234060) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992464) (lf 6125012668180596998164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187975) (lf 139647037456438) (lf 1187975) (lf 1187975)) (node (lf 1466517) (lf 116553870164022) (lf 1466517) (lf 1466517)) (node (lf 104576584816600607743361050) (lf 9150639020528540401750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007725) (lf 855785094336987158) (lf 1007725) (lf 1007725))) (node (node (lf 47832447000599) (lf 1080989262411497483) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940561512599404548) (lf 1080990361923141686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709957996704) (lf 12348989528) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457321) (lf 7674701306558673305632) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 8486457120597125791768) (lf 4228128799) (lf 4228128799)) (node (lf 59928551710733) (lf 1053954470104891456) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030211084331) (lf 101164197281800) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 93465468403754) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 1116976279532273688) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 139651667968076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 9371999943915899535436) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 747678908983590932) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 139647037456442) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 128649974513718) (lf 34638576050203) (lf 34638576050203)) (node (lf 794717) (lf 9150666044325327929434) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 8781587010278994346006) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 1144050654123114616) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172895966150788) (lf 131948912050234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 666607517547266056) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 792723700276658212) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 9371927857734559154200) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 1035945568885194816) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 6493920523659648335884) (lf 7315742797) (lf 7315742797)) (node (lf 3228009) (lf 8191246178216592326704) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 8486511196778003169364) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 8191210134026410508308) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 139647305891904) (lf 11879587985) (lf 11879587985)) (node (lf 17047216302) (lf 1008922871206674486) (lf 17047216302) (lf 17047216302)) (node (lf 123710025195735) (lf 9371981942711529554020) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 7010528444612839030810) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349897) (lf 918817891968008216) (lf 101715631349897) (lf 101715631349897)) (node (lf 14027382921) (lf 1053959967663112250) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 792724800862027814) (lf 3293511) (lf 3293511))) (node (node (lf 123156108132504) (lf 8855491081263790243864) (lf 123156108132504) (lf 123156108132504)) (node (lf 16040714443) (lf 1035953265466703936) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 7010456379322219577356) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359091) (lf 936856486981271620) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 909831584239665214) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 14362001466) (lf 125355399856260) (lf 125355399856260)) (node (lf 132506252353741) (lf 9150539935839179931724) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 8191210129628363997196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918813498284261508) (lf 117656804573238) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131953275027600) (lf 128658296356966) (lf 131953275027600) (lf 131953275027600)) (node (lf 12691792317210438565912) (lf 8412724221582542372950) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 13872496543863466164312) (lf 6494001593950499291158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5704458261) (lf 1117010364661170262) (lf 5704458261) (lf 5704458261)) (node (lf 13624729795) (lf 1026943867054456886) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 87968782680096) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 7674638256163890004000) (lf 3293467) (lf 3293467))) (node (node (lf 2214813709) (lf 1035911484024553496) (lf 2214813709) (lf 2214813709)) (node (lf 129206509461699) (lf 1117019159478976570) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454243941) (lf 747672310840082440) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178841) (lf 91266445148198) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 83571943882776) (lf 8781650087062056714310) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 16107044928) (lf 3288637449) (lf 3288637449)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 693635712381304852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302667) (lf 112159514787898) (lf 1302667) (lf 1302667)) (node (lf 12416491669) (lf 125351036928054) (lf 12416491669) (lf 12416491669)) (node (lf 120410684874907) (lf 8412724223781565628506) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 101165136936982) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546408279781031942) (lf 1053968765970890854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369543875) (lf 1117021358502264886) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 999903578733396030) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 891800694129475616) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 9371900836136794882072) (lf 6375596059) (lf 6375596059)) (node (lf 51132458639373) (lf 963886874261880896) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133265261609002) (lf 855758701897170952) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440993) (lf 936849889374634032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1105974) (lf 11074117765) (lf 11074117765)) (node (lf 128654538793098) (lf 125358553464916) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112082825364) (lf 8412679184486756958292) (lf 117112082825364) (lf 117112082825364)) (node (lf 811059) (lf 7010555462912068419604) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 116557561364544) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 954875276826345526) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 8855464099248444571744) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 6125039693076896153626) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 112160387203096) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736546106338197510) (lf 1080976068271767610) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 6124994647185017716744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 101166076330020) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293663) (lf 8855446045267516456984) (lf 53330676293663) (lf 53330676293663)) (node (lf 5302214727) (lf 1144031961552699456) (lf 5302214727) (lf 5302214727)) (node (lf 13429734148749317144652) (lf 7305577262904345001996) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457387) (lf 936845485422542896) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9731907717) (lf 15436177510) (lf 9731907717) (lf 9731907717)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951430) (lf 8486529211176512684116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 936830092259754004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1117004866834595916) (lf 1204243) (lf 1204243)) (node (lf 139650795946142) (lf 1080980466318344246) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025162911) (lf 9150666049822886068324) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244303) (lf 909828290133966874) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 1008889885857595416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 114362498449544) (lf 1008926169741606970) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029808136231) (lf 7010483398720960593928) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 475190) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1144039658134208576) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 6272613637970259607564) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506547) (lf 936859785516154954) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 999903577189843006) (lf 1335429)) (node (lf 6912663591) (lf 15704342586) (lf 6912663591) (lf 6912663591)) (node (lf 16174948497) (lf 8855401037858544992332) (lf 16174948497) (lf 16174948497)) (node (lf 9372022478413690945710) (lf 5903633724897170210836) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 253969) (lf 123154631229494) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 9371954913417183887446) (lf 1794139) (lf 1794139)) (node (lf 2040054) (lf 747680008495218710) (lf 2040054) (lf 2040054))) (node (node (lf 117108257235091) (lf 1080983766665396314) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235375299) (lf 1117015860944044086) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 91267720347686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 855785095008075808) (lf 3490077) (lf 3490077))) (node (node (lf 6241296397) (lf 1143997876692058136) (lf 6241296397) (lf 6241296397)) (node (lf 8634004080183119200394) (lf 1117024657037197370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161895) (lf 7010528434717234380808) (lf 7584161895) (lf 7584161895)) (node (lf 3359067) (lf 999900283755282474) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 963853892201398296) (lf 1071967769371279434) (lf 4630585349)) (node (lf 1333122667527847972) (lf 117661435084876) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1744981) (lf 9150611993433217990732) (lf 1744981) (lf 1744981)) (node (lf 132507124760752) (lf 828750302298767380) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 119856096297018) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 139646432919606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410617757850) (lf 8486529214475047567450) (lf 120410617757850) (lf 120410617757850)) (node (lf 14093884496544902398014) (lf 855766398478565398) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963857191877664902) (lf 1144040758250029158) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15369609413) (lf 112155286831162) (lf 15369609413) (lf 15369609413)) (node (lf 15772459235) (lf 5903588682303826657288) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 1071944679627096096) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 8486466127796380549144) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 1035944469373550656) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 8781541966586139164680) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391845) (lf 7231979457584931782704) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 1105984) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 123151745286151) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244511) (lf 1026932871938015286) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701911) (lf 9150621011627589025888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 720660608680460314) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503777987) (lf 981901273039798330) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 7453160220494521352200) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 828755801064947750) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 8634103130781108699160) (lf 6510092321) (lf 6510092321)) (node (lf 7449731143) (lf 1080983764853276736) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 1071953475720118320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 16643981323) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 8855473099850629562452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523800631) (lf 999880488116797460) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047604256) (lf 1008923970718318646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 9150639029324633423974) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157))) (node (node (lf 3959676955) (lf 1080947480969265176) (lf 3959676955) (lf 3959676955)) (node (lf 1663051) (lf 1144034160575987770) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 101166210678822) (lf 3244369) (lf 3244369))) (node (node (lf 11476967587) (lf 14362001462) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502292496) (lf 1144040757645852736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735783) (lf 828753600296828940) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408249) (lf 999913478834339920) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 882809986475393086) (lf 155653)) (node (lf 15235080355) (lf 15704342582) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573325) (lf 1144050653250650176) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485287) (lf 8781442889593360089100) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155211) (lf 9060171830) (lf 1155211) (lf 1155211)) (node (lf 4362477615) (lf 136354475212896) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 9371999948313946046548) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 6493974572352735019030) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1117010363385823286) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 9150666053121420951658) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277079) (lf 738678306798600224) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 963853888912834584) (lf 120407194820755) (lf 120407194820755)) (node (lf 99740291179273090748661770) (lf 1035953265466703930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 738665112659066888) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 855775195645329446) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 9328607239) (lf 909835982286176326) (lf 1597575)) (node (lf 126455515504774) (lf 14227767360) (lf 126455515504774) (lf 126455515504774)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 675621313871790100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647199) (lf 136347495350279) (lf 647199) (lf 647199)) (node (lf 12416606373) (lf 139654620758136) (lf 12416606373) (lf 12416606373)) (node (lf 50033349713947) (lf 8855473100950141190230) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007723) (lf 8191147084731138834454) (lf 1007723) (lf 1007723))) (node (node (lf 14295408773) (lf 1080987065200279648) (lf 14295408773) (lf 14295408773)) (node (lf 55531042021381) (lf 1117018059967332406) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101313232) (lf 104465953628222) (lf 15101313232) (lf 15101313232)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 1008918473160097856) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098345) (lf 792708308187611144) (lf 8121098345) (lf 8121098345)) (node (lf 3162463) (lf 909820589123387434) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630683653) (lf 1053925885017407512) (lf 130849266532440) (lf 4630683653)) (node (lf 58827831861283) (lf 128656551526476) (lf 58827831861283) (lf 58827831861283)) (node (lf 102762974726248130400632852) (lf 9371981929517390020684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007735) (lf 7010501419716539875348) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 131948912001035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 93696104730988573316399126) (lf 123151745286198) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761947) (lf 9150621008329054142554) (lf 761947) (lf 761947)) (node (lf 140204243140798) (lf 909809594007109654) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 48929945346069) (lf 1117024658312331376) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289221) (lf 125351036977210) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 747687705076613156) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 8265123213309972791320) (lf 12819095707) (lf 12819095707)) (node (lf 112713499443340) (lf 981902372551442496) (lf 112713499443340) (lf 112713499443340)) (node (lf 1071985919098699946) (lf 6051198665889813790732) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408231) (lf 8781505959779352690736) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 14228217940) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 9150566961834990714964) (lf 52232641372183) (lf 52232641372183)) (node (lf 135255098540210) (lf 7453340371076686266388) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715081) (lf 131950724382784) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705591) (lf 1144026463994478646) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 7305658335394219212826) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 139648178307096) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489704943750) (lf 1144030862041055290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 828747002958528520) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211591) (lf 7010555472807673069606) (lf 3211591) (lf 3211591))) (node (node (lf 123705863905425) (lf 8855473066865280729112) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040730831) (lf 1053965465221333056) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324303) (lf 6125012663782550487052) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457393) (lf 104465953390654) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 8191246185913173721150) (lf 548875)) (node (lf 6778298403) (lf 524346) (lf 6778298403) (lf 6778298403)) (node (lf 15101206733) (lf 8486457149184428113996) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 101164465848332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167489029) (lf 116557292929078) (lf 5167489029) (lf 5167489029)) (node (lf 11216124835161333678096) (lf 131956697071716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332377) (lf 8265123247394833252438) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 6493992586751244533782) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1080981567373705302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1080983764853276726) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 666609718919331852) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522841) (lf 747685506053357600) (lf 3522841) (lf 3522841))) (node (node (lf 119857170497674) (lf 981868287690801176) (lf 119857170497674) (lf 119857170497674)) (node (lf 120410282221763) (lf 1144039658134208570) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 7010510420318724866056) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 10200743947) (lf 108858631192646) (lf 1335443)) (node (lf 3288653833) (lf 15301640256) (lf 3288653833) (lf 3288653833)) (node (lf 14295916691) (lf 8486511192379956658252) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 6272586620770541846548) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302673) (lf 139646432886795) (lf 1302673) (lf 1302673)) (node (lf 12013838485) (lf 117653516009526) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066955) (lf 9150666042126304673878) (lf 122610245066955) (lf 122610245066955)) (node (lf 958573) (lf 909828289865531414) (lf 958573) (lf 958573))) (node (node (lf 84022336846697872777953286) (lf 1080989264223535204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953940565910645915652) (lf 1117019159478976566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101198496) (lf 12349038680) (lf 15101198496) (lf 15101198496)) (node (lf 3162411) (lf 855771896036704288) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 8634031073187070640152) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 1080976068271767616) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930565173291) (lf 101164197412872) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342687) (lf 1071950177185234986) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 1116976279800709144) (lf 11074084997) (lf 11074084997)) (node (lf 129204361715875) (lf 117661971955796) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295908548) (lf 9150666036628746534988) (lf 14295908548) (lf 14295908548)) (node (lf 1007715) (lf 7674611227969055965204) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 139646432919563) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 131948912050230) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 9372026973210245202010) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 82470352125974) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 10200989720) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 136347495432250) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 666607518621007880) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 8412724187497681911832) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 1053959967663112256) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 828743704692031500) (lf 7584194661) (lf 7584194661)) (node (lf 3359083) (lf 891809490222497840) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 15033524320) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 139652339056726) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068487) (lf 8634085149367948017748) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 855765300040679444) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 954875280517398604) (lf 14027071633) (lf 14027071633)) (node (lf 17047216286) (lf 1026937269984591926) (lf 17047216286) (lf 17047216286)) (node (lf 140202833862875) (lf 8855491123045232099428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 828759098794573850) (lf 3326221) (lf 3326221))) (node (node (lf 6789122479188201341064) (lf 954846689523843096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027366537) (lf 1080981565829988410) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616135) (lf 6125039683181291503624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663))) (node (node (lf 123156108132496) (lf 9150638986443679940632) (lf 123156108132496) (lf 123156108132496)) (node (lf 14966972615) (lf 1053967664244621376) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 693631314334793740) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3391859) (lf 936857586492899398) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 936853182003937342) (lf 1106053)) (node (lf 1368103) (lf 14630469690) (lf 1368103) (lf 1368103)) (node (lf 123709085556881) (lf 9371900864724097204300) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 8781587004781436207116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112159850864778) (lf 117657073008694) (lf 112159850864778) (lf 112159850864778)) (node (lf 131953275027600) (lf 131956831289446) (lf 131953275027600) (lf 131953275027600)) (node (lf 12691900403601495457816) (lf 8486511197877514797142) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1693419988264583272) (lf 828753600967917590) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5704425477) (lf 1008926172627337306) (lf 5704425477) (lf 5704425477)) (node (lf 14161600707) (lf 1035951066443415606) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 87968782811168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 792721501253402656) (lf 3375389) (lf 3375389))) (node (node (lf 6241394715) (lf 1053925882802470936) (lf 6241394715) (lf 6241394715)) (node (lf 129207314800843) (lf 1144040757645852730) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755045) (lf 8191102041038283653128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227993) (lf 999890383721447462) (lf 3227993) (lf 3227993)))) (node (node (node (lf 872488965) (lf 83567178874887) (lf 1071965570348154950) (lf 872488965)) (node (lf 7046832165) (lf 16643981376) (lf 7046832165) (lf 7046832165)) (node (lf 14698569923) (lf 8486529206778466173004) (lf 14698569923) (lf 14698569923)) (node (lf 16175186128) (lf 6051252713483388846100) (lf 16175186128) (lf 16175186128))) (node (node (lf 1433739) (lf 116557292929082) (lf 1433739) (lf 1433739)) (node (lf 1351829) (lf 126450682773558) (lf 1351829) (lf 1351829)) (node (lf 122060489244874) (lf 8486511200076538052698) (lf 122060489244874) (lf 122060489244874)) (node (lf 69826438225983) (lf 1071957876451164182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 711652314142883974) (lf 1080990363735162982) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 117111747289283) (lf 1117024657037197366) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 104461859881022) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 909815091565248544) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 8043744270026546003992) (lf 4228112407) (lf 4228112407)) (node (lf 59928551661581) (lf 981901273039798336) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411962059) (lf 8191210127429340741640) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490145) (lf 101166881636400) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 442379) (lf 13221601413) (lf 13221601413)) (node (lf 128654337392778) (lf 126458065109076) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295793812) (lf 8486466160781729382484) (lf 14295793812) (lf 14295793812)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 117656804573248) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 963882476215304246) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 9150612004428334268512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454868) (lf 116558433779736) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12027736550504384708614) (lf 1117004865827602490) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930162274341) (lf 6493929528659879837704) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506497) (lf 101166076461092) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 6375989323) (lf 1008926169741606976) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 936845486496284720) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10268778629) (lf 15704612970) (lf 10268778629) (lf 10268778629)) (node (lf 16040468655) (lf 128657491050586) (lf 16040468655) (lf 16040468655)) (node (lf 999917328870719638) (lf 8855464092651374805076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 936830093333495828) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1144026464867303500) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 1117009263874179126) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 9372026978707803340900) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 936849887898239002) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635278472) (lf 1026904284635512856) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13289160840) (lf 1026940568519524410) (lf 13289160840) (lf 13289160840)) (node (lf 108203214782563847118798886) (lf 720650713075810312) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 936849888703545382) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 524342) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192783) (lf 1053968763756265536) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 828750301761896460) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539315) (lf 111063023157322) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 104460584681534) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 16107044922) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8855446076609906966672) (lf 9150548943038434689100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 6493929535256949604372) (lf 1974385) (lf 1974385))) (node (node (lf 385041) (lf 125353654517814) (lf 385041) (lf 385041)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (node (lf 52233044189259) (lf 8486529212276024311894) (lf 52233044189259) (lf 52233044189259)) (node (lf 16712122552) (lf 828759098526138390) (lf 16712122552) (lf 16712122552))) (node (node (lf 14295408787) (lf 1117012563684425818) (lf 14295408787) (lf 14295408787)) (node (lf 8338874188302428700867) (lf 1144037459110920246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 101166881873968) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 891813892027105312) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888104259596) (lf 7896125281440327368728) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 8634058124478226456714) (lf 1144046255204073530) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121032807) (lf 7305676339897124077576) (lf 8121032807) (lf 8121032807)) (node (lf 3391835) (lf 7674701312056231444522) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1008889885857349639) (lf 114356189331536) (lf 1409392645)) (node (lf 1333122666856742920) (lf 119860458373196) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 51133264076869) (lf 9371972922318135263308) (lf 51133264076869) (lf 51133264076869)) (node (lf 16174940336) (lf 7010483405318030360596) (lf 16174940336) (lf 16174940336))) (node (node (lf 1695879) (lf 123154631229498) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 112155286831158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 8855464095949909688410) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 8191210135125922136086) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 963857191810515078) (lf 1144040758518464614) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369674949) (lf 116553870213178) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 6124949611188743929864) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 999887085186564128) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 8634040080386325397528) (lf 10805829783) (lf 10805829783)) (node (lf 114912724033677) (lf 1053958868151468096) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139978) (lf 74773770731528) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424613) (lf 7674701315354766327856) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7231862348606289805445) (lf 524299) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 9371909876321398472788) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 123154631229504) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 1035940071326974006) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001951) (lf 9371981940512506298464) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 720660609754202138) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (node (lf 14430101703) (lf 1008922871206674490) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076773038304034852) (lf 675614716802023432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 7010528451209908797478) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 8855464059666025971736) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449862223) (lf 1117012562409111616) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 666609717644263436) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309935) (lf 882809992917844030) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 9150621005030519259220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 5903651740395191353366) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 1080980466318344199) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047604256) (lf 1026938369496236086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 9371999958209550696550) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925))) (node (node (lf 6107160603) (lf 1116976278525100056) (lf 6107160603) (lf 6107160603)) (node (lf 58829174317131) (lf 1026943867054456890) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008828350631) (lf 828752500516749320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260753) (lf 1071957877524906022) (lf 3260753) (lf 3260753))) (node (node (lf 12013838499) (lf 14630469686) (lf 12013838499) (lf 12013838499)) (node (lf 12396716465226540220432) (lf 1117021358502264896) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058063) (lf 747674510937079820) (lf 132507192058063) (lf 132507192058063)) (node (lf 3424633) (lf 114361558171728) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 882809987549134910) (lf 548869)) (node (lf 12013887651) (lf 16107044918) (lf 12013887651) (lf 12013887651)) (node (lf 132505178595533) (lf 8043735291414593568844) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994831) (lf 855785093665898508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269899) (lf 3892756491) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 139653010145376) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 9150666041026793046100) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 828750302432985110) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1144030862645379156) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 1144031961552699446) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 9372026982006338224234) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 6494001599448057430048) (lf 3293463) (lf 3293463))) (node (node (lf 86871821664394) (lf 981868287690752024) (lf 86871821664394) (lf 86871821664394)) (node (lf 99740291233317385788735498) (lf 1053967664244621370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846534) (lf 6272640657369000624136) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 8781505954281794551846) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 9328656391) (lf 8781560015069509140550) (lf 1204363)) (node (lf 3288653861) (lf 14362001472) (lf 3288653861) (lf 3288653861)) (node (lf 14430150867) (lf 9150566957436944203852) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 675621314945531924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 136348770959414) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606357) (lf 4295442486) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961290) (lf 9150621006130030886998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 792716004769005590) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 1117015862219309152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940565911115702338) (lf 1144039658134208566) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15101313184) (lf 104465953677374) (lf 15101313184) (lf 15101313184)) (node (lf 3260711) (lf 101165808025632) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 8265096191712208519192) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 1026932871938015296) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044900) (lf 855785093397463048) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244383) (lf 936842187961401386) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 1080947482513244184) (lf 1071978764487688286) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 131955086458956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102762974726246480931749908) (lf 8855491109851092566092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 131950724382778) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 125351036977206) (lf 16711622809) (lf 16711622809)) (node (lf 6510321749) (lf 8855491117547673960538) (lf 6510321749) (lf 6510321749)) (node (lf 140203706269886) (lf 909809595080851478) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619768329) (lf 1144046255808168048) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311429) (lf 126450682822714) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 828743704423596040) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 828759099465662500) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 8634058094784834912280) (lf 14966579355) (lf 14966579355)) (node (lf 114362968211596) (lf 1008923970718318656) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584194667) (lf 6124985642184786214924) (lf 7584194667) (lf 7584194667)) (node (lf 3424615) (lf 7674737344151785357360) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 14630469643) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 9371927890719907987540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 7674701299961603538964) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 136348502523968) (lf 11879456905) (lf 11879456905)) (node (lf 69823216672815) (lf 963886874261880886) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424395685918) (lf 8855473108646722584676) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 83566776467480) (lf 101715631349909) (lf 101715631349909)) (node (lf 14027382981) (lf 1008923970718318650) (lf 14027382981) (lf 14027382981)) (node (lf 125909249589412) (lf 7010456377123196321800) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227975) (lf 7305703377987562766374) (lf 3227975) (lf 3227975))) (node (node (lf 88521290481808) (lf 9150620972045170425880) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893198023) (lf 1117015860944044096) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 104465953521726) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 891817186803892286) (lf 286739)) (node (lf 15369281699) (lf 13690830906) (lf 15369281699) (lf 15369281699)) (node (lf 16174948557) (lf 8634031101774372962380) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 7453340366678639755276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797105876965343236) (lf 116557561364534) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879694480) (lf 136354743648356) (lf 11879694480) (lf 11879694480)) (node (lf 66526426865689) (lf 8412697199984778100822) (lf 66526426865689) (lf 66526426865689)) (node (lf 1144050661371723990) (lf 738672808166719510) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1220629) (lf 1080981567642140758) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1117012562409111606) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 720658411603361814) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195163) (lf 7010555469509138186272) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 1008889885857677336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129206375243971) (lf 1053968763756265530) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720617126) (lf 7305658325498614562824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424599) (lf 8781559997477323096102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 83571943850008) (lf 1071965570348023878) (lf 1597587)) (node (lf 7046832167) (lf 15435874368) (lf 7046832167) (lf 7046832167)) (node (lf 14698602707) (lf 8634085144969901506636) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488242360368) (lf 828747003763834900) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1433745) (lf 139647305891894) (lf 1433745) (lf 1433745)) (node (lf 1515685) (lf 119852807700534) (lf 1515685) (lf 1515685)) (node (lf 122610245066907) (lf 9372026971011221946454) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 936849887629803542) (lf 893021) (lf 893021))) (node (node (lf 84023517438318590189256710) (lf 1117018061242564708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953940565911115702276) (lf 1144040757645852726) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859683) (lf 12349038696) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 855771897110446112) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 8855392002071987912728) (lf 2080595991) (lf 2080595991)) (node (lf 51132727140365) (lf 1117004865827602496) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 855785096081817648) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 1143997877296545816) (lf 13221568645) (lf 13221568645)) (node (lf 95668988559498) (lf 119860995244116) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295908500) (lf 9372026965513663807564) (lf 14295908500) (lf 14295908500)) (node (lf 1007699) (lf 765693307493105684) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 139647305891898) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 136347495432246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 9372063002007264231514) (lf 761941) (lf 761941)) (node (lf 3318163) (lf 1071939182068957206) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 10201022488) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630687948871) (lf 981896874993221690) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139264581) (lf 5903633718300100444168) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375425) (lf 855785095276511268) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 8486511163792654336024) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 1080981565829988416) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 7010429357724455305228) (lf 7584194637) (lf 7584194637)) (node (lf 3391851) (lf 8781541988576371720240) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 15301959780) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 7674737328758622568468) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 981896878281670732) (lf 14027202705) (lf 14027202705)) (node (lf 139650795946142) (lf 1035944469373550646) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025195679) (lf 9150639028225121796196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 792718203792261146) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 963853888912801816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13960265924) (lf 1117010363385823290) (lf 13960265924) (lf 13960265924)) (node (lf 61029942616103) (lf 6493974564656153624584) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 882806693175001126) (lf 3162443) (lf 3162443))) (node (node (lf 1008894837821472912) (lf 9371999915328597213208) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16040714439) (lf 1080989262411497536) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 6051252709085342334988) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424627) (lf 108864000032838) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 936853183077679166) (lf 1138821)) (node (lf 3691307043) (lf 15033172026) (lf 3691307043) (lf 3691307043)) (node (lf 16175079633) (lf 8265105227498765598796) (lf 16175079633) (lf 16175079633)) (node (lf 8855513644349823500462) (lf 1071933684510949388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112159649513604) (lf 119855827861558) (lf 112159649513604) (lf 112159649513604)) (node (lf 16107577488) (lf 136354877866086) (lf 16107577488) (lf 16107577488)) (node (lf 12691900407449987498008) (lf 8855446079352376918102) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1693419988264583256) (lf 7010510428015306260502) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981044251920580612) (lf 1026940571136852058) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15235342531) (lf 1053965465221333046) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 101166210785318) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 792721502327144480) (lf 3391773) (lf 3391773))) (node (node (lf 1812111373) (lf 1080947480969347096) (lf 1812111373) (lf 1812111373)) (node (lf 129207314768067) (lf 1117021358502264890) (lf 129207314768067) (lf 129207314768067)) (node (lf 7047274597) (lf 747672311913824264) (lf 7047274597) (lf 7047274597)) (node (lf 3277145) (lf 8781650069469870669862) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 8781587038866296668234) (lf 1409359877)) (node (lf 7046733833) (lf 17046683712) (lf 7046733833) (lf 7046733833)) (node (lf 14698569875) (lf 8634103159368411021388) (lf 14698569875) (lf 14698569875)) (node (lf 16175186096) (lf 6125039689778361270292) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695883) (lf 116557561364538) (lf 1695883) (lf 1695883)) (node (lf 101167016476820) (lf 131948912001078) (lf 101167016476820) (lf 101167016476820)) (node (lf 122060489244826) (lf 8634085152666482901082) (lf 122060489244826) (lf 122060489244826)) (node (lf 14093884496544902529118) (lf 7305766419586253045782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7895918115861830975622) (lf 1117019160485757030) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125908377182403) (lf 1144046255204073526) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 5460866824533992112136) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 8781587015776552484896) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082885) (lf 1008922871206674496) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 855758702970912776) (lf 131407411962027) (lf 131407411962027)) (node (lf 3514795) (lf 101166881767472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 475147) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981793255562) (lf 128657088397396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 8634040113371674230868) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 792714904183635988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 117657073008704) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 981896874993221686) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421438472) (lf 117657945423896) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12027736550504854511622) (lf 1144026463994478650) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 107598678076773038304280644) (lf 828744803935240200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 855774095059959844) (lf 3522881) (lf 3522881))) (node (node (lf 6509830169) (lf 9371954879332323426328) (lf 6509830169) (lf 6509830169)) (node (lf 7449731147) (lf 1026940568519524416) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895)) (node (lf 3162479) (lf 8781587024572645507120) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10268844169) (lf 16107266160) (lf 10268844169) (lf 10268844169)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 9150611997831264501844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523800679) (lf 8781587009179482718228) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 963886877818667092) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 1144030862041055286) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862815) (lf 9372063007504822370404) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 101165405241370) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635262088) (lf 1035911484024471576) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13960265864) (lf 1080983764853276730) (lf 13960265864) (lf 13960265864)) (node (lf 108203214755541699262988326) (lf 720650714149552136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 101166210547750) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 13690830902) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192781) (lf 1080990361923141696) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 7010483400919983849484) (lf 132507192090831) (lf 132507192090831)) (node (lf 3252619) (lf 999910180299456586) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1071961172301512766) (lf 1138823)) (node (lf 95668720124038) (lf 16643981370) (lf 95668720124038) (lf 95668720124038)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 828744804740546580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 647185) (lf 126453166161974) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 139653681234026) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 8855464093750886432854) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712122552) (lf 7010555464011580047382) (lf 16712122552) (lf 16712122552))) (node (node (lf 10268876933) (lf 1144034161180262490) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 101166881923120) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 909828290536620064) (lf 3178785) (lf 3178785))) (node (node (lf 1279072873855795220) (lf 8265060162915189489688) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 8634058123378647646346) (lf 1144050653250650170) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642341) (lf 828759097586614280) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440987) (lf 855777393594843178) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 1026904286984699928) (lf 1071971067906162768) (lf 2483134469)) (node (lf 1333122667527831560) (lf 123158993305676) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933972254741) (lf 8634112166567665778764) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 7674566191972782178324) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 125353654517818) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 116553870213174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 9150612001129799385178) (lf 6510321755) (lf 6510321755)) (node (lf 140203773386943) (lf 855766399552307222) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1253401) (lf 1117021359777448042) (lf 1253401) (lf 1253401)) (node (lf 14295801989) (lf 117653516058682) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 7010393326728413020168) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 6494001601647080685604) (lf 3473719) (lf 3473719))) (node (node (lf 12819112095) (lf 8855401009271242670104) (lf 12819112095) (lf 12819112095)) (node (lf 114362968260804) (lf 1080980466318344256) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139946) (lf 5534689831825006821388) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457381) (lf 855780692129726512) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 1138752) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 101165002588180) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 125353654517824) (lf 10805715085) (lf 10805715085)) (node (lf 35738356211759) (lf 1053954470104891446) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451415) (lf 9150639026026098540640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 6272640667264605274138) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 126454038577176) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503843527) (lf 1035944469373550650) (lf 15503843527) (lf 15503843527)) (node (lf 125909316706469) (lf 675614717875765256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 7453250308979743342630) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293649) (lf 9150611964845915668504) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027448523) (lf 1144034160575987776) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574767) (lf 8781316788803793485836) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342703) (lf 891817192172601406) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 17046683655) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 9371981933915436531796) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 6125012669280108625942) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1080980466318344203) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 1035945568885194806) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 9150666050922397696102) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 6493992592248802672672) (lf 3162391) (lf 3162391))) (node (node (lf 3959644179) (lf 1143997876691976216) (lf 3959644179) (lf 3959644179)) (node (lf 58829979623499) (lf 1080987063388209210) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 7010501413119470108680) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293521) (lf 7305766428382346068006) (lf 3293521) (lf 3293521))) (node (node (lf 15235063971) (lf 15033172022) (lf 15235063971) (lf 15235063971)) (node (lf 12396716473473078771728) (lf 1144042956669141056) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192058031) (lf 7305676342096147333132) (lf 132507192058031) (lf 132507192058031)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 7674737351848366751806) (lf 155659)) (node (lf 15235113123) (lf 16643981366) (lf 15235113123) (lf 15235113123)) (node (lf 15101206735) (lf 8265096220299510841420) (lf 15101206735) (lf 15101206735)) (node (lf 131407411994799) (lf 936849886958714892) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1400971) (lf 9328607286) (lf 1400971) (lf 1400971)) (node (lf 4362477585) (lf 126459138850916) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882073) (lf 9372026969911710318676) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 720658409657204758) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 981902375839809622) (lf 12013756563) (lf 12013756563)) (node (lf 6644392003) (lf 1008926169741606966) (lf 6644392003) (lf 6644392003)) (node (lf 9371954918371161194654) (lf 9372063010803357253738) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1116976278525132824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 113813212455107) (lf 1080989262411497530) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 6494001586253917896712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 7453376409769309945894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 136348770959367) (lf 936857581124190278) (lf 1335435)) (node (lf 2617548809) (lf 14630469696) (lf 2617548809) (lf 2617548809)) (node (lf 14698586323) (lf 9371927886321861476428) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 6051225691885624573972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187979) (lf 139646432886791) (lf 1187979) (lf 1187979)) (node (lf 1466533) (lf 112155286782006) (lf 1466533) (lf 1466533)) (node (lf 104576584825608357357961242) (lf 8855491115348650704982) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 8781442895090918227990) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1080989262411497479) (lf 1237015) (lf 1237015)) (node (lf 11953868503918561476612) (lf 1053968763756265526) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709957996704) (lf 108864000188486) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 7305766425083811184672) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 8412670144302153367576) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 1035940071326974016) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 936849886690279432) (lf 1925227) (lf 1925227)) (node (lf 3277151) (lf 8781587021274110623786) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 1080947482781679640) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 136353133035596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762974726248130400518164) (lf 9150639015030982262860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 747678907909849108) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 136348770959418) (lf 1140957193) (lf 1140957193)) (node (lf 16644513944) (lf 126450682822710) (lf 16644513944) (lf 16644513944)) (node (lf 6510321741) (lf 9150639022727563657306) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 936831192845123606) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 48930482233367) (lf 1144050653854679160) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377182341) (lf 128649974513722) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 7010429355525432049672) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 7010555471708161441828) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 9150566928849641881624) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 1026938369496236096) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 891809489148756016) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 14630871130) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 8412724220483030745172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 855765298966937620) (lf 958565) (lf 958565))) (node (node (lf 14026940553) (lf 136348770959424) (lf 14026940553) (lf 14026940553)) (node (lf 12819218590) (lf 981901273039798326) (lf 12819218590) (lf 12819218590)) (node (lf 105785658223678075989245982) (lf 9150621013826612281444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195149) (lf 8191102050933888303130) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 83567179120664) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277897) (lf 1026938369496236090) (lf 13356277897) (lf 13356277897)) (node (lf 15369535652) (lf 7305604282303086018568) (lf 15369535652) (lf 15369535652)) (node (lf 3260743) (lf 792724799788285990) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821472912) (lf 9371981900930087698456) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14966972619) (lf 1144037459110920256) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291503) (lf 828747003226963980) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539313) (lf 1071961177267748926) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 8781541996272953114686) (lf 548883)) (node (lf 15369281669) (lf 14227767354) (lf 15369281669) (lf 15369281669)) (node (lf 14027432081) (lf 8855392030659290234956) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 855760900920426508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79174300680324) (lf 117653515976711) (lf 79174300680324) (lf 79174300680324)) (node (lf 16107577518) (lf 139653278580836) (lf 16107577518) (lf 16107577518)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 738672809240461334) (lf 2039929) (lf 2039929))) (node (node (lf 5704425491) (lf 1117010364392734806) (lf 5704425491) (lf 5704425491)) (node (lf 15235326147) (lf 1144034160575987766) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 101165808132128) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7305703374689027883040) (lf 3277083) (lf 3277083))) (node (node (lf 2214813717) (lf 1026904284635594776) (lf 2214813717) (lf 2214813717)) (node (lf 129207314784459) (lf 1080990361923141690) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 7453232278088559411208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 999890383050309670) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 83572212285464) (lf 999907975907491910) (lf 1597603)) (node (lf 7046750217) (lf 15704342592) (lf 7046750217) (lf 7046750217)) (node (lf 14430134467) (lf 8855446073854818779212) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 7010456383720266088468) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695889) (lf 9328656442) (lf 1695889) (lf 1695889)) (node (lf 1515669) (lf 123151745237046) (lf 1515669) (lf 1515669)) (node (lf 122610245001371) (lf 9372062999808240975958) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711434936395595868) (lf 101165136805910) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84023517546408279848181766) (lf 1053968765702455398) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14295802051) (lf 1080992560946430006) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 130854232744046) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 891800693055733792) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 59928820162573) (lf 1144026463994478656) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261609034) (lf 7453340364479616499720) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408225) (lf 891813893100847152) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 442375) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 123159530176596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117112082825364) (lf 8265105231896812109908) (lf 117112082825364) (lf 117112082825364)) (node (lf 811091) (lf 828759098391920660) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 112159514787904) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957843482) (lf 139646432968758) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761933) (lf 8486529217773582450784) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 6051252716781923729434) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 10201071640) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027664488512300269574) (lf 1026932871938015290) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930430971973) (lf 6051207670890045292552) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 936849888569327652) (lf 3408193) (lf 3408193))) (node (node (lf 4362346527) (lf 8634085116382599184408) (lf 4362346527) (lf 4362346527)) (node (lf 7449747535) (lf 1117010363385823296) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 8781560002974881234992) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9739988966106397196292) (lf 15435874315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 9150593983432754987092) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 7674755343157132083220) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 1035940073810214988) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 139650795946142) (lf 1053958868151468086) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862871) (lf 9371999957110039068772) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278484) (lf 981868287690719256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 114362498449544) (lf 1144031961552699450) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731273252903) (lf 828750301493461000) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 891813892429758502) (lf 3195211) (lf 3195211))) (node (node (lf 123156108083344) (lf 9150666008041444212760) (lf 123156108083344) (lf 123156108083344)) (node (lf 16040845519) (lf 1117018059967332416) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 6125039685380314759180) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473779) (lf 1071965575314260038) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8781587032269226901566) (lf 1204357)) (node (lf 6912598055) (lf 15301640250) (lf 6912598055) (lf 6912598055)) (node (lf 15101206673) (lf 8412679180088710447180) (lf 15101206673) (lf 15101206673)) (node (lf 9372026984762097385646) (lf 5682272796012252938260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 139275) (lf 119856096297014) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987481624) (lf 9150593984532266614870) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1693419988130267224) (lf 747680007421476886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10268876947) (lf 1035947770391609434) (lf 10268876947) (lf 10268876947)) (node (lf 14161633475) (lf 1080987063388209206) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 101166210834470) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 8781442900588476366880) (lf 3440925) (lf 3440925))) (node (node (lf 2214764557) (lf 1116976278525181976) (lf 2214764557) (lf 2214764557)) (node (lf 8043708269824413548682) (lf 1144042956669141050) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 8781397851398063046664) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342681) (lf 936849888971980842) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 999910174259609674) (lf 2483101701)) (node (lf 7046832137) (lf 116561923440716) (lf 7046832137) (lf 7046832137)) (node (lf 8043744303020015894674) (lf 8855464088253328293964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124760752) (lf 6272613642368306118676) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302663) (lf 117656804573242) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 136347495383094) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 9150593986731289870426) (lf 122060489179290) (lf 122060489179290)) (node (lf 14093884496544902529086) (lf 7674701301061115166742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963853893275631750) (lf 1117019160754192486) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14295867589) (lf 1144050653250650166) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 5682227753418909384712) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 87967910264864) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 8412679151501408124952) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082829) (lf 1026937269984591936) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 8781505937789120135176) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375461) (lf 1071957878195994672) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 1138746) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 8855401042256591503444) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 792714905257377812) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 119856096297024) (lf 5436088337) (lf 5436088337)) (node (lf 35738356244527) (lf 1008918473160097846) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 8855473106447699329120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (node (lf 98531217821735768159698950) (lf 963886874261880890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 7010438362724686807048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 855774096133701668) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 8486529178191163850776) (lf 4362346513) (lf 4362346513)) (node (lf 6375989319) (lf 1053962166686400576) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 666609716570521612) (lf 69826572574827) (lf 69826572574827)) (node (lf 3244399) (lf 96764003287088) (lf 3244399) (lf 3244399)))) (node (node (node (lf 684626317392527492) (lf 16644104312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 1108003719927611542) (lf 9371972926716181774420) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 81370840498196) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 981902372551442486) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612375) (lf 8855491124144743727206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 7453340374375221149722) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1053925882802389016) (lf 1269787) (lf 1269787)) (node (lf 13960249480) (lf 1117012562409111610) (lf 13960249480) (lf 13960249480)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 999900283486847014) (lf 3211601) (lf 3211601))) (node (node (lf 11208532131) (lf 14227767350) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192721) (lf 1117019159478976576) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 720652912099065868) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375481) (lf 114361558040656) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 999903577860980798) (lf 1204359)) (node (lf 1035923583015338118) (lf 17046683706) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 8412697194487219961932) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 7010438369321756573716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 385035) (lf 131948911968267) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 136355548954736) (lf 1466515) (lf 1466515)) (node (lf 52232909905947) (lf 9150611998930776129622) (lf 52232909905947) (lf 52232909905947)) (node (lf 2039992) (lf 7674638250666331865110) (lf 2039992) (lf 2039992))) (node (node (lf 117108257235077) (lf 1026943867054456839) (lf 117108257235077) (lf 117108257235077)) (node (lf 55531042021443) (lf 1053967664244621366) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944727638820388896) (lf 855780694075883568) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244321) (lf 936849888300892192) (lf 3244321) (lf 3244321))) (node (node (lf 1279072873855795212) (lf 8633995044390051610648) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8634058124478159274122) (lf 954875276826345536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161893) (lf 7010555456314998652936) (lf 7584161893) (lf 7584161893)) (node (lf 3473755) (lf 891806190613872682) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 1035911486239457304) (lf 8781650092559614853200) (lf 4630618117)) (node (lf 1400875) (lf 125358016593996) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 8855473095452583051340) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 720657310145576980) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 126453166161978) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 117653516058678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 9371972930014716657754) (lf 6241869909) (lf 6241869909)) (node (lf 140204243271902) (lf 891795195497594902) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143619768341) (lf 1144042957273284714) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 119852807749690) (lf 15369543813) (lf 15369543813)) (node (lf 15772475619) (lf 5534689829625983565832) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))) (node (node (lf 14966595743) (lf 9150548914451132366872) (lf 14966595743) (lf 14966595743)) (node (lf 936861435992506508) (lf 1117009263874179136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857655943338) (lf 5682263784414951669772) (lf 130857655943338) (lf 130857655943338)) (node (lf 3506533) (lf 8191210149419573297200) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 8412697198885266473044) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 101165002719252) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 126453166161984) (lf 11879456909) (lf 11879456909)) (node (lf 35738356211743) (lf 1080976068271767606) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451359) (lf 9371999954911015813216) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 131951596797976) (lf 101715631349911) (lf 101715631349911)) (node (lf 15503909063) (lf 1080980466318344250) (lf 15503909063) (lf 15503909063)) (node (lf 15369781444) (lf 5903651732698609958920) (lf 15369781444) (lf 15369781444)) (node (lf 3260741) (lf 8191120071929467584550) (lf 3260741) (lf 3260741))) (node (node (lf 87046201075363972919787536) (lf 9371972893730832941080) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027448519) (lf 1026943867054456896) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324327) (lf 5682272791614206427148) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408241) (lf 909831590682116158) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 17046683659) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 8855491114249139077204) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1080980468130512980) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1053959967663112246) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 9372026979807314968678) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 7010501426313609642016) (lf 3211543) (lf 3211543))) (node (node (lf 6107389979) (lf 83567179153432) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 1117015860944044090) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941351) (lf 7305649318299359805448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 7453340380972290916390) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 15301640246) (lf 11476983971) (lf 11476983971)) (node (lf 12396716473473078755344) (lf 1117024657037197376) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735759) (lf 828759097855049740) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473785) (lf 12348883032) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p31577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c09d409181060242049c083012504de0338136826b019c09a4187810a061a0c2c0850309062e042818aa3131a0c34c518784fe446a706c1951c19461603381bb02be04ca392c1bb00ce055c39251838a8a00c28c0c1bb03c9023e041808ea2ff1a1434c50898a4242228bec05122f7020c06e808e86c701ac1b15179837e14328bbc42d097145d62f986c49d573dc415b8eaa8ee71d2c3b950a78096429a03bc04900ed45ce20683bca2e300b41a4516f810a07148b3516d8376030a833c1f704211bce043906689472d2460082e315951276251849d20d1029637980a4a2d7012c83f516981da0f7c061516781da45961f080c28dcb1b94046407782b201da8b1c07f222545863b086da8fcf1f9c3ab875505f944ce89981dea2bf0c148a8515d8ec61dbe403876e8ecb021c13680c2873702241cd47358d66139a378c0a50e6a04b2376c0a50dda1bc440287f50db61d940378005069d0e7e044839ea2b701a413780c2a22b44540ef5159835e01f407b82b72225455e019808ca2ab1dd41fd46f78dee02928a9c05d028a04b28a8c5ad0709453e28a9072a29b1b7c3bc514b8dda02923f5c80d0fd619528a4c05d007201ba8a3c51507f943c616d8aaca1db029487681de8d93004405290f10d911cc63d4873084ab021c12a475d8fea1d723b5c74b0ed51b9637280a48ddf1bbc0525073814a0ff483986eca28b09cc3195143a2620bf28a0c6df0dd109161648244a27f12f421184d3094d44f62698cd4a1bf01a486f513b80fe091289cc2390e521ffa895c665225544de16d82f4a26b206c3a1c80d0e8544ce380871ea213020c06f9108a2631fec3a8421d84de0872897c693225b1abc3fc880d10151ca63f28728a1f302ac05b90f88dab1b543c350df84de437a857d0af0a3544ae3368692a253206c3cdc80d0f35449e14482f4a1b319cc34982bb045a0bd23a0c741103243623fdc7fd0ff51bd637a80a48f1f1e3c3da881e8f0720343c14b858b262e1236cc2f50db21d0235cc67709b21ae2892c59320c5448e14c82e30599448606e90e4902f206440b90d4a23f038c0ae8076a23b29dc26e8a68a2370f8c061511981b6441288bc0e303c91cb612380a521e21cb2395c8050e551c8e3fa8722a22b1c7c36fc7f50dbd444e02f80a50e6a04c2888c8190e811b9e40386e6a0d3195435790690fd1443e88586b8a21b199486a910b8d5e41a440b510980a2023a883c8070e591b9637688050dc944160418047011d440e2eb8a928d9f1dac05286cf0ded440637880a4a1ff02941a886f121fb1fd43b250fb860a118c1ab428b8516029287cc04900ed1b3636680a48e031fd438047358e021fd437846cd8de6426c095428b8dea0a2c3668734a1cb020c87246fd900a1bf2873c0a521ce1b6a87bc27b21eb01a410e470f8fb21c3a879c06500ed1c36403870c84ab07e412a4761900a1d82878c8070ddd43be05290eda1ce1c720c4c085031143ae055828c8e4b03e409947038e061f6439250e98dfa201436d46f9900e1be284bc089212d1c9e36687268f9b20343e6418d810a04040c650e7900a1bb2872c04f011d438e05580ad05e14386034827b21bf07dc10e47e38c561b4e36987e2a1bb02140c6505987d61432175c66d20b10ba617580bd05d1436e2fc86c08e7f0cdc22546d78dae1cfa100c2010406198a36ac6d5100143663a682f6a1af05fc0ce50d58cda431285fd0bf0e811b463fd86d10ea20bd2863c0c10a151476357851d218e202a869c1fb00611b6636c874ca1a30a2454550cf8cf21ae2866c2f7057a432e3a6873790321cda864c5190f06431e40687aea18b1a8435c46958cca1a52861c12905791fb63f686548e2f1c5c3c2c7fd0f091c2636a8708a1831e843da87468f3320643cc50bf90321fda85ec0e9051942ee368873b057942e625386550f3a1ff43f6478b90321e2a85bc67f090a04a423350b584ee0932859c275049d42c61c783bca15f1fec3fe87b0a15b19e417082baa15707e412650a988da11a408550a780ca039403b4479862211e2852c08907ca0c441cf50a39822168460450a187d607242368504a13f02bc05f81e6a133421c84c8476a13b1d9c84dc7d90e0542660df90870d12142205dc0b5017600c20fec6af0f761ff440741fb83f607f4331509787ce0e7a84ac06b0d321a0c3428362a127038c0dd815d03c94246319863b04e6423e1f780c2a11b03fc21b508b8cae197423a508987c2421e0df8504a10b1a0c34e50838556198a840c0e3037605740f3507f81c601940b480768f4720143d1507d82ae03e409241ef815202dc0f541e983de02ac0f4507b8d021a6a83cc0bd03d541de1fc90758ec241ce402877488f302241f2839688e711e432c8472a0e30d94239450781120c2c83845038a0e02fc2815071876a0f741cb506f8d5e0bd4405880d0e9d41b6107820d006141ae339848f0d2941a640c8808a0cf09e4128506583fe0932831c6650d26155c830c7f90f7320343dc505f8d4a13041be84a8a0bb12f4253505b880e105c06150598d261adc82bc7f720ab206440b50538cca19c42438694830f04240c350518cba19642c5858504fa0872827d04f18da11fc64a504f8906122462b504d8cca19cc34a504b885210ac01850498d4e0a6416a82caa08f12f435284d308461292348c6650d21) (ReplayFast.packedGroup 6 0x40409d5293838609dc173429581be0242147c295015a0a3a948c5d90b3218aa947c52f0aad4a3620f847d08854a2e2b987c10f6d4a2626c86b90a364a1e3d9881ea50b052c6d85283885a12d2940c5d70d6d49fe19b8452a4fb0cec225865d0abd49ee213873ea4f3109c225527784f242aa93ac2af0d351f3e3dd87cea4d31a1493452738fe21b4c317527181c20242937c6570ac149b61568560a4d71e1c4055269858a1a6a933c4d5097a146a932c4270899498e1c791fc8c9f1e0c3dc85550c9e1102930c42708a1497e16d82cea4bb0d04228525b884a113a92cc33b08a5495e2d18692a4ab10542955253884a1132928c34108a5493e1a08564a49b03ec0c2524b882214aa924c7850e89491e29c85baa48b0e3c25952438e32202a920c78710021a5291fc785088548f633686948f631ebc3d8878324771fec22186470d2948e629e853b006148562649214a46f109c259523583860612254c4bf095148ce30080c2a46319c434a922fa2620bda916c4110a4548ae20a8522a4530fc4913c1cd0a4d489613f8614a44711fc910d12d0d29487e0e191f6a43b0d942254713a2221c4a90dc6af0c861a5290cc5390ac1485e8968690a42b01f403d921383b2067a254c4210951484604180dd01851f4e2b987c70fa53efe02980909d030e6c1cf830b078939fe73f81ad1f7d39fe7408e7f036a3be2740c1b3035e06dc740519781d6465a7dfc1b1035e3aea74ec1b7036a3a72751cfbf03663a8a907c1b9030d201e02f8463100e4274098520d8a7e16ea905c0cb074e00fc046520981960e9c01f86e49cc745840374e0d9dee38347315207808e0242902c1c1095b04040c24187895a061a901c6210ad617a2900c107030947fe0d982b7025547f621684e9096547ee07d91f9837206128fbc1850312042425951f5834e03cc22e812d09261e5c38351f3837607b27efc0bd1fbd460e2a391828afb00b407e80ff06c615de2bb857d0cc547c609e91ef81d207928f6c0bd03c93f7e076863105250c5618a83130cc53aae7558fdea3d7109422551e98bfe1afa875c0bd21d5479e1f58362a3cb0f343da51e380ce071c06151e1806601ba8efc68909de1b0a8eec77f07f9476e0e48132a3b3432c17a51d78c121afa8eac01721e5474e29c855ea3a3071c8e7c27105cd47362f985bea35301248d451cb82c2429a8e4c273051945b6033916ca38f09c485e51c584ca440201bc03700dd470e0e582e6a38309c40e59166a37f072c84751bd884a1cfa8ddc51707f146e6180834ea36f17d406151b584e20a328d9c0f90275461e0e38067230d46c626586aea3570fbc8d5508f84fe423a8d7c5390b8146ae35e91aa8023426c00851ad88c604c28aac7b522a946ae13f8616a353059c87945eb8dea1ea42f5519ba3360b9a8d3c6bd05d146961848362a347133c8a551a188aa15a41b1519f809643ca8cec2e905ce1a248cdc27f0d7d46661808350a32f14840f5519587be0d8a8c9c6890d7d464607c8132a31f105431d516987da030a8afc40d0c7545663ba83f8a2af1e6425251538dae19528a8c0e1077602428a5c6af0eaa0bda187c30f061a198a8a3c1b10f69448e34484ef0d7d443e071910d82c643ee02490f2a19f0384047505d80a2023a40cc0dd03c91b9603d86e4902b1a84887424580fe0912409c0d307f120461e69146901f02048a8480d8102457a39ac3db0e6920261339158900f0f4c87d48058d424432175c6a105d51ff603591688feb069c8a947ed80f6455a3f2c6a722451f7635090ce80df017403745b18d4616c22d7c6a30b5d129635284a48ab3199c2ac408d80f60232123c07f048d060603e818086a7018c1a9435180c60d421c1c08107050d3e031834e86af018c1ab435580c60d5210dc061043504c602f8130825b017c096412f80be04ba095c05f02550e060408380888f19a422344458cd21112221c6690885092603f8248870b02041c246938cca1a4a35ac6a10d690b2e35382ca89531a9425444a78d4a129a3edc6a520b90b4635382d0859f1a9c16742cd8d4e0b3234bc6650d2d110633484408d6f1a8435b455b8cce156a2aac6670aa9155e333855680ef019c03b47d98ffa1fb23e2c7fd0f891e363fe878c8e771ff439d47bb8ffa1eea3eac80d10111c5640687148f931fd43e447938fea1e4a37dc7f50df51ed6402914a8edb20143ea4757900a1db23aac7570ea91d263ab87488e371d5c38d470b8eae1c2a3d9c7b50f651e863da87a08f0f1ed43c347198f6a1c623e8c7e50fa11f1e3f287c68f7b1f943de46cb90321b2a3e5c8190f951f0640c87c08e971d2c3ee47ab8e961eaa3cbc74b0f2d1dfe3a5877e8f531ea43ed47a78fb21e9a3cac7d90f291c863ec87208ba3201c2e8475b900e1d6a357c8150d5d202e40986ae9013202c35747f390121aba3f8c8110d5d1fbe40786ae8cab1fcc32a47e98fe219523e9c7ef0ca91b2e3f486548ba31f4c2e840118d9600428c6c0db008e43ca10ec069043944fe352913e8d731a8435c511f80ca447a8c5c6850d3542ce04390b2a16b021c85a50ab810e42aa1cbc089072d02560418094873302241cc439d81120e72110c0690441087e034821e844701a4111424d810e0932127c087049d09460438250a0cb021c8324253810e094a099c067026504e603381388277)) (q (ReplayFast.packedGroup 6 0x6d437a53178632198a98ac15702694c4e130821aa62348bc34b530f8ce62812986c3e90b660c641cc530ba40a11d290ec4ef0a46109490e847098c3130c2668c60a61319c4533479f8fa21e7a983c3790b5d4c163fc87b90aa942e626186a5053205fc85c53038bf24c0634386bea32b0dcc8ca8376a5ff14c42aa52fd837a4a9a93bc539235e49dc2dd52fb871e0f0a97cc5370abd0cfe198833f006145c600b9170a5ef0b8417b52f580a60252979cf591ee216b47bd48c18d421a8c46688ad11814bc626681111bbd436e34390daa5db14bc3339068a5d7009c87a526b881614aa934c5d30d891fa63f4923b8f0e11028c2c4cb2441442e1be9046a19b134440250c38ba61ada78ec5f10c6938b671c8e2d0322372a6f2c40b078123b6044808711d91ec63d8851a91db173c2e4886d235e21ca458c4cf098623b2412cde5104a0b244584ef58bda1ea437a4ef19c6606446e14ee98cca0b8c17548b18106021445888249daf02240418411078138de3328ed69be3022404284eb096d37960438de51be206440ca8e369be3379404180871b8e063c6f84ed7a25a495a769c4c50cca122440587ef0f0e48ea73dc37d094938be210844291b7022404288da9c2f19fc8614ddf883e1204221491b8d4e49aa46dc427097122c676982b71c2e39ec0cb8dde833b38bc0ce88b1004a02c4099813b01660b9c7748ed723160a64044808511b61d24166817f22ee246a46dc0851042236c48d817f1ddd236e0448085085a236c25d894909a21f72774c025016204cc09d88a523163b5e0af815b104938be0ce88b1004a02c4099813b24d238ba769c083010a3b4471481971bc538be45282d511cd38ae3f886d30c511f8e3f187f09c1b1fc46fbc7bd0aa937960418087010a379476981971c5537d615e86d70d2537a688586b691b70224042842d09ee12ea456c089010e4732444c8730b8a21d2412c083010a137e4448f1c833b02c4012813b1de2067426f8824911337dc71d81951be9209645888970ce60a6409380b30162020c17388d705aa433415e8df7059a208e3a1873889bf02c4012813b033a494c45880b30106021417384df111205fc41191df115a0b6c7178de9032e3b5c8c28eee904702c405381eb25d9137e01280b1026604f409d8ef509be0b54171882325d5137e093817f098619cc14c8089010601e404380851c1a0b347178ee91bd21d143a3803b032e1cec3d090cd1dae0b0c468882511b6424c130842123be359425388e9018e01bc1e984df21cd3bd6012817f25e2461477a50bba176207278ecf1d1dad4bb6976817f25e3020c04292f11c611b5e36b8802a5e33b640cb8dea833b02c405982e7033922663c3880120990ea62778524833b0094058813b1de24bc401280b102660564392815b116204f40bf83a90339208e8ef88e8833b02c40128133024202c4012813b1de24bc4392813302b6043433288b10d4e208c4468889098605fc210880b0e321e840ce84a703b21344292889890473bc433286a71046130c468842125e6236c91f52f3a3be149447484d105c62012978c725004a02c4099815b0276225c41188d6a5df13542534ef1811202148bb43a98112020c0428ed51de2379c6b183a901924506019806f22821fb2976c88d0912226246dc8d10912236a975d2eb0912234416a888ca5d7236c16a8898a19b19cc14c82d521993c6e36a8442916322c478d523fa47e1fba974d26b08813bd604180851de922ee33286910ff21ee43ea864b0aad22c601280b10266056c0b0815f110e04ec0598083004e021416288c721ea0b9c45788b103b222ec8ef88cd05c237dc78ece2f032e37a26fbc18f03223732458c8af0106021445888bb23be23341708f1c916319cc04184c925d222c471f88b5832a37da458c665091222d4932925b066e22e419d88b10d4a22f42d085cf225d4ba60428d5f1da208bc76d4f1d9bea3b5c0ca8e3a9e3722bc4438025016204cc09d80b305ce022404180851e3a4ba44118f1b085a12ec17084f711993c7645788870162009409d80b305ce029c04180850e4a07ac8ef88cd05c23bbc70281951cb1208e04192e91e360b5441188b89e3738140c88f1890474ba40bd882308aa0224041807905ba0b8446691df117607646f98f1d032a128471c8f2302b211b46b78f1b018e0c141e886cf069d4ba60428ed51dde076416a82e11176477c46652e78d121b0a77ace5d1dea065470452e584ea07fc10f52e384de4b62970c205040e198a96fd0470906134c96ec79b0f5e146a96dc07f04b21bd296cc1f7043d0d5e1ea83050ae20d5a96bc57106a94b5607b86f0a5a74a0c1cf52d181020f4c3da52cf846e3de2966c149025d4b2e28884e4a59319d435b52c781d24b160de80c2a58703a4960c1bf01854afe13690aaa33f038c8cf52bd8b964a3a40bc8170fed4aee83086928583019c16052b98a62156295bc62b256b1b4c3ff52b38a5e14cc58f4e639cc60d3a958cdd7029236f2894d129094d4abe24a87970dc50b06035847285730ae432482c0a55b12841c047338e961cca955c581043d4aa63d9880aa54f021c13b80c2a54b10f424852a3820e437427b82e8a54303cc07b8dbea53f06f4173529d815a0b9a378c05f0de14a6e02c8030a53313bc17441f384b207cc123529787b215ac1a852958382) (ReplayFast.packedGroup 6 0x103431954438d021afaa16d42d073151060288094a87f0a0431b5317862e4c5aa1ed3530b12437c31b543b88fe1224648542f8b8e50baa16c0c1015e50b2a1cc5330bbe16baa1bc0ed051950d620a8632988b1eec622543387e218eaa18ca890b9e290aa17c5c9147d50b6146941e980f133426484cf180d50ae0288090a853133c6084b9f899e2e7aa13c1d922955096170914aa84717242e38c388f0f1e1c223542182ee4a0aa0fc3dd07d218e2a0ec3dd0731506e2e79304a833334c23e8c9ea82f1a2c2c2541586220f941cc541386da01341ba4c6595ce0b846324e158d4614c42e3855783fa155a709ce131c06189c70a5411876a0f742258429084e0e7aa07c6890cc550360ec81d31395502e33b84dd10294a1e9438518a8130e7c1ee83c4a80f1364646540583b2500e16a93d4a66b19c499a540183860bb29f6c5cb27d9103e20780c2a7ff19742c253fd85020bf28a1d1430d294fee33c82e10d6d111622293f98f0e1efa9f9c3e904f24fca9fbc6870b1d4fd618c830b0abd4fce127802f073d4f9e2cb93e727a74f4c40e53f186724be20c6c1c103194fbe3d9851ea79f1a849e753ed8b3a4fae3ea87f90d2d4f8e29b93e2a7d31e1c2224e0d8a5e16442e58e0ca7cf19d42ec86b4a7cb1a1423853e38d0616129f0c4310cc54f7e2448446a7bb02f40f64817902e1a525b5c2db16d54d2635c928726914f6e2058522a7b3076424493d4a7af07649ead22f20994f4e3fd912aa593176496453d18372030a9e7c7d50ff244aa9e6c5cb0d5d4f2e2e28cf0a7931fe434853c783aa263a9e2c1d917fd4f0e24189a2a78306e40f55135a26a1ada9dfc5c50b8e31ca9decd030b9633b299ac483244147d60a691f4822b010c08a532f81a64e7a859c3e921654a2e2c8928aa60b164c982532d81a64cb2992c30326494c8e99a9322a5970f3496552a383964a8a403c1b5100d480e1ec92028afb0fb42be531d81d207aa622c5c71889423e041908e807b00f404652d784de4cba0d8c1b126394b1e1ec92d69d4709c49634e9d9d3a3a8a122c2630489204606b8810901f0f54407480d87a2203239ac1b70e690bae33282eaa5a70f249694509838a14229ddc1c526954c560dd9314a43b1a2490e52bd8b224af29dcc27d25554ede17087dca51b13149465197837e465a3f6c0c70fd941ae332906aa76b09dc85548c18d4e23020c3c1c5030d419613a906487370e6c1cc8427061611429d9c3ef04f2030a9d8c7fb0d254ebe0fb90f4a75b09bc1114115887a0452376c6ed0002002c73153ab83ee08829d4c65f0b150d4e1808352a74f038404953a587d209e42db8614a62707d498953a38d1210b427b8470a57313dc9414ed98f06110a6f5c59d0b2e2e0a622c321257130d66f58c450b9a172c61a4c459bd633ac2e78c449bd717142e485c7186d22d66f588b51db14e860728292a0b311a482c508f80ca036c847539f8a2e0ff2903c0db240d4e7602480f902b204929cdc1f904214e6621384b4a72f071492646e5819a0f3c37250d78986435a2a1c54300614b4e18183a3070142ce2db92d283ff07fc8594045808a1544194450987ce12bc28453958a8a0e342dd46138b0a1a2c09d46118c22030430953938bb21adc40e873b0f8a0aec3288572a51714bc95e85d9251541ce12e80d90c4e41ca9c8c053011d4e3e2408485090e31ba9c6d0fd069d4e2e2e78554a60b19bc29793050d254e261568564a70f04b437f86f902294e1625f842108814e0e3d7851ea7031ad482b8694a6ff1b4434b537d856e0bd2954d2a90a3d4dee2f88588a003069c06a86f09feb10dc3314deb832e063c6f5475385fa147c3d987529f3340047fa85ad1f314de60da937788c604b29bac65908994dce32e8450a6e301ac034868b0b1511ee345847aa44f1344913536f8eaa0bd29b6c7070f5613929b5c6710d294da60ec851ea6cf02e405b82e6a6cb08fc8245363902e44aa9b0c6810d314d7e0a381a703bd4d7605c80a9052538be25f8e2ea6b716dc12753598d221b2c3fb53578ece43f484d9101000e04b29aac5310b8e155a9a9c5370ac14d4632e865708ed4d3e05c80a9051942de85b8d9491cb0764472534d8a6e15929a5c4af21b9411629785548b1b1a2c82245898b1a195c2c4525d884a497299cc66d0d694b561c785ba9abf1a1c99c4d41860a0e0269cc1ad25a934de69b8d431a6a06446a04d379a6e34e40ca8d5e9a6f065c0c78d36a693131428d5347883e11029a2c28905f9234e469828912154d0e11282271b414d06034806700ca364474b81451e1141160358067084a11da818cda9028e3552817c13f1aa938e671c81450296387271cce3902823a127cac21b0e0604c27c5d02f1f263e2c2b58f94a05f4114817856d206141162b7857120894cfe17087dd267b0bd499dc755104142de1128da28f171e2c85b533980d601a42fc858c90630b5441853379ad608b46b65335845e08dc78250c9a1921102999c22b044e3d12998c06b00d21eb629b858a8043004c01082108f171e2c3d6532fa1e6006487a532d8dc21d9c1a7800500dd16e62db85b90b094cae86582f6a653006c0118029005e4c9e825844ea64b0f241d18381064e1d743b845c38a7e170a991cf1504563c2a990c30b072d4c7e10090f4a63b12840c0531b835a03dc098531980be))) (q (q (ReplayFast.packedGroup 6 0x3dac1138da4ab2314f42b0558f8bee560431c502f89d24a0a71cce391ade40bc6a24b978d4e1a8c5cb558d8d4a1a9c5bc5329866a4ca2ac5c5f10b794f8634593e0aacf08fcab3554baa9618daab5c0892ad527c617082db13e156261f0850aab0f131428f5585814e02cc146558384da0942abac0c12ae9560613682730b7955fe29c93530be24afc2de557d84da0932abdc2c71fc555e60e08134aaef552c8e45575815e0a32ab9c1c1020204caab8c317086d55ae18580309c4713449b14d49aad638fc6a481451c4555be09680070f6955b6079812caad755ac6ad814b1d0d55ae09f81411ae555a618b8396aa0702aca8155678ba616f224fc7430fd6127c166556588c634e2ab1cb9d05aa2cdaab0c66527d5557e16d82f6a9f714e492385c103f25562a31d4fb28c6318aaa8d5412aa14cceaab86629b3b36746bd93331e7d55765df82db16c1556e0828662aab317042fb824caaaf0a7414f8030a4431994a4e9220a2a3014c8a85555839205caaa5c0ad015e18626ced54b1b39554e7e08db504563e0a3c5c66d0f154e063369380aaa32d2c1718accaa9f1364647554d9592177c563554b846208946c453399b563ed41158f78a26b134499c42cf85b644d41674aab85b60b84555554989122aa2aa3cfe31f660bcc790554585b60b2a4c4c2d51311537ea6f89c309ba26d24e4c9c909a627026cecf6126663672376c0630dd9550e59d82e31579550617082db156d54fe57a8b6320922f02a9ec73b1039541e3369506aa7706fc2855539aa663d841178d9caa6f08648565535966a0b545cd540b8982502aa99c22d046e36228c2c66508fe46129e9c5cd1c6d4ce69e99338aa6310cc1cc40238026008c032806b06920dcaa97c273052154b63368667247610ec9e7552b839a14aaa94c3eb06e9315662a847f091a26eaa93c4871359549664289ef090232aa1c3c3c11d020e1c84b546fa8de114aa91c5d705c20baaa90d52108fe12344aa55219496121c4a94c5598aa121c4d5551f884212fc35a551d8d16161aa8dd29502d9546652c8a6909022582a8bc47723b611c2a09c375282643caa8ac1b320e5544e32c844aaa2314c42d7550f882a0dd2a86c2e105e9542e210841f17854fb633393eca60b0c74982550989de4c0aa61c2d323bd1ad6a6187f288cf19dc23386b4aa0f19dc33c8b02aa0b4cec35b5503815e1432a80c81b0d6d53fea7f84bf09823042a7fcc6309963092a7ed2bd17ed53ee210842318b153e64e5848719211e7e3cf905ea9ef120c24789b6a9eb120c62853358cca4cd22a1c68b0cc615042a15173866e45caa79c33308a11e3e33b8129276e119e3c78466902f19b440b54f18906122452554ef8ce219cc57b54ed827a0b1aa75c35f06d953a62e38a9aa9cf17e49818635238218caa60d4c10f6d311633386a3188953962e38a54a9c7123423f89b4a2af455c3db544f85c2175ca2752dd814a1e9c27051298cee108c26e91292189411e25e848525ba411aa70c2890b3e18aa544ca890b8a171c54554df89aa13644d945b18a6216c2881c5df220507f635181fd25fd1f9e35286a314e518be3f3862e998b1a943518cc4a9bb0a2454c54db8a6619f42ea94d9843215caa6bc4ff06b611caa6ac3e70a09103e200840ea9a712a4a68c79f0b5d45a60359168a99f00bc21b4c45988a1fbaa18c10d088d50bea179430a99b0c541b14e158cce38523dfc3210f7d4c7e13e931ea99702bc285478b8d2a415c35b45198f161462a64c6870d81531e82a90c2a56b4ad431754c5827e146aa61c799094d53063cc94a4a97f175c9fd54bd851228a2a5dc1f70b1552e635086a31a0d52de1f38398a96b1a8c3ea54b38a6e52aaa58c5ff081218caa57c27d21e952b61af8374a9570d7ca0b54a98ce2488a9c2c4d10d85490633992412709529e51b85c914a95296210905e996b1a943518cb4a5df108497754a394fe172451e54a194aa171452b549f8ce619bc57653938cf24e4a9efc4c527bd527633686730cde2cb2a4dc66524415266212940ea92f26ec1be899a97af1a943518bd6a437200c90d5409a8120f0aa4ac6710ce62be2a49c30b0731524654e85c91491523e54e85c5154151e6a3c85c90b8a2912a46ca750b8a29caa45ca9b0b8a2a7aa44ca9b0b92291aa43c5c5140952163088ffca9074cf435b5481a7f60b8499e547f8faa1d3c17e547da2320dc2a3dc3190abd51e654c85cd14852a2654c85cb1511501e26a9406a8ef137426a8c96a8eb13242618cb6a42f199490b547389ba3242a38d0af0d2951be18e923aa0c34184348546d8cde336aa35c68b0cc551a62e38a2a9863133c2648c30985313246144ba38992133c5d14c29899e30a2a33c42700b2015422853ff85c241ba62ec4c309923172368c6d10d254aee9ff8470a477171c95d92fe8f7f4bfc91d87bea8cb1084a31c41f191d41a63d487688a9b153483454618b9e0c84974545f8bbe19d435a545d8642193aa2dca0914d604a44b1545989122c42a2bc4150c6d4b5e07292d6a8ab105429447878f0e1efaa29c4d90d694496297866f22494ff69fe8638a87f174ca1f545183b20bf28a2d1450c75513e99e93faa69313649a452e98cd24ba2a26c0df0c6d512e20885268e171e24385815482a704a43c4870b02a551262088632a88f1a2c1af8470a88b) (ReplayFast.packedGroup 6 0x2432b45d68b12595a3605980b105cd5a2e2cf89429b5b0b246d64d8d816602c41764d7f8166009c87a8d8d002a08a41088d7e9b7336e42b68d8cad13103419c83c50ace44248af56878d46172426787d4ad0b13242668b5aad0700b421996238972588c259568189922ed2830d06125fd59fe26184cd16b12dc626184c916e12f4e26484c317a559f60438089235d59ee35185c52935541616d95052abd59e633285970fc559de19092feaceb09fc2de56738ec21e42b38d06906a945868b08250acdf0f2c83b8250acdb06ccab6566b81a645220fec5c703f948be339922e89ff13fc8f4566998d2123c4d45667891212344e64535891212344e840118a6a0042b32cc730b2631e2b31d5ab0c65598624689b6acbf106431d565d882e57960f1852aa9bf010caf249c9a9be27244ea565b8cf21a841718de8acb314fc2de54d98cfa5362b2bd609275a18d2b2ac53f0c0616f2b29c0fb277559460e58504ac9f1a9c8374317862e12ac1cf564d89724e5c259464f8c9e4f22b25c04f012959261a0844aab570fbcad555cd8d121404361520d85c619cc2cd8f4b0dae44aa85bc3ef07ce48327b4c6870c06161a7a5c2192b993d0e7a190b71b053d0e7a1822b044e3d2a7a1cf4304623da2b23c28914ad591651a8a2d259228c2b21c05d01a209640525241891249028abc4bf084214c4190938b06fa455ab20c2e32c770a641654e7b884639eaac5c67324ad3b5629f958a9bcf58ec76a8de6ac7f03ec07f84b4ac7b17c4906563b832e379ab1cc197031e378a5a2cbf9168a0b8c56355bb88ba56eab1bc1a901ae1bdab1ac6110c2a0fbc361533b8cfa0864ae346d9a0920b5436c4f459e8a3d4c7da82251ef13d167a2823304523d827a2cf45045a3cfa7c6d33b25ed3e1e29180eb0a4938d633484cd0fa92dae5e68b6b195938c67188f870ad63e32718c56f0ada40926f9cdf31b8938a66eb8e31032238fa6f9ce29032238d26f3cdf3031e379a76ac1951da958ce67296329db7065c0ca8eda99cb166c2d085a319c958ceb198cf10b32339ab19c5950b3e33f2975d2eb018540c68188151028a3aba746ce8d02a205147504e8dac66354a6a7cd4f02a23a32b19c1471b41353e6c081471a9d58c607b812ca5c34b84126562f87ce12bc990562d87ce4c82b15d2e1216958a622e8490ac4f041409d549387ba524ab12c2990599588e0e28184ac43072409c561f9342306c0948ae0a267069c899812aac3b0dac295561b9ede0adc7ee561981f243e40995617a75e012c05690f2aaf30404abc561581c607b2638cccf18e21224673561387ca0c441b1533da5920a2499e5611ac222f9c0ea8998ac2307640e989d48ac757fc25c84b50ac60c2ca5b5069a0d217a2afec3db0bdd0afe2c9857480230afcafe805f0021583e1c784b8ac1b13ac25a415b82b6582e07c8136ac1309f41115607838e04e2b02c48d099a526a36ac6d526d5580e1e483faa8e327d4b019605148e16842d18a3f148a4be419d8a37144251c451e8415231e18cc14085d30bf25204524547183b219cc2449471209a134440193030eaa4bdc5245605a312580e520859b0b2a291c51f926d8d321a7c32b926c9177199c45d86450c86155a227c121089d580633686a1293557fe32e84b509720c64a5b55fd85760afc0d9812c8e171c2c22355fb8d121afc27b95f987ce0e5aafbd51912b212244a95519891e1234527541faa4254622fad41f0bea16eaafac395096557ce2188476a7d7199426793eaa1830164ab544a7a182129aae2c47f2b8a48f285dc67921761f72af8c5cf188d44ee18283d100c602040d686f70dde1dcc883838102fe44ea100c201044101161d18044abdf06d422d956cabdb0f5c8dc55eb879611748dc516581ce01940e59164abd3038c295425187a20c141a7420784a2093410385baabcf04049dd51ad836a46b2af2c3012bc710f419355e18a7216f2aefc5f30c6957762f985bc9d1b0514746538585a64e12aedc6e100dd576633b90bb0d71575e99d955eabab01ac03384731121220e16d8882aba716dc1cc55d182fe44faae7d41b1079573614c82ba88cb107c23255cb8676157aa38c4c5091251c2ae4c141027e35d278dcf1b0d21571e14c82d5057557163fc95c38f064d1a9b9d3730ac9570618e836eab7f0cec97c528b8cea4a2a996c3cb26594b7e25e92deab7704fcadd55118b8e54422d8c5c70b6131762668c5ca7e716dc9f952ff8b8e4bfa847c1cb211d00f6065803cab7b1a84ac64b978d422e5a98ac0f926291276352849ca1b3199486c46cd80be1b329abc05f26ad010602083010aa210f419555bb834e55b2731c145265a426c3fa800f0006398a69cc07d1a7156e602590d2ab6f13043f755b589de149aad9c1d30e2d4ad695a9256ab630a2483755af82421132ad6c1bd23354a7e35f86c304fe4a7a917d22f0d2548ce2ff92328e2f130c210811108861c5c86b55ab84e64b0aad4c4eb0a4d569e0ec84c90a355696ad28d030b9a311aad2c5c50b92312a6d4ce5d1b52050475755a389aa1f727a8cfb31ea208947ba55a1810602241e1559f810a022425c559d87a612846a0559b8cb2196c08555998a760cd42af457f8afe198aacbc4d10a49259616d8964ab2b072c17653dd815a4f72aa7c1b921b951dea3b954f196d558eab18c02ab27)) (q (ReplayFast.packedGroup 6 0x23fe3bb876f070523be1d1960291d7034c1fe914d00dd23a62318c9a91bf1684652475389921d4a46bc6f126ae2356007834e91a323447a98f79044e36aa468c8d1045e08a46bd48d19e7e08d46c448cf83c214a2466c1e10a492306a9c9338917325944b34881a6464cdc6ba487585b60b84557486b84de0a3242bc1bf03d9139e7a1886b09ce215c7a1886b09ce35e2439caf516c60b545e0487196de2c1416a8bd090d73d0c11982350452361a42bc22d1aed147eac085f70c69127616d8ab2877f0ab490c42ed899a133c605402985b6593a00ec8571172244c43a801d0052172424e83bf11dd00a6b3e8872803b244cb3e8873122621d400e87d7117221c200ec0b301620bb4440802910ea007443586a50cca1fcc88887990faa206c45c89130cda147c0bf80288a3f147c46088df2b7e2342460c089010a0b6c92f86b70b5a3bda28fd4a50952147c16d925f0b5a1ada45cc59b00391f5e29b85f90d0e1f5c2c248b1884a51aa450c3650abd21ae24c88b090cf199483747af8672159a28fc8cf27e2237a24ed3f128e100a601488db003a16842cd89152b7e245a014c0a701660a3401488a110ea230400e88eb093a147c044808510ce215c6f88881096e0b6c866451f810a235c46888cf1be240bc47488d50cda461224ec02910ea23ac46088a1003a19943ea87af10c62174435848903b250cc28f40298112020c04288cd120e22e425c841d096e134424e88ff0052379448448cd803a022404288cd22ee23d40428089096e020c1e0852124d52336483801d119a24642cb93f1122d2426490801c91ef19c48c248f591ea11fc244890891eb23d424188f69243248c2ce89209267107c23f844292631084496c111088523fe00e88ff0b3a23e2495d04d217e4122489c01d0b4221b21dfc40d077d241e0448083081a0f0245ac8b51c5123ae26684cf099223ac76b88f69163132426188b11dae244a476c3412b41233600e89190b3a245245cc01d0b462462457c33b23d52286476947090eb00742d18874913b044471f489b884a113a443c12124b1211e18e91ea904f0484929482586fa1724a6884a4877f02240418339077d1f5e97c83650c6500a6262808901060f04ad083f1063a432200ec01d016a00a484a887a8d9317e4a1a45c38112021c2e146bd8cb6197c2c2408b9e320514754401d8116007443d45599de2389a03ccded1d9e0654719401da6c2007445088870d3100760448085096e007405880b5014e02cc975822f0ab20bbc0448087010a01e476e8f5d1eb6128445c88d705aa225a03cc01d016202d405380b325d608bc2ac819d010a0bbc73f805d0112020c03c86bd1dca3b8c6f18e7d1dc20f4c063846304c61b3c12846bd833a02cc05882ef045e007405a80a725d6022435e8f7f1d2a3df4250846322fe241a2acc0b301620bbc04380851ebe3e0435e8ee689cf08bc11b82351e7905f626486a703b251fa0bcc17902fa1b2224ec3392b410bc6a8781ea848706546f74241860a2372045d5852d1a0bc4b3e8089010601e40438085093a139c41388a5127a239c0ce88c70fae0b546b28d991a7a36bc6cf8d570482090c06583d1060a06b407b913b01161b22273c2f1093a02cc013855909ce087c46f88af0fae15bc4238d8a8ab34d84178849d2cfa02d405984e70c32156431a88248ab302cc178967d016a1864013821f0ab236e2412c0b3016a1864499893b113a24c42eb82e11b6d139e05984e68faf021c0428d9b1b5a359a2acc56f0fad139e29b86830b164ebc9a9449d919a21ea178c4e7119a24b42ca89370cce229405a80b30162007405380890106021c04292eb0b12167c2e989430bf23b544a4893d0cf2171c29882f111ce067446388252a824fec14c91a910363aac7ee8f6b1dde38143dc8229093a226c2ac490d8cb64ea2412c8a5129219e405980b105e2067446388e72a0a073441248e39b8615446e748cd814e005487988bf858a1a7a443c089010a196425c4847810e02146c282c91ac1139e4238d7f09ce1f5c2b78887117e24c405980b105e2238a45fc089010e16fa443c93b113a19e405980b1010602142e982f111be22fc17095051a7a06446b247d78166009c10f80b1010e02146c28d6105e2362c35ec2c9115e221c17088cc89cf02cc013821f0112021c35884e70d7a36146c7892b1b2e0f44182856b04ca17bc46287d689cf139c35ec56f26c224da273c0b3004e087c273819d1aa1139e0598027043e1ac42738d930d7a243422e8d90921b021c6c280851ac2362c13181ad01ee02246c783d1010634ec03180b1014e01e4128876721fa426c880812d019204f40f28d6a89cf02146b081ad0112363c18283d108c61284273938d0f49238e0ce80b3004e087c05a80870b4e1864471890d125615bc44e893b05c622fa495cd850b5a365a486cd990b5a36da471c0b3004e087c0448daf1ab2363c71882b71139226e18283d1074e238a423c89b108e3632471c381118a1dc244dd1891135237603180cd21fd231687e8350917b1dacb1b48a1816a02c48bf850c9137211c4a480b5016602c400e80a7114a4bac2c485d311ce0b849fd8d8b104208b49b74847ad1a436c05980a72d1641ec1628293108e24ac46e889b117a0a2416a8d9e908f02c401281330b3e238c4508847118a0b548bf8d570252) (ReplayFast.packedGroup 6 0xfe424a84912596173471a866d2a0100361a98dd50c32011404f89191b82238c6e280610346099c0528721001a36f40e48dd90a2a38b430d8ef11eb6077a778c0ab017a0bcc778400d91c6371403083531baa186404f81a304ce440439182b7043600347bf86cc813f0d4c6ea861911c6371403e809f1b7e07040e181c51b7a37346ec80091acf116c6eb491986a6375430c88e31b8a068c6b381bb037206f469a8dbd1b7e4a846e6807d04ce0adc78c86cc8c33034c06b8f5e808b15a412d8dd106a637544718dc5017e02f485f8d351aee37041b38ddb1b9e375c2b685171bba186412d8dd106a637544718dc500c2068c022961308aa246405287b50f4e1dd41fc83a108f2126427c84e11bb1246612d8dd10622238c6e2826704c237346e381c3039642ca022c3531baa238c6e28061034602f46e9892306060fe43bc87770eea1d743b787b5008a0e0c1308dc30b4e09546e3461980fe020403e8dc71ba636fcb0985b70386573430c400580de00141a8425b86a637541e5825b1b7a07046df807d0346238c6e280610376370406b81c71b9a099c05287a7220243f40e48dd9017e02f4716861b1bae11649658355258e1ac42b486171bb9096e6eb83531baa0f2c4718dc508ba096c6e08d67037206f469a8dbf1b9a034c404425b88ba0d4c6ea83cb11c6371403081a31a16035c28b814712321c1c380876b0efe1e5c1a78355258e0fe448b8491092a002c2e684cb2202096cb3c435391c6371485f8d351aee37046ed90ff1b9208a46e58dc32396375c1b483531b7a37443b3909b1233051c4718dc512323bdc83943539bb642fc69a88e31b8a0da41b58dd71ba2373c2b7835308b211748648dd8a1ff376c47190cd845a3712864c1c91b7942fe6ed88e3214f08bc6e250958a7e16dc2c35073856e37327efd35b1ba53e5606a80d11ebf37046bb8d349def068c0e381c3039636f495093771bb13bbe1eb8ef691c702ac05e88e31b7a3d7c87a80191817302c8794ee78e0e1dac1aa48e3815602f487a801911c604f48798f191a69238e8328dc700fe02f487a822300be02ac7af8d771b82238c2c083691dce376c6ee8dd71baa373413283cf0c42035c28b91dd2c6d238e05e90f51ebe35dc6e090651b8e01fc0fb8dc3044615a40d18dd111c6376c1198dc91bae11747ef8dd501ae0f2c1aa88d70ece098c84d8dcd025a070c95048e39ba202f487a80ab1ebe35dc6e090651b8e01fc0fb8203044615a40d18ddd1dce0f641328dcd1bb61614a0b86871bae117446b835501ae1d9c6ea909b06d604b4471934d25423bbc6504f7f828e375a7afcddb1a6a02f411a8f5da75e370a7adc0ab017a04f478c8d3521e600647ad90f51b893d6e78c8d35027a02ac879804b1b8608a46ed4f5388b257b42728f438f4e1d9a78ccdd7256205440dd8dc09def118c1aa4ef185263722777c6b3038a3762773c1f704f6376c1468d849dcb35d46de4ee387da0d8a770c1c702753b760d98db69d9f03944354eab81d245b274ac3c906060e0a73fc30506a135de6e58d671bb605a48b58dc304664b5c6e44d679b8a376c6bb8dc91ace429c1148dc29cfb0da46ea4e3f8ad21c346ea82751b8e01fc1378dc904fa377402f825725b61ed43d4871d1c7e17b43118dda9cdf0d546e84e3f818202f435886b31bb2142c28785211b82375c179814703bd1c3613a8dc700fe09bc6e4827d1bba017c12b80c1017a03641e786250dee1bbc3a5870d0bd217b42d686b10d66374c6ec850d093212bc6df92a105920602004c1b300be0adc003910122261c8c006821a800f001c0048f949c67095c13782711b8a37340fa82b704361c0c98d4e318206556a716c3cd229d38a66ea80e71c4f34d470cc2371bb537be25c850c9bdb03946e48ddb045a08cc6e290e11b8537963bc87750e0255ba6f1c06501ca030a6dcc1a904ba1ed26dbc07f04c644026d7c22b1b8936b66e28dab845e376a6cdc22b1b913666187929a9b2f06cc3674d93839204d26c7c4591bad36361e78ddc9b0b370c6bfc2331b9135ee0728dc91af308cc6ed4d6187ae35846ec4d779b9645ac1128dc29aeb11746eb4d6782d2372a399c0d90c4e0ff2123c265048e1ccc2f4431787ce0c5a6b2c3b5292535861e883cb1ba6375404491649ab3040491a4d57845a376a69ed5e71b7d07fe12f862501b20f2c0318237045a08cc69a8dcb1b8a370c8b590e11b8237340d481ff252e0bfc00583050dee41cc8aa8dd30e9614541d092031bb2169ca5b41ff8466370c11b8d351b9645ac6e0822d1b8a43846e681a901b2097c1e580630ed243f43d49101240601fc2d381ff1b8d34ee6ed82291b86472c6e54c0b82c2372a5e8c5cf14912f062448a7a972712244fb4b6f9bce38b25a2cb4517260b545964b41964a2fc416a8b8a95632ac456282e316852ac617082db156112765a282e109392abe4f889f314160b8c51a49f193e2282416a8a1e931322e44c48998917322e44be49659e4235bc0a48e8492935544ab14943aaa2250c16d887505c255224a1d543091224f656182e316810afe29782be92772a8c542848914b524de0a4814f02a23862491c9231cde0e9c6ea492387560e8c6e9492186024a5a48cc1a708ba04ba48bc3cb273d24562898c92922703cc366490980b20d22483c0c7228123be1d188ef0b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c012800d06ba37b46ed80c304e209ec8668dc8843f1c3473e41b1856e469c6e6412b800a36f400f8025001a0e12022c0051b7a03c4016812b06c6115410f8dd506d234d495881b10146027409690e9008906c6095821f1baa0da469a80051bb636f400f8025001a09a46ec81b50362031406880c31b9209bc8534269843e375409580a5000a36f400f8025001a09a46e48385a38203b46e6915b056e3712134c21f1baa0da4713421f825600146de801f004a09a410f81a7036637046e68ea31c4e372210fc2691a6a18640d8821f1b5909a6016812b06c6375c22a80051b7a098407880251aee0d9c2f78dc11bb6373c0d3851704d204b46ee87071dee1dfc6e483ff1e3106c6016812b06c611540028dbd04c203c40d8812d081e1bc20d8c005036104ae0028dbd04c203c41e383eb07ca0f7c6ec8dd31baa06d4040861902561bc40d8c6f51b7904ae0028dbd07d6359c6ec40a5800a36f413080f1014a0f1c1f583e507be37646e98dd5036a020430c8d67222502960958d35014a37140d88e18808b0d94022421f80560f3c9dc8ddc836300ac00681b104de0e12052c0a5025704ac383877f004a35dc1b483671b8237546e78dd70a2e3c646bc8dc903623bdc6c64045a5620112095c0051b7a1c0c6e6812b0146069c0d88dc11b9235dc69a8daf04f6087a095c0051b7a03c40954703800a36f407881b3025704ac37ac5ef256234d22f7cd771efe37020d8c0051b7a017c13080f1005a17bc139826f04e209b46ee8dc51b9a371c0d9807f0362440430c8dd51bb615b4989872706d21c1469a92b123fd1bbe38193128bdf00146de826101e2007c012800d0186378c06280e91a6a37040a281a702561b34207d09b0002576a10fc0051b7a00ac0da81a7035a37646e08dbf241e041c2bd821e870b1ff49558ddc86af09bc2bf41b18e021c8c09891a12625041638887310209001600281b11b9209bc6e28d3b014906c67138005015a005c6054005800a37342bf8dc51aae47446e440a59b5634d2002c57f1b8a01840808dbf00fa0984078802b035e001412480a50e1e103c1e383ed07de0fa437b8dd11bb2374c3b984a103620c1416483570709103e2bf8dc5004a376c122c00d045a08bc6e48de31a6904160fa8244814b001412481011b7e06bc2bf8dc500c201f4082810304c2007c012800d014a0f1c061840f1bb217bc1e583c91ba2374c23685772c2517be00281011b7e06bc03e82610afe37140308249014a009400f800d078e030c2078dd91baa459c0738dc90b0708ac69a440f879a37540768e291b91092600f8025001a031430c80c307c63752002c1011b7e15fc6e2801f004a00346ee8005018a18640618dd507be0f841ee8dd11bb2374c2508d8f04910d5e2d3824f1b8d09261ab8f430e6900166ee81011b7e06bc2bf8dc500c201f413085830bde029488087a721fa001422a8249258e3742124c455020236fc0d7801f004a00342368dd91bae1acc39a92cb093212846ea8dd3081e11e2002c1011b7e01f413081af0afe371403085ef0dea1ea40028dd9049215b46ed42498d66098400695fd0b4e092409c40058bde00b48f38dd11b9615fc6e2857100c204046df807d04c206bc88086df21fa588409e8161000a34d22f7c10302020f6c1ec83d51bb237446e990a92c25160e6ee857f1b8a0184080801f004a0034397868b0d0e04e41248583078e0f6c1e78dd91baa416c28545838b4e15a46ee8dbf035e01f413086f5014a1ea438787210bde1acc6ec90b7027a06bc078801f004a0034061850d0a16126428781e30302370416d81de849304046df81af0afe3714030807d04c203c4016802b049e371c0fa82c90b0609246e585ad02c2374c69a86ef014a1c3c11581811b921264aba839e8e5f37740808dbf035e15fc6e28061020a040c01586630a7e093c6e381f50592160c12246ef805a007c012800d078e0f3c1cc840f1ba9160e03e826101e21cbc883870f0dde06041ec83d5093237448528dd28af715ec2c1866284c3095c01590f504c115fe01590f48af315e42bf42619b8a099c6e682611b8e00ac85a49238d7e195c2dd48ff879e0fc46e989231e3216b418188fe9c5b06ac71647fd879e0f641ea8dd51ba2374c04487fc9c3338646e44f5b879e09ac8804d798ed6373c28b861907fe374403183cb122e0c04af591b90c3618941a88dbd08aa11646ee85691bb24e948d58dc71b9a01fc0d482f31b721c740ef813d2c410ffe28b83ff1bb20f34235c7331bb50ffe188806b0a2e18641f88ddb06ee189c39983ff079e0e846ee930d08f235e42558dc3009611ac77195570aed11ae035846b2b720a7c3314f198c320fc46e9892307920fe277bc3ed001a09cc6f1801d1bb53bc6139911a9a17355c6e44919819e238e0a8806e86a74d5c1a74269879e09a212dc00d04ae097c12d4269834e017c30c85170c4237941fe425b9bc6372204fc727262501168a48dce801b375c4718dc506a6375400683cd1bb2072c6e681c91b7a0adc0df8dc1038a4a8412d8dd10792374c18883cf1bba186428b814723fe44cc3838ef10efe186c1ff83a1282a11e42f884f91dc500361a98dd50c32238c6e281a31a16011448c8dc1013e00346e681c70386072c6de92a11bb214547bf8dd708b61bc409682690e0e1dfc3cb87ab1022) (ReplayFast.packedGroup 6 0x746bb8dc100ca003410d809f1b92001c13981311baa030c6e983cb07de0c146ec835120ea204210dcddb0302371430d81ff045a37220ffc0052a5e37720d8c04d21e5060600296091bb904ae6ed80051bba3bdc6e481ff0302376c0028ddd1dee372409580ad25b243320c0cddb000a377477b8dc90b024332095c0051bba3bdc6e483ed1bb60074032800d020b030c13e90cc800b376c00e8065000a04142b4856d0ad637146e892e51b8e0da46ea8619079e18840958dc3009607dc01882ff06120c446e788ef1ba504ae6bd8ddb020a15a42b58dd106d237542b68dc525ca371c00e8d771b8200341b38dcf1bae145c47f83e522b635fa082c1051baa06046e883d91bb60dac6e7830106a21da439381b11b8a04ac073801d00ca00346ab8dc91a7636f415b8dcd04e20874061412b81ce376c032800d262608b46e38dc90eca09b409541b18362376c9d693ab1b0907fe1198dc2836306046e883d91bb604146ea836b1b9e0c041a890fd00c6174c00e8d771b820194002800d0b1206c402581f7006215043098dbd21be419487081a71b92371c6e68f951b6d06c62e98181036216220fac25f220106c66ed81051baa039c00e800d1b0a456c137812b88120a42082cdd7020a21bc0c08dd11bb6188430c83d900c600746bb8dc1122e1de43bf90fd06a20d54182845908ba374c6ec8dbd02560f9c12d86f6820b06046e885d3020a16220c0c18106ba06046ed83df1baa18846bb8dc107d6376428a81b10a52335a0d8c5d303020f7c31941819bb6007403280050302372411682331b8a370c6e5804b03ee00c418982a30af608820c0cddb003a096c6bb8dc100ca003407287651bc6456c6e382711b8a01fc0fa8d3b1b9a01846de81a906d20adc6ea821b0c321c8c7ad40a58796069c0a3845d014a002c46b40a5828e0292098c3e904e6378a095cdc10356069469e8dd8814b069c22e8352812f0f2c8cc40459aee37041e583ef1bb2145423540258a721592004c1ab25a1001e0768ef0800b00b40228dd1014a36fc0838109000a0f1c1ec83d707a20f2c6ee8dd91ba63754257839f072e16cc33186bb08161422002c0071bb2002404b8181014a36fc0228dd1000a36f413080f1002e007c012800d025637248b78dd5026237040d38e631a6a378c07283e721e6374c09e80810de104c600480071bb2007c0958dc9004a55d4961412b8362027e6ab8dc4801306040d88dc5008a37440028dbd04c2027c0ff8ddd0ae200246e682711a15027e0608181036237140038dd9008a37440028dbd01e2026430c8f951baa3724095827304da04c46ee8dc70e0a15c404f41ff830206c46e280051b7a0984078827f04f237346e381b3056e458a0d8c0451ba200146de8d75070a15a40028dbd00be15fc1378dc91f2a098413a8dc700fe09ec6e681b3220243f40228e6e830301146e880051dc904166ed8ecf03fe372204bc01f004a0034062861901860f846ea40078056001c6e290f71b9a001c6e283571b923e540028dbd036a011426880a51b7e0424015822121ea11ec71f4007800a36f400382b7012e3732003cd571b9201146e881051bba15c40d880051b7a06d4231826101e20ffc0039112812f025c6e08d571b9201146e881051bba15c40d884d1014a36fc0028dbd04c203c400f8025001a372c94982ef1b8e510c03f8181018a186406780c31baa34d410ec409274106060da846329da1bc204bcd571b9201146e881051bba15c40d880051b7a118c130800d0302025c004840e8303355c6e480451ba204146ee8571036200146de800d0dea06020d8c0451ba200146de80f104da09c46e38dcd056e1bbc8d64181808a37446ab8dc9000a36f40da846304c203c400691f10de104166ab8dc9000a36f40da80451ba2118c13080f1001a09cc12481050bde444a082c02b00fe02047ef8dc6814b041410e8ddd014a37140028dbd035a01f40228dd104c203c400f8025001a09cc12481810186378c07480ed1a6a37046ea81450796559436681b11bb1060610e8ddd000a36f40d6807d008a374402f8261078e0fa41f786f71ba637643b5830508c60d3a082cdc9000a36f40528dc503020adc6e6810504d106066e48105014a37140228dd10302373410f8d610b05087e6e48f95043d06060828f95014a37140028dbd008a37440c08d75101106060228dd1003e009400683c70796030c6ea80e70b0504167ca821d1bba02946e2800502ee566c6de81ad008a3744078802d001a030413f82791b9a371c15b82c9020a087c0c083d707a212646ec8dd3073e182caf9850c843b02946e28d0b043a01146e880a51b8a15c40028dbd04da371c6ba8e32843b01146e880a51b8a15c40028dbd001a087437ac3ff0bdf0adc207c2e71b9908760028dbd014a371410e82b704d2373210ec045043a37421ffc0451ba200146de80f1003e009400680c50c32030c6ea83e107ba37644038dd2814b02941c2c02b044108761ec821c843f01146e8821d800a36f403e81ad01e209846ba9112814b00140228177014a09f42bf40a5ab361af42c2865d021501160028dbd014a08746e282b71b9a011469a800d043e0b9a134c00d05cd087e1388d9a843b011469a802b043a3862022c0450ad202940028dbd005635dc6e081a704d2373415b8dc521ea0d7c10f4269808a)) (q (ReplayFast.packedGroup 6 0xbda464c8c91152241448e82d52275458e0e68dc4a29f0b549174d3f926e05340a38d3ea2630bdc898912aa29311cc84588a0a283130c59f415f8a4a057c0dd911aa27713340bf8421094f129cb125133a532467288dcf8703ca1492889c1cd2b2d441e2649426a1ff13245bf50f7aaa23422874c1d925ed3cd616a96249e2f0764aaf4e419c8257247444f119e2e3c443118f349e2f189c3108f169fcf3f847d686251fcd435e266968097732ee42ef8bbaa1a7104431d50cf89d248b2866c42d09ee4ae4344930a84cf099c4ed85c713d12f8e36181c31189099e2e585c513b1098e13382631eb11cb63968be303a6273a6e9d3c519c1372632d8476999b4c342594b4183864802558cab116812c16339866d1609047ea3b8ccc8233046408f80309263173c6e940eb81d6372225fc4bf1261029606b80a4922f035c48b50c98cee514a1c5c38b2d0539ee2608e7a857f19bc15f50c380fe590a7cacf9521b542fe2649212a16f08ac9674d4187a2350274ac3a31d29139620b84e492cb01944b250b3879646e2099c50f026542be0259066826302240984f698a7e3da2854c0c723c1429e0ac9618a0eb050caf7507388b257b227fc68909fd127e353849ea0c7171ca9650478d425092818c66929511fa633487e88f7f171c3df4c458b9e31127efc66524353e566af94e69f1b12fc9774f7f81ba3efa7afc0dd01210d4625783509ebb015486941ad835a58c27adc4af212d3d0e13c85b704a93bd60db86b31de90d7620485fb06ba50f278cc40b06720ef2396c1d503b2264a327c4c70642122432742d18e5a0b423a9c1d90ea53bf627b93a3282a48da77dc52f1a1616449fc85829def0b5470e4ef18e760aea772c4d91c4d3b3e3338e7d851251fa737d1112c49398e33e8f4a9c7f0b8c40a47ada15e4daa27dc4fb23d11a0e34193e30f5a4d4c719c27d275d38a61bb91a506e9389e0ec8dc48c33173430c4e1d8532385a70cc669247d37b6b1391b308993776197844a9bb7130c0bf86b49bb34adc3494dd78d160d7c95d4dd5863a50c26e9c4cb28b911c61af868b084a11c26e8c665279d373e3aa950c9b9b49e46b292369b9714bca6c4dc987c607fa6e3c7a90bd137167c693b69b87132cae24dc18a560dac0b64dbf82fe332a683cd0719fa177c6814d078bae176467c4d019a0234242ea8d068117022c6d24dbd8d1611da6d7c5c7145d36b68fb84b69b570ce42af404f871e593421a812500ae013c97d4da998b612344e04d9b8b8216ec13c86169b1f598c31d472d80fe1cb26c6c47701f2545a6c2c59929b535fe7838e93028a3622389c17f03a60b5486b87132c4935ee32c92749af30a247da4d0d825234323cfc37d0f3e16ba6bbc17f2c4935d63538a1c9ad71a9c14c87ea9ad313dc6b3c42d248935863f08d578f8a53626aad6471445351623e93489a7b14b432290c30b7934ee127865d2c1d34d6a1b86329a1711f413046b985b61ae2671c41f0ce23c6a32ac52f0cf61952627c427071e593422840e18a72093c01292fb03f20144070460d8d0e13cc30686be98170064015812484f709ec8e14989815a47b24bfc6a70fa9259607192fc91ff0f5c2898459069e59cc24848c5a3361b0a04ec7630dba0d3c04e806e91730f741cb489787a64ab244ac1bd253a07aa404c0a7016207aa403c7ef0c9615523fed24321ad1dce07d954e8ed3037439ac04f01211cc621a843320d91cbe2f987278d121b02391caab157d1c462e78a6e8e1f51dc671470d805e0934129827927291c161c791cc8e071c0c3828d6d044e3c12382c231044a35aa381cefd1ad208ac77d46f58056005c10846ef8d4e526a30cc3f50c51184e2f986c08b7358f476a84790b7117be2fb91b68b070c849c54343868611422c0c64b20c515060e991a282671504099912329dd15fe0e993108af701540258170826704cc2a0456386be1eb22a0c66d14f111ee1579252826711ec536860d0c1e19cc3358897112a53bc27791df06be11cc23881c723c610c482d813309cb078c294447b8cde29c2235ca9f15060fd452343c7a71e0f1c246848f189d1106b339668881f02241f392c087ff134c82343c7a71e0f1c64b43ed88160f121e3d38f091631621e1cead1cb60e160a08da686af06e4b0a42ff85fe274c4d7847d137d0d460e294d4862736a41898e1d029e3552189c1490286351217fc2ff29c6269217fc48927850b26818896485471094b24427f8ba6578213ad2190ac509a615e845b0fb9098620f83210996110212dc5a119a9093e1c785c081c3023c05680e12162093a124c4cd099231ba122c3bd219e0f0a10fc6a50cd2547a10dc3cd036e1ed20ffc27f258907d607d90dc830303540fa412b9172262417082e312fd041606b91e4813f1454272400d890612245d84005801a0014713400d9b9200346ed404584e645a2006c0051a6a08bc11a8dc521be370a002c00d00ca376c00e80051bba060410d80451b9209cc0ff85fb0185011610d80051bba376c00e8065001a01146ea83e30209011610d81810ad204ac6e880051bba376c00e8065001a0f2c04f827d01860fa40228dd30ef2087618288c48437376c05680e51b92086c6e282331eb9086e6ed80af015a007412241819bb600740c08dc5043602b40578244843704ac6e88ddb030237142b780051bba) (ReplayFast.packedGroup 6 0x18c6cb421d85860f3c10e8ec31d723afc0408e7f00c622f210ec3cf01ae017c0d3821d1f8e408c7cf92db0b5a371a10ec1a700be035c23a8fbd20223e7410e8d0688eb017c23a8edd1f4511d60d3805f01ae01fc6db8e2d2c6e43f43bf8e7f07fa40dc287850a8587035c80e8ecd1f5640b481c81a900be01fc1e586cf1cfd004e08081170026566a084c6270c423a9c0528fcc82030a2c1b3836b03ee012c1098065024e447c87084750202042483290df21ea4eac82880bd018209f431b90670aba0cec76082c3282e1614aa3868711ee21ac7f448f79bde14a2435cf111fce0bcc7d886211f6d0b0e18e855d06720cecaf094170b0a19ac343868316962b345ff8bfb18060a64aa892812a7a0b0a341c5a3179a2eac5de8dc31801042684293aa8027585c1b58013020238841b38e6d1ce211740fb813d20ca437c87a90e11c96394c12b827d1cca01fc73a81b307b2235c06a8e3d22d6396a009c68303ee0194145801d215e0cfc084804b06621574080836b21c24eac999868710d645ac009486b955e3ca2341c101051600741b3836b03ee012c03290af0aba0cc419c833b067e03c40849617027a01d4435906521ea43849d5868304ae09f499985691b7a18dc2de8e330d0e39cca3c8b9705e63a243118b6b17fe2eac47b8bbc9d133b247d3903d205203cc03f845d20020f5c1e8903f206a0c2c7ad4e739d3e3f447e28fd52b7611747d24e5f97da16845ff4e339d6e3eec80390171f36404c0d380d507b201fc22e86f09c17167c2d090f682030a2c00e81f700960194080428b86d60a2c7058e331d8d04060808ff89c670dac23a8ffa9c1738cc1b382b3051639cc0fb804b00ca43d405980ad1d1242bc047833f1d62382c72f911f02023b6a744d3ab0ad207dc87a825721c20f2c031916b08ea3a247628ebd1dbb020445e8e7e9c6707dc0258e3320ca43d406090671d830c2c19c95e1073139ce76084751fd939361e7862507f90a2e159836706d607dc145906521be43d4b0b90e1275609f409e8e4d1e6245ac7f64e4d8ad2017c73983cb1f423cdc22e835521fa3ea47268e571dba39aa7d4d66d1e5a45ac7f24f379e6e45ac7ff4fa187961c1c380876b1f4211741aa4e739ce640ec80a904108ba59b47d2c3d91dcd3e8602f8fd71f52406c76ec0d91db90a2e1b3836b1f4a035c0d3805f03ee419486f90f521c2095c13e8fcb1f4240ac7d4901b20860f2c03f82f30c4a0a2a7d0c0d7034e017c28b80a51f424034819807f05e60f3c877935e9f4b069c159836706d607dc739903b204e04fc079845d20ca437c87a8fa51fa6095c13e807f01aa1bc41ec90409ff30cfc8334fcb9ff23f2a7fec15901f243e409a4ff99fa602947eb447582c2585a0afc15f08e93fde29581bf0a453fc6224908c904b130429985d5104903ae361852501d6148a7f5c0bf072d03be0f180ee973b1a843538b9c9fd3413c6708cab08fa32127f0c47f2a4d30be26784c9185d3e5e332912e9e9f0fa4ae9410b886a042a78fd08b2a393bce04393b29d5b01f48a34e0788b606b2004c3c901ae00248ac4cd5a8e633526d3d04d20ae4fea406c04d06911dc613b96748df71334a1443c387861bec4bd847f12d91bee240848d16050f0e4b58ae5090e2bca1c2c46d06dd004e0098fb107860e148be91191e9e08c46d340138786020c1c29109056a45ec32d8013238e3f8455786cd8d8256ac36143c3870a396c70383c3056a0a7c8fc86cc87870e141e18fb101d20a3c8a2828c8787396c703807b1d5a032c37d81f920ca42ac85a82791ee602f412b8fe11ffa06cc15b83c30d9b065477943c3870a396c75680f303120f0c36683d507b63fda37dce0701960a0472d803b070a3ab47cb81951de647e40dc8109020e062424c83c30df61ba43b8808d07423fe407181eb24ca148c25784eb1fe2482c7f4917106ce18ec8d7855d1fd6198c4068f1f29093fe66d382371ff53fde7fc84af1fe13c7e3438aaf05d23f8237dce070dbe1bec8548da68df71bec07990fd0372038c0f58ff70a4604542578fe91fe20d9c7f5845d04a10f0e09e911707850e1672d8f1f070a065c7034385a232369c1c28f4f20ba037c1188fb0a0bb0e1415a829f0cb63c7c88c816b1cb63ab409f809323c6063c779920103864eec7f086c302550e16028808f01ba3c7c72d83851d5a48140c78ef2870b396c06d8da7006a0e14079905d015a02ac06280dd00de3c7c36d818f0dfa3bcc0c2802b21ea0b9c8f451eda13a06b28f4cf7323fe3f82683c07f04b24402680cd071a0137f603f807b1bf945766a0915d04a10f06208863b0782037c8f1478789960c843c38582a3cf116422d8eb4a3cb196c32f8586a3c70f049c883bca3c32a342e78a46a3bb53a454651d18b9e51c23cfc42302fe1e7a8e5c41524aa363c29151b78b9a1fca8d6d6490cba493a8d5c67509aa43128d1c5cb25d91c5e0ea8716a34305fc3a0471789161c5a8cdc17f1e69208e16a91d926751f6e79a8823267507f633381fc859b1d0c3cd82cd0ca61f6a8ccc1c50311087e210817f0d4e087c91f85130ff91d0616a87411e69461656285cf157545de2f89444a2df0ce48e94e2f891238ba8b4c66f0b361a4a8b3cc7f0b92303a8b2c233226d458e291852b09a2458a48ec3e9072d0ea634484ef0d8656b41d4490583a6))) (q (q (ReplayFast.packedGroup 6 0x2162011c54d10b20b244a082890a9a214400f80b9015201a4032829300460ac42734023817202a41498023059202dc034806700ca05b40e681eb088e243c3418d531d2208bc7524683817202a4149806b00ca1a0c2908374888f2164035806708e613bc2688dc5128d008e00f8023058a24d2011c43900d601941ba837307e20c74223840b231223c426680231282173429b933126e21a1c4878947083e1a849744447803e019c032886903de13140b6810d088e0b143c188e52705153603580650a9a0b2441688f1081a0dd2416c8511b2e133482687f90f0601ac03282f11baa0dca178c0b7015201ac033806505e205b2327c2af02d9153621c83a10a9a07bc434866910a2007c03380650c9e05b415882c5106224d4244882c90634d4c011482d90b24134401875510021ecc3fc81d92d0e569c97b93d509a20b4c4168d5f22ea24ba416c06b00d224fc9bd89388a9b10542a646d5a70a4f52327c851003e0b141d0843900d601a403380650a9a105443481ef02da043415883730046158418e93510c9e243c472847d04323c22327c48911324f7a2c6c5cf0c9d1536035806506e90bbe23f86d5099a329a164c2c5003d0b062a692e8803f01ac03283730d3e0b241608849003e20dc2c688390ce20c7419d8337107a20d4a0d883f05de357c68388451082167491d42ef85920b0434f8849003e20dc2c68839109a0bbc416458da37a47ac2c688af106a0c74ae7883e85830b045b5812110ee220c418487796d6048400f885911164d9c6db82d5116520c600f869f120204845b5401f8d3e007c43b47b18a5e37da160c1ef1c01007e16488590f6222a400f88311059007e43480b700d2019400f82c1107211fc9b58d6f0ff2200c3c18755099a061417a8933031e358c1158ede858301ac03382c126a213bc268884d26e24d8c40b8def107d22a63d8886908722dac086888308fe4dac3fc88918f06370a441c06500ce05cc42c806b1152220c23988b72ba9220e42c8883112222de16a88b69107134416981cd23be13a44648dc5110522a60e6885900d201949b38f6b1b4a08bc35ec2f70ea21fec3499131245e1af4aea84ef115135be23f92308f6312242878e031c161ec435e8d6e9c1b0b5417b4d6f90b201a403281ef1e0e35bc11591428f631224262806b00ce11cc5b584d1021a1ec2705ce030912143c42c82c9016e02a4034806700ca07b44168e851e0e35bc82682b710061d5411582fa9c07076442c4e0180ce01940b94dfd819e03448a14def8b2e365c42242ef90b202e405b82e105de36da045c2d501150b2609e80b70152079403380650591378615b93d49b8f11747ba4db780ce36dc754845d1fc5370e26689329b6f01ac03480671b6d36f61448fac9b6f586c75a4d9780d601942448375082a21a2314c3f10b8a17543144d79898625fa683c06b00d214fc30193f6995b4b5432e9244994f11fc9a34ca3844a321e1188d909833090475c4c0f82424992601c427066e11425d5c6671c191af63388673112114f629e942e8b17197c32d86610b164c7c35e4b6b80ca019c0b8453d8b76170413c92e083ef14f40fb85608daf0b547a586d722d11f3ea788a5f08fe293a2acd2ff0f9e544203cc0790ab1235e04293d080f301e40cb818f1bc10d4e46b800b06a52c1607d934a895712ac1f3956896033b9c09640098a2a002247ec5a31af123ee0bf912891ef3c5470081911dd923761ec8354917b11fc651486b8f8215d23e4cceb193a32ec73d8c368f270a2454f477d8cce19a463a46cf8ce22c121e3c59d1cbd0bfe1e382fe8d07117422d8fc884830904231845b20110906805845d2031004e9d58013009609022f6c43d11fd16962118bb2865710f4021832a88eb198c161c435086600c2145cb3317fe0b545cc4241a5f2419a009d61700264eaa10ec4cd0213133c6074013802642ba080ce0b1561004e1b3810103ee01948288dbd21ea09f412b80c1017a438486f90650ad20a2c00e804b0aba0ce419f8ec10b0a1a1c009847502120904310821d22d63d7c2d28fb31d5e0b0c7f145a580fe02047d142c38366017c06c91551c120e947f9424188ea40747668fab205a40e47ec81b300be01fc73f80d90d9d04261b38ec108ea15742c286870cd657849f1833b067215241b586371b7a15a418e81090d06481c46e850f0482134416185a51f9e3f0c4358e028b4b189c39987790f921694332847f15e2303c8b38c8716be133cb2d42c38a1e481c31082c30e661de43be87c90f5216942f6866508fe2bc4607916716be133c71f42c38a1e1e4c1618e828f2745ac47b42418a1e18dc09e852922d622f4120879311ef3ebc22e8e9a8f2711d406c87330ef21df43e487a90b4a17a423f8f9911fa23ec77a91e6848311d412087330ef21e4c3e485a508fe3fbcb148eb2848311d47e78e9d0482380a45ec4751179237623a86370a163fa445ec6270c423f3c74e8e1304833f3404082408d071a1c6de856908ea18dc90386830c4e18847e78fc31c2621ae7e68ea701020c140d988dc8d0732b46538c1918ae32ac58085c90cd2132c823868282130d9c760855d0b0a1a1c9f1833b06d618dc6de81cd02123fa447b80fb1b8111d61e583cf07924092161c05f08ba3c9c7878dfd2a29087610e8f391e663cac7898f2f1d0e0f3c0408e7f01b2) (ReplayFast.packedGroup 6 0x47e425b4e738cda39ca5f8c5a117e139ce3388e718b4232826b9c1231ae539be0e284b89cdb434c06f83869ccb54ac17b4e5b803a10449168ca72495394e69f84509b5336a423f84871361325607d818a8583133416043ef87de09cc06142c1883e0b024e8ce53192a121c4e84e53891e120c4de4e4b89de03aa6b9c11b0061234e6c788d31ae5391e295852509da234a47dc4c311f538fe243847f134d38f632e85869c670cbc08c4e31aa061392710c6a10d4633ba70ccf691c2f4194b2a4d8783b2361a709d3fb1c1750fca86442f885e150a701c0fb02490b3617195a309aa05fc166881a9c03452c6fed113102937dea1087e49bdf0e542dd4dd582520a641718dd51c2d37261719055222237243ee4de1825257626eac73921761d0c6e4c4d12c4a05dc9cc4dc382fe130c3f991110fc9084e33c87d5102a1ce440d84d105760af435b8213024e174c78f4db78c0a181c0614d9989a642e26cbc5051189363e27a88cc9b0f120c38243ff86fa0ffa414c1db28051f2e30988290d7d1b06b1a86c08b631edc3e585b09ae757940614d6f83a639f26b6d1d91ded358e464844c81d703ac35f4d5f82fe417a6adc0ad20f11b1e34386030d8d35460dd81389a9f02bc05f81e49a9b0b540ed932b1c39185605f86149a93037c0494d458ba6536200fc01f264d350e00f8ef291af007c46b4475803e11d2161c01f058503ae00f80ea9a7f007c7ae46cd803e1b3208cc01f0231341e00f91ca994f007c6c74731803e1cc2207c01f081d150e00f85429947007c99945ef803e17ba5d5c01f1b312dae00f90c0800f007c00341ff803e07fa4a3c01f2471251600f92329283007cad5493f803e55aa49cc01f2aad0cfe00f833e8ecb007c3b24937803e4b0a49ac01f254d24be00f8ea2921f007c908490b803e46fa480c01f238123c600f909091cb007c83640c3803e030a469c01f20b500c600f80309193007c82547e9803e41423d6c1d926891c1626987ac8d9713acb069531096d081e2f9838f0e0a4b54103865704ee184a2d9c78105321b2a2a7c5f322ea1afc32c8657096a4a4caee454b8be613ac41885b322ea1964aee92932c190b06160854b0a9e1fa245bcf3505aa064c17b48b392624f22454c17f0fb522660fc95dc9117196c32f829d0c2642d4aee4881a3c622040474883882248b4295838701ba45ec8f188818036425a25fc17f097e4924b12487785aa441a434c2d52b61217e0bf8e6e90b319cc7cb4829905209dc10388452c5520a68e688292bb915661be855890a3007c2f986332bbe22b449185bb2382213632b8612909300aca6748458cb255a425591d69083182c126483f86422eaa41ed111236d20e600f82c32bea00c22d9c4eb0cba195c25985b3106120de00f9182906b007c2758df101d620c627586be84c3160c9fc826090531514afc47038c064c0235ac4eb0a491a0e26186b486670ccc225464f81da456a09ac0f902690bc6718813483db0c0419340b98c86193478d40b78c9a3b62054c41f1c3101a63308dc880cf134c6ed4065843216649c940218b2a411200fc64f0042007c05b80a900ce01941788069056207946a4406985e2008405b806500d2360405c81ed1b4101a60348021016e08ac41481eda3de07b2034c2f10c9e008405b806926823d048f780b91ecd0bc601080b701520794327801f00ce019434182b11a7e0bc2341c1ed0c9e01a403380650e063a340a881471a9e08946a841ed83da49549ae41ed8c9e008442c80b7015201a4032886903da076c41882f10d064d3c381483190b2193c43481db016e008405481ed00ce01946b98d4926821a0c1138f00905b35b474181491e2520a63278069105205247a482271ecd20a603480671d16089c74846bda6ea1a62341c2b1003d193e01088288a9b0f2c1a744478cc21142178c06700ca24dc6a681431a850b268108f850ade403a05cc06900ca328a011c6a52b6d008600f802301720084158925910bd008601080b88483090475d416589061eb205cc165017202a4149806900ca139a0f7c31d24f10596011885f02420bc2035c2e11a89008e428854d004607bc16480b901520a4c032806b10b2007c22382fd0ea21fec1ba806702ca05b48cb84732b16242a0b2c06900ca05944404447803e019c03281cd0c9d0b26011885108fe4134401875503de15349ae885900d2019c7b3937d1d4107be011854d10a2007c42c806700ca13340f7886905920734179816d021a0ac4223847f113224ca223c44711a601ac033847326a213449b893630ac23392164c851004621642a681ef10d201ac03382c908fe1a0c35e82f70e9a415422393fb0fba188c268847312151a0e42c82e1088f216403580670512234c4a284ef08e50b2642c801f0ce604f4035806900ce01949ea82df059205942238e471f12364474b8113021e37f403786db0dfa4de40968f8f05de1484ae0444780ce019415b822b1ab50b2603480671e120adc74341ef90b201a4033850f091207640f78f091bc23a1a011c54d10a2007c01182c50591026604c806e859302dc05482c90d0607340f58447121e02e4054806b00d2019c14982191d223d9422e8f668d070b2442c801f017202a4035806900ce019414982191e0a3a447b28d8703b2075c0b6813d05623d9c79e845d255e00da164c9410512)) (q (ReplayFast.packedGroup 6 0x2fc2548cb1309122bb24a1d6010b3630f2433ca91148110c63478b970426527433284311ce22ed44a18c53191a301c78987d510ce206c35b859b1771314e218868f04262ed44a18b97293a19942068c071e261f5440d86b70b362ee48838a7c97732f842448bb88863084c2188c53191a301c73682132c023e24402859b15222b6a646cf5f19b61eba629c21307e210346038e6d180e2e5cb008c531f120764a514431972e084ca4e8ce91c4210c46464e21972e10342d08c07285e388266dc0511e1d2ed666d84891769357e2108d5e9ce316843478ecc987b2a447958c3c9cdb527434a87f9172e1994a4887d49cb7168475a4e53867a0cbc49c4e3d8d160d7c2128d8d24a5369e2c494151b4d3886b00949b0ce62c92705cb1b09122bd26d7c1cb038e11ca6d3c4b30cb238f2646d49b17e21612433c6650fe64154347866d2c02250c433943f0d6d304e26484cf15ad2e7e26684cf182517f62668b9e86b313344b5425b899a13245744213842617f4adf83591d4e105492a825b0bf2436c8e3863684b7495412d918e86b30074206833722e60f1488c837106b242942139261024624e40478577289917f610985fd27e2301c450c415231e451485e92548bfb084c347835d0bfa084a218d0d7100a10c22fec5a11f6110c62668e5286bb133426790a28427084c9f8801d1f2a17f4a48843106ba56fc5cb88a1082a463c8a290eb1b5e0a32450c6cf0d1e24eca4d45fd8426228400e8f9508620d749f895bf1b4e174c2fe8c8d0186463c6d7c0e91f0e391c2864da784264be47d19352914310c49a9820d27e256fc05e90eb21ea463c45085d3191b1f3cb00878b27023e24a5184d91555228629b8589114218da5f8c8050c9e5802402d04d10061d547058da68c9f27fc2e38a02842700747ca82128b0b36bca348bea84d301540184213842639d47108bf11f8e3eb41348f3d285d09a614c866d0cca1f543f988052c02370c39c881b1b92134413484711919096e2c290bd02422622109c64f003a3e548c7825b17e238847e38fad0532084ca178fb7081a3f2431b85a109123e92109c66d0cca526c1098e7c8c9f43ac736864f21d655d47e28e831c4210543328fcb1cb639cc738942f24453f163278bf12456396c268942f1009193e875864f1cdb473c86d464f84b619b471090eb2aea193c00e8633228a174c6f18e6d295a39f2736c78b17e31684558464f803a1034318864f285e3f1212dcbf104b63a0c0ec84891f9a500c7364fcd8b422e2a7e5c01d06be52b40728de322b617f42c44fc98b4229ea7e3c5a1142d1fa6a5d87e89f8b16241af8e7d29353ef62d08ad89f7713446e24585a4ca105492a85231fee1134929917920b2196432e85849f6f53945284fb3899a133c56845638d16158a7d8cf3d1cb6319e26484cd18cd3ebe26684c3099e394c584927b15b13eb62d089fe9e7b103419b917324f63cf2779d3a71de539b62d08b249c4316847104e538b422baa300d4490c02434c20890bd051a512cad48e6c9867133c6194b8d8d4e1a8c5c64afd8ce219cc57e4cb38236394a548c5c91521130626084c719653cae33286951e561fe2418c65710613eae21588e49847133c2618c229f5313ac7d44dbf9b7e2e6a7d4cb410d852b5626784c315a93e9e2618c1e9f4b174c5478a1705c61e2a2c5c2e1250110c69a9820d25f2016400e85370d16162c331843117553e8e31a90df0c660d942c4458b803a162c1b089389f4303e46c94ccd8d4e1a8c50c48318cba13ac66688309f3f42d47ced5e1235e3e6e30483969f33166c63c4f8f9bc638a27adc59b1eb62a4a7c4d4710b9228ba7c2c6a70d462d1a7b2c5a30b362fd27afc33907893d762e68a409eb717145484d058d421a8c68245358a6a31b424789ac9e970ce42058f1923a63cf6852836c99ff166c67f4f398b46166c66b848918f10a4605e80ab05213cde2d1859b15253cce14788c09e63168c2cd8c79098a335a797c5a3209d149e6a785269ca7566400e855f0cba195c7294f2bad0e51c260ac48908fe3052794c59b1e0b3c145164f27803a3c7e19f89470abd3c6e78d941299b7166c66d4c538cca3c7ca4892a918a53c7e91e960110024fbca514f1b9dc618ca634c01d0ace564419f4c53a8da526a5e2cc69178a120c6294c69891211fc2cd8c9298a7166c6344bc58b36314a5dac59b18f92d6e5ab848316b500360068bc508fe2ed2789d4a30912529a788c33923a610343d793f1041e0f14787c08f2212552a782c1d303b2273277ac0af017e07aa773d4491dce0f0271fce3f2cc23142779d2f5240e0dda776c41f28c13b9e2e993069c67499471992789dbb49949cc963f240a47e40b94edb8b920df40bf94d29ccb1d547324ed98b362a1a75fc5a11d7e123c75a4ecd8b3631c2764c59b17d13b1e017801b04213b162678c0899d316846744ec38b423aec75a8c2926693afe2cd89d69d77166c64d4cd599aa32c275bd39907ce3aca674c59b19d1237e347859311bd3ad62cd8cce8883166c2204eb3884e59322fdc0ab299516162fd85849d4f16846144ea38892198a74fc5f10c653a7621386629d3735cc2284e918c663a26204841901853a16ae1881a991b16846464e838b4231da73ece7d0b4239fea7a8c669cfb1684a1d4e7ba31a0dc273ac5a1151d10ce21984350732) (q (ReplayFast.packedGroup 6 0x13342618ae6971b130c5844b45884e13ac5f1960c965f130c5ea4b178986284a4d6c4c316e5250e42c8b1086870a746b98343127124b629582fe92530b8c70e49279c6a2ec245ec0b71f6630342fe9523173d21be71a89f68b4b16945d847c989d64a7cad44799899a29422f1d5611f2e19c43399495091e25b219ec33d065e35cc6b14563816e3e5c338867313f114d633287ef1f2e1eec32286710ce6155457d44db86be1a2c2128d8d24b5135e5c78593170d0d6ea7b94f884cf133c61d4213869611920aac563295e52ca05bc5a3042602dc66a82130a6a02de339835b016e084c332815509b60484607927f198a308c61a87d50ff21a544138bc482ab0d6c93e8c730cca135c13386a304260d6c0aa84c90faa1fe43398f390d290d6e1ad821319aa0d6c1098535928639fc29a435b8f3202dc413879908aa084c05b801d0d1e33ac1ad963319d6084c26b8f991eca13342f1435b970a2d141ad94d706ea0574ada45e38cca099c35187d50ff21abc3aa87f30e6e415405b813d042633fc17090472a1a4fec0eb81cf045a0a0c2ef85e321b20ae4437829b0de11e6605b8535042600743478665124e397cb1986a319d604846078ea724fe113461186590fe61e643e484d101d614940e6904718d11f2610985a10f9114d6109930f0426199426b927d19d622f47cc82670d2a1334351912c82ab166c66b40b782aa49f405b42678426166c67b40b784264c3c0aa84d70a6a099c7cc84cd091a0444b0280b70d29099e133815509ae084c9f889291cfe37ca494c213043a4c3c682949a8a6b055426b821313d226b472d86a3099a40c473f89bc84cf055426b821304ce2c5c5788b2f12f21a8c0888ed289af084c7ad93f128f1099e33982130a6a2e341338f991cb64134088949b016f02dc3fc42678ce6084c29a8b8d02aa4fc4133904d1e56526c3fc8c7f0c9a1e0c49642678ce6084c79589e882ab084c66a8267124e1a8c339868f2c66055475d89290992123c8358e5f293620044018e3d0b4217243d9875509ae3ad275dc21304ce249c34796330cca38f475a90530ff25a1c75d8e7d881639f275dc5a1186d3ad62d08c9c9617130c5854dcd97da164c5fa452789d247f46e6852707313a9e61a8e6588160cdc93d8e6506d9376e21184dd1bb51c26016839882ab084c987868f1cbe2fc40aa848d04cf16844ed4155899a249c351821329361a5413388010222074c3848155046e450a741caf1091a25e2675c5a3042631cc6758e7f27e24c3c682821d28f2526c533847f14ad33ae2d182130b422a2a639c5a318e633ac73fd4b30ac609f613e81f721e933ae1099309209e31cc9f882131e562a62639c5a309b72e341098cd50ce6249c3518c7309b6526a639c92909122fc62d08c729253168466849278426168467544db84262a2226bc927125233445f881d92b4e0bdc17e84db09ae0b7414391549cfb0cdc93f8377221e14aa73ac4cf1f4d399685283bc9cb7166c4f14d059a0a32346624df39fc2315c24689bc991b1a1c41a4ae9991a1224247896a89ff37cc27f8ae89be712242418ae498cf2c5c2448af0980b133426784c318092e361098c071e622e349f8859d18cd2d162038b451709303626684cf181937762678ad899ab16845904c7995f6121c4b94c6d8b42277a634c5a119e52f162d08bc497e34da46684bc599a2120c64e4b8d899a132463648bd8b3622f463c4b85a3be48948914b45882e0d7c8ef84ef2246461c23949df98e611fc64e49438b362ca246fc9df12e60b844c74109899a3b142ce810890cf413c2ce8cb28e4f0cdc1e246cd8b12161c1b29512823311346ee81188c03501c66a45018a02464a27fc47f15f112ee1b480130b11127624e8b448863164c4db4213842610c425d8601128613fa300c01d082a48742919255296238a427a80e3221e2514061844d0c6e196413886cc89ff12ec1098e5b0c023afc241882709fd180610984bb17e23a9ca178b85293619cc7d644ff91be3aea25dc431097613fca5884150426399471444bb8c02084c220868f058e07a47948f20886b10d427e81830975180621886012d12301c1098727015a02ac20c80752cbe03a417388670d121b0c1ba846d18d205b2393c21308621804b448c070e4e219e57e8bc50b362e34433949a848737ccb1c82431da131a608e811718d208347934727803a1c9c8da863b0c6a461c8d391488e4f57344a287269ce7336ca4d4e6d899a3b12710cafd293513fe20a801d09de13fc89191df1f0e07fc2944cdb8c8e19cc337949f19b62b6a5c2c6a70d462e145c64cb3a87639fa300c213086232cc300942f176a0d7420a8665170638847d64e65803a18ec8a290eb1bc5388635382d51cca1aba659c2131cb639c42648cb3285e2e0c353949b0c8e19cc337949f1f7a336ea308b1c9967457c14082131cb639c45c18bb5196650143274cb3976a2e0c72d866502f92bf63378afc991b25c42468ae898a7197c14e829f187b0cfc2af4b838b42166c5c14431842610c4402c4150c7655dca1a435d8d1e0d72218c431128620141098ce897e310348de833722e60f145dcd61328f920162188213100a3cf44a18ebf285e1a844138ec2976b16847644805886220144a1d5cb067619742b38cb308a12016109949d0b423b24402840d1d4e250a402c8051f5e) (ReplayFast.packedGroup 6 0x2d322accc0f1cea02dca178f968a4f0d04106820f003d123e01188870046048407580b7091e136e53d9405142d123e33986930ff21a8c33285c70a62418424788588937130c658448f863a49842288b71083a35aa1e1c673016e1a4c3ff86d30d46216410e8c05078622f2246d3f106723c642058bb907d90f0e2758c8d0a4618a417643bd881623e492a8e131fee07340f18c77128a4ff2197c4eb18bd068693284c314dd03ae33981a101d60cbc35180b70d261fe472d8ea6865f008c05b8c0f02420cbc22983410cca1a4c3fc8ec31af25a1c5d040eb804603ac1bfc415231e451487595852aea378c14690bd1c52139472386c92a0506861bf8bc703422edc05b867308fe1a443fc86a31c650dfe2e381a10d4619cc05b869324761fe45118927112210fc7cb4359aa1616920d0c0230242114c6078673063a1a8c05b923b165e0682197ce4d10ba0d048d68ceb1f5611420d0c5851f2d03ae07581a1001a0cbc86b86731c950cbe86b8673016e0c5e34986a31f2e1ffc3e380b71c9a4fc46d59445145a14b46a241a181d605ee443802281d71a8c3398023016e199434987f901d6435ca3487d481d71a4c3fc879b0d460484607927f17a603ac2e38f9681d72e945ef8bc722162f52011ceb701d6008c4bb8487091a2bfc57791bd23d638f456e88af063a2c9ca0d8b1e804703ac75b80b70ce605ec4c986930fee200c82a87550342008c4d58489139e133419789ed25ee4fec9db950d1ba20734268861f062d0cbe4218d62862f14a420a89e880470684075817b0ce602dc34987f90f721fec33291bd004622bc4ec41a18ce603ac05b817b0d261fe43dc87fb1d6e19944dd8c550906273c732802324fa2762011c99f0b9e267c6348023100e07bc4e2417b81d63adc05b848d091e05ec0d08bbb18d6074c91782d305c2477c64141a182f63adc24780eb03420c5c8f5831d243a19cc05b869310061d548de8e3d115e312467d941b18e633ba18bc673016e1a4c40187550e5a4bdc8de8cdf185a3bf42678cb5294621620d0c0eb237a38f48f58ba917e622bc18e941b17d505ee75b848701d602dc5e58ecd16d103ae75b80b70d1e0c5c075817b07862ba4197897306b20dfc574868f078617142e48e83034225a21bfc82f1ba2358c4be432f81d60c5c75b817b12d62ba434783c3105e02dc6b1906312f905ee93e831701d602dc4b9832f02f619bc336897512fa48744b884c909b60c740fe432f862e03ac4b980b712da19c40bdc5c70d4648ec7cb831d09860ef2075c3171d6e02dc347848d01d60f0c55e8ae903a605ec2e385c50b922bac7418ad10343433c7a5417b911a1a8c0bd8ae71ac613a42168af5288e126c576417b8cca37448a594c315e903ae93e8eb7091e121c18b80b7065e03ac42391eb063a487433291bd1c7a5274349923b0ff25a1c56c40eb891e121c57c81d301d6133c2618ad324f62bda075cc790b8e223c44986a30cca14d47cb87d51016452c18e86470cd61b3c3a787190f4249e422980eb05fa2bdc08684d104ba1a0c252837f034205ec904432f957e2b0c56291eb243a46f471e831d065e2aec72f85270ab22b0224dd12b0fee41543fc87cd0bbe50e4a2f82eb06f2126c8fe8c64908f2c4457c85c71c7a47ac9828b12862f3adc18b884712b219cc05b869310061d543fb873720aa1fe435186652bee254cb438e350b8a25744af4959908e253a4abc0b712ab19cc3518f96908f02dc75b8317108e2554a8c848d016e19cc34988030eaa0ea46398a5a92ab3b344c048479d6e123451183179d6e211c4ab88af067619cc05b86930ff219944aa96870906254418b895892af211c05b86730d261fe4351866512b65a1c2e3895110b249ec4ab4847a4fa211a4a1c4c31915211e33986a3016e199434987f90f72211c4a191eb063a4bfc8f591bd065e50bc2938e750fa9250e75b80b71da23b342438a10908f3adc247848714be1a8c05b91bd285e211c6148942908f19cc423923a9da33adc2438673016e1a4c3fc87b9144a47ac18e92ff14553b3633986930fee1cdc14c82d5057a051c9174ec9a9ba0bd22a1d3e10a853b162668a229d875a1c59c495d929a254499d841112ba384c36489629d7f0cd449c4ebb9c6a4fac51b4eb7816e1a3c1638ffe9d4f38d45114de59bca3cd273fcdb91e49397eaa68ace99f727846398cfa98ff3e147cb4c49933e31fc6244e5b8b8a28c2726c5c91441392eb3d8a309c67161471a4adf8b922b7a4b7c5c913e90ef693c896e862f102c22583bd062e148a6f2c18f280536e6a0693c717bd0d0e33083429ac71a247254d0581b2393236bc66f0dad16063218580813f0f3404f4b5781ae2d5a61ac65b186933fe46d8e3299ef070c0c444f189e2233a186c30d1fe11df6332877c99d710a4a79417980fa05e2403c667100d1ff635387fc91df0f244774cd580be379232ac6670ca916063548580998b03546dc41058356041204fc1ab013d31161eb8f5296af0f2c8dd47bf89961efa4c1c4cb188926064c0847f091a260a4c0c981090e2d5a63fcadd18e7074c97b4c69899e267a61dceb3073202fc9268eb6986b19847d4960c98470c3c02b8348917b22f410e433d867a112a5f1c4cf15c52ec617e8bb105e92f162678bae9763074c0954b7989862de24abc4c312ad2e3e2618f9695cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213c42989fd03b2569cac382fd05ee0f340db80d90506455218bc0eb0d4602dc18b864f091e558218bc3170545111ea438f96854703ac60982a30d4603ac2c2858b088e172407586650fe21b4c27f80b71f2e37443378e0b15221f5ca598c670ba618ac30c82891585162e05b80eb0d4625bcab0458582f60a8e0758c130545136e66d9216888f2b442448ad68877111c15a42a381d60a8c35180b72ac210ec247cb9313f910ee05b80eb0d460a8c7cb8023104e19c407589f88787516457542a38b8e172456c40eb804603ac26d843b054603ac01183c30b16123c3968673016e1a4c40187550ff21e0c3a18a550b0a286416a8f3505ee05dc0bf818f291a24cc8178a64891f008c247858b878610ec075858b0ce651e433280b70d261fec3f78dd1016e1a4c401875515321f9c54e84eb1d920a2416992691bb1162e21d802301d60f0c33980b70d26200c3aa87f720aa0dfc1de8a9d082a384a2c2c66512fe2862247c43b065e0dfa21dc0eb08760f0e0758a2e854703ac24782a30046161426d83c28b0b19cc05b869310061d543fb90550ff21d0ca178a891432104416a8f351c260bdc0bf8a9d039a56a453944db899a130c52a8c0f14e5123e15180eb087702dc53f8a1903b2453a1e1c673016e33347cb42a381d62fac2c282a30ce6008c05b85591776133463f43178ab2008a151c0eb175219cc05b82a31776132c19086930ff21fec3dc8806854703ac5d48673004602dc6078bd7099e3e5a0d0c33b26e503ae0758317078610ec0d082a3091e136c33980b70d261fdc82a87f90d4638d44448d63291e4fec9f8910289b719cc05b86930fee415452b94bf0b16296a247c0eb034210ec15183c30ce60c5c05b869310061d543fc86a30c52123c2e28e34891f286c2d48a8088770f0c33980b70d261fe43518a891c6a123c0758023062e0f0c41380b70b1610ea247c02301d60c5c1e18827151219cc05b86930ff21a8c71a848f09b5162e4318d62887719cc34988030eaa1fdc82a87f90e8610ec26dc6a3277e216221dc5ab1e6a064c2c543c38ce60c5c05b869310061d543fb90550ff21d0c0d080eb0d46008c26d82a3065e18a421d89f1245e07645428a15078638d221dc6730d261fdc39b86890fae10ec50a933b14f910ee339869310021ecc21d4629949e283c2d4c1d91c19162e17b92f710e5136e18b81a101d61a8c3398023016e0cbc413848f1f2e171c7db8bc109b5123e33986930ff21d0cb4282d51e6a064c91743c38786412221dc48903b21b54ad343c38b524fea18bc0eb0046209c18b8e5b07850c5e05b8673004603ac0d08827065e435c18b802301d6209c2c283c38d4619cc05b8ec51f2d0cbe9258411219e48b40f18881070d068607581a1065e0f0c323432f834203ac01188270ce602dc33283bd065e1a4c3fc843b0ce602dc34988030eaa1fdc82a86a310b252449fd950d0ba60a0431a443b899a1a0a197c02301d6209c2fe832e8787008c41383a911790ef627783bd082a233a1dec68909de23120d0c0eb0d46008c05b81a1104e1b22197ce4d12ad068607586a30ce6008c05b81a1209a200440187b30eaa209c603921729460764ad392f726221344a4882d325cd06863518673016e39345d1921681d7008c24783c30c5212342478673016e03ac23f8a610d46171c91d843b1f2d03ae075848f016e008c1e18629034219cc34988030eaa1fdc82a86a31f6e3e5c2c583bd0816130c19785228b1702dc07586730d46123c01183c30c5206847db8f97105e008c33980eb016e1a4c3fc87cd091e0f0c31481a11f6e14c477387f720aa296c2c58a56905f102c9358523039a13ac91782d52cfd1e6652d847f14d50ef63398c77077a0b8494089de834318a43518673016e04849328453063a48ec0d0885911062a22396c12124a118a63e78559824249fa1e1c48f0046156444383c30b92529c23f8a388787008c3148559110e0dfc1e14629891e02dc35186290d933c4c60388588c5305ec2acc673016e1a4c3fc80230cca50bc2ac86290d075a1c51b46298d4638d22acc6a3016e0484a3785588b572d7ca5f8b628b4b31dc23f8ca0891f16942d5848d0c521a0c35685a5091e0f0a341c48f0ce603ac05b86930ff21e0c3a1862912aa1714a508a671266379450d46478ce602dc35194791f2d18a62d2837f004516ae05b85ab1512255426680b701d6123c2d58a8912aa19cc34988030eaa1fe43a188b7141d16ae2d2848f0ce602dc34987f90f9a16ac35686290f3214c47734629891e16ac3568673016e1a4c3fc86a31d7516ae247867301d602dc34987f90f061d0c35188590b8e3edc5308a171bca24ca2d2c48f0ce603ac05b86930ff21d0c2d586470c5219cc34987f90d463e5cb3d86830b4a0764a0196891435169652f8a15083e1692341ca0f280a293a323c673016e1a4c3fc87430d46136c2e388590c535a1430fcf350326500a2d2c6730cca16922d5c48f01d61a8c33980b7180e3e5c33980b70d261fe433285c9294e28e4506841f0b4b24ac2d58d6a8ac74a4c362448f81d61a8c3398023016e04842478c0f08a60c7491d85a50682220c54481a10ac5169605b812108a6303c30f85a50b9228322d2c6730d261fe435185a51f2d187e33986930fee1cdc14c82d528060af40e681271b81169633296870986) (ReplayFast.packedGroup 6 0x28323e5c5f30f9520a65088b39142e29ec41489fe957b008c50b86a7293619ac3378673157a2c725afca111672172c51781db17652af63018abc9167301c4178e730d4e285c32186a716a2167432186a7141a22cc5074b5196a22df45af84d70b192ee62e58ba91767286ca018a04975719bc3398b1d0c8619bc33993ed16512ea60ec8a2e942328444af4b69954e526a59cca310b9628aa568cb8916a6173c56849ed9baa29a2482c75512092546356895116d124f68c296411686173c59c487593da21d449e4ba5943a25846a68a68974327745918b891a9a327a5c9c5f1170314fca554b75847e05dc69d49518b9e47445928951141a3b344fa4b69a936173c8e88b250afe25425a7d4232be129fe3be802323ba52e46768c3918ea339c5918cf514fe177c265867d1bd12cf63888c1e964f2f442e78b252a1a27d2592c5cf14412c6e0ea89968e4f10343934af7aabe54143a785d30e864d94af04ae795462b9c3338a8c95d30b6c1708ab495cf25243f48b9d152a1f5440d92c9153d2b7e9b182eb09a2174c65682ed0bb2087256cc4d10ba632b2222c321088a160a569cf970b962a824c5c6fb13152b464c38b4b0a822d4a55fcfb9087a394255ec53f0b7a41942c34aab929204ac2438722954f27441ad859d0bc52a76439872305de2522544ce3f0b3a37ca53fcbef16460b8467a45798a7e41942bc85bc94e7130c5398bdd16f20b545874a7394e60b84171914094e743c45604a6597322ccc4f78c85097e332251fc9dd18ea32f45c495b317dd1fa654f85cb1519090e3f482431a9526ee5d582b48f631fc43d889ba947b17c476a957d0c6928be2e58a809433105c295488f9fee0794295433d82460cf2446c88f111928462e5895a868f0d1c75f4a039b922ce218ac31505c60b8459c4315954e0b6c55d40bb862a02eca6649f19ffe3c940a38eb0937707f467c456d8ada15ac7be470d925626ec678438d8a8a1c341c649ed97022f9c16a8b1a8c2f02b4057861690e3151447a47238e4621c24f4c6790d6e3bc440e47238e460b8c5558b3c93b329442e78a3686370e5418d49cf98de32141fa8c10938b32142eb8c889377172c2e78c4a93571334439499f899a130c631417b899a05ea439c8732a860b6c1708aa89327195c47a498b9902311c7768ca893031a844b7c6a7143d0b365e885cf141a27d451e82cd147525762e082790b75219e27f886710b125667aa8e0f20060ecc2a98a3e92af047c2818ef91cd2065470849559a4a526a4a2c6670cd2269a0eac1d503a62f92495c5cd0b9630e219ec8c90679249e0a38ea8924b274c0ec899691f32d4c5708c250e262eb22abc6670aad23d6aac85ba919f4d5495e8cf8917b156c9478321187d22de30486c4915f0e547594893a27632da260c4c118e9224635286a716ed223e2e5895b142e2944537871714f522364af8a1b14ae2a0438b8a7491131a943538b7291031a943538b7490df340c70a8cf090c744f465f485d91ea240c492847d1221213e1ca9622871b0e342e04847917211e41b6484387ea49ca417c82f0b9a172c51f482f9516173c522470f905e33d208fd4770e1e047c2698cae905f32f45c48dc3164520666179216900f01e469b47e99c82052c0a28e24885f14fc9f0842f00611f460799386848757246ae407980f2089c12142b79aba0adc6ca47cda7363b5236accbd09ba327a364d11d15451a5e7ba81491d2515be34b856d0ade3fba34bcf6f0ad63dea341c5470421193e9cd864684f309e412646478b7a16fc04488368c5318a49a18d8104563d22314cf67190e3d0230cc68d1945172606490ec8b5f2bf490b45ab805a006c092458b806a00cc00244f1819e077a272c65d0cb21fa2260cb89164644ec65e44bd9ac21862247c41524aa3fdc8f744478982308425e8c2a870f133c51b4133a49610440998ff710310cbe1978bb686ff262c2438bc286fb305c23f8c08865f11fc5e34317899e130c51d42a3899e130c5d04185899e2d3a0bdc4c3176504ce2088387245903ae0bf8cba81b305fc5ea4023804603ac501402385460cbc09980eb01b2008c18b817b0672102c1f684f115ce13a481784e5011e005c0c2432f826603ac0bd8fb28267036418b813307520a8c075832f0d4602dc9f8949d088d04ce075832f0b16036418b86a3016e19943f88f971ba21f44504866b0c8a448c41a85d3026616bc1be89f4865f036418b817b01d60cbc7d990cf15cd0cbe01180d9062e03ac05b83bd065e25bc2474317854603640bd80eb062e12347d943178d4603ac05b837f290e0c5a1bfc02306fe03620bdc17b0545162e2e28ade854702dc01180eb01b20a8c2c585ab075218a435686a30b9244aa314c4cd15e916ae01180eb01b20a8c2c586ad0d4602dc2d586cf0d26172643787f88b572b9c7d985a989d64f6a2c5cc0f024249fc56a4413a242023c209852a8b0b133c55d42a381b203ac05b82a307521614592864f1ba1161606c83a901d602dc2e3848f9ba22822151c2a30d4603ac2478afb15d6193c818448f8d4603ac05b85c7062f3e5c33889f88547008c0908453063a209c35180eb016e193c29a41b789862c1a06cc0d901d6008c151855904b5036615180eb00460c5c396848f01d602dc01182a3062e1cb41d086a30d2e558440088030b8a1ecc3aa89f713e6)) (q (ReplayFast.packedGroup 6 0x42aa447d2772c2626ec45c836f2bd2223a45cc40b117126ee19c8f9f116d1aee00c802b03f210dc4ee85c10b7a198cb0986bb13760fb42058e7a9377141c2914451858e0ad44e3865d0cae14e42a384510dea26ea4e3c2c7056a271c92c821100b2114a4e3c2c7056a006401581f9082627724cbd1df205e070c899489d913a30822c3c1cd24d512fea0f84be87ff0ffc4cb427b8d0e532413d85868e1b1a8c4b0870d14662f043338317171926164e88b7a92f71a943538984919f4ef42e393ca90df323c09489c6901747743f7886f0f76233c546421f912209243f786af043e202a488ccbd193e13042698cd2920722443f886af0f7a1d244bd40a99222240c42e80a8861f0c3c2b242c18efa1fa43f887bd13de29645468b1b19fa32ac5998fe9251e19ec14c82c096374af454a49ef97222e2495e8b988f431df43f487ef0f0a2964541928d14d1087e3c287a10e9227bc58d821f17762e9210fcb1b174a087c0bf8f3516312e96647928d196d2c6e62c8c632ba231ba4f7cb6116da4a345bf4655912233f46558b99190a33c459989af083e19524bdc9af12f653f45f7497b92f630424d7cb9905162ccc6bb8cc892f74af44bd44c197de3024260497b97122c8c8cd8cbc882749fc19b841307d90d1632f8939068a15923fecd2904922fcc5a58b1b17b630843fe489d85fe25ec5d281d3113916ce3f4877d1122267c4d78b8d132e2b345fb8b4b177e542c61089ef0cfa14bc2d94c29906a13ac35a8659223606e425a4c21932e04445df44bf940e287452c8a3312c229dc16a84be976f54a47144b658cd22eda45dd65d1175262eb268399296e02fc92684b48ee3195c32c877116c91ec633387b0888b192c22249838d46262c523898314b11afe2f986bf0c25307e5a181d916f5305e5c88b6d16a62e245cc8b7f1df62d82609cca518f631046858cd898232e44661919b1655217e4488c3917de2e246788b23197a302442f91b698132e2416a8b2293d73bd44f54b3f8d4a1a9c59f4bf597fe2fbc5fb8bad179e2f9477d8bbe94cb329463d847d19b128fe2e085bb0c1642aa4f2cc3b262e3aca365c6cb146523e605580af1b2d111635286a70c9a22245a6844516b120fe417889129fe29943be89af107e296447c880b28ca0c849f449dd8c8e3e6c2e049af993e277451f848118e920fe4d089e5107e26ba5f9c89117192e965798c5916c23534637465585321d2432a49ef979e377c5df49eba10e4a7a412c9ef134227944df89c713a627ac21184d310491b2e5038ba51505152e35391068867152c35a84eb1a9e10cc36584b30e131c248fc4bd794b20444389461582721b1405e86148f3f17543cf4bcb83d2199c6dc8d1297871964b0643ff97f62eb45e78b1b17ca0ffc5ed46a38d4e1a8c5ca4bc183a62e1e65e8b8923422c8a4bdc9d312f6441a5c2cb8717dd13be5c291df09de02fc8ce4bbb843e2f925d5cb7f05aa2c625c6cbab171a452a5dcc1e90cce327c6dc89dd1a1a2c8a235c46b1c552eae5d081d312f52996145952514c92e868a58a1d05aa281a389ca33143a2584503871314ed2e1e5d08cd29247006c32b8b871756248c2de89870d892eae00d80190c16182412683970b81158e2b184b4930f42d413b82e7005e3faa4bdc98705aa25ea5c6c1d312c10e461c886090b751afe8e186be868f0d1ca4c430f861e3fd25c3c6bb2bf216ea45bc3972c5a22da18dc5ef0b790b0e161831a90e33b8cb09887096eb2f445474b65a802565425a4b5f8c8e021c41b8def0061264e2f989930f9618e432b957d2bb910162f98411080a2d6caee86570c26594435f4b5ba15642d405e8b518a0a45d24c9c7cb1172264a457c8af1ae52576295852306de0fac8bc48bb818607847234841906e2104331802f21191f063e087f2908320dc01893170b7621042e046719176222490b86710cde326a322c1e9117639fa2abc6450aad14b6296895c8ae714bc2b94b2f8c861a9c5a88b86941f13345074adb8b9605fc53a4a4d899a130c5264abd8cca21643f78f970f761914337949f0aaa0c8456d4a2f986a1ad441a82b5135b19648fd960c90533cd42cec17f14dd164e4178c070fa903ae0118abd1ad231744e18b2f01d6135c53d848914a1135e2e58a2f0912295a1e1ca170b96286a075c9ad18ba1a3c33286af1f2e1d2426b88290b2631c41e1859701d63cd22c9c59d0b2659946338cd71982490421e8ed2965f2cbc5d5949b16722ee453d940513fd2cbe26b956116722ee450b4abd95fa2af43e78b078cca1a543fc879b04b631743ea8b39177229ec50b94051612574457d425b8e86008c332825b0faa2ce45dc8a1713fe187e79a8b752091096eb4290d70c3e096a55ec6a71a562a465ad847f09122d924d6c66f0ce62a42459c68f05fe22ca414cdcd0b3a165c5f4437f95fa0dfc5838829157a26b459744d79bd6135a4e8c2d51621250e5bd95a716850dfe1ad8afd13a2172c2ce86930ff21fdc39b894317a60dfc3528b68960f2bf434a87f70e6e1fe45af894317a62eec5b486a5167d250e57e894316d2270e35286a71425250e3328b71099235e44a189c31dee2c1a4d6c6950ff21d0c4d68a170dde28440e9940313fd26b64d6861f17192eee57e86650d4e4fb45658bd917ea37345e68299084614bc9ac4bb38d4e39ca5bece730b9e) (ReplayFast.packedGroup 6 0x58cc147825b24ca092427f8bef177e2b345fb8bcf16962ffc20f82990cfa1a9c8d144ff8efa09243f487851051096e2c992652c662bf434988030eaa1fe412d90d7167200343778a0a84b70a3c3c2825b1fd213fc3258a908f0b1a9c69082891435164e417884d1862303c3be8bf5182e1a9c2c987ef151a1ce43c28c132676281a426d63315fa1a4c3fc8665105e0a3c6078c070b2625fc5978d210512282a3e1c31300f210141df802329161a8c426872d14b209243e1484d80461a8ca458c31181e29643e1c6690faa1f0c4228023159a2fdc5ff8d8517f5211601186a3291620a65d08dd303b22eacad840e1867203823a9ca330a961c267f4862f8c5e1664532454b8ce21c24642828b17323384334854a8e1319c41448a8303b21d4c17e89cf07ea1d3c334897f16a518be7f4867105122a0c0ec862f139e0fd423e8c1a882307641f682f7080f281416a8a1a880b13ac20293db24ca13ac41a86b51b1e19640b48dad2c1a584c8fc917106e510161df848d09d620d435a8d8f0a4619646d684070e12583203cc079080a10443e48825004649fc3be891114b251944148bdb159a2fdc5e78b4b17ca19f42978d989053008c36048258be6103431c86332aea43ac07691b516a11f2639385f30f96195caee85bb130e45d41f395f90a0a00bc05e824c88230c4c03c8727115a17cc3e484110c7255d493588d3238e2134ac047c98be61f2c32b84152b1e18e4b2e828c88ff2c644548cd8880b11fc03c84050e4f008c3824405880a48622c3c727172911fe03c847f10f6161a393ccc7115233e22c3c4150c764514a5890eb1f1d11fe01185f30a7211fc208958f0c7242f4925447f8be6491caf08539130e45d4b16938880f301e423f87e90b0e51d425fc4bf0cab28cca3a87e911222a3433381d91741161e23f80790626135c32a8a33133e1df43f488910b0e2e8232ac47f14660c4c23f807909ae1df460286550fd22244b19828f174207347798d8f03120a2447b44d7889a19642298d8f118a37b42798dc102d2465c714447f80f258cc57e847f1386167493f8c5d160e3e5c26b8cb28e1b2ce45e98f968c970b54893459d905e0c5c7cb447f95fa01e4b19864b24fe167463088810e1a2ce45de8bcd08fe3882386c88118c21a4c7cb87f907861d0c3868adb1e6a2812386c8291641167633286930ff2167459f817b16721f522cec6930ff21d0c2ce8a4d13863e5a2cec3c30b96167479a89fe8c970c4c01180792c6620bc043860995fa30142c1c6931f2e1fe4352864b0d4e22243dc8b590b062d32043c44d0cba21142e085bb010e182c30488d28e0b28cc360ca07152a28744548a768d7745bc01146158676113a033c89117b62efc5e78b4b17ca0d643348066873f301c34987f90e86270c7cb86151fd20e7c54081d91461185660385cd14421f3c4fa8a0d147228dc6f28ce280f30ab403c452798c62bcc63d88a916c111ae2e6823d0512288203cc31300f2486423583390aca195c29d88f913d650240479119002e05b409d8ee1017a1b02235c0792432008ca3a948b0fce28cc54f81a114b219a43578ba10e92304429385d50b3211aa293c1d919b910ce4c388b680f3123490c802324b22964334899f29161f9c5198ba1039a59746c78093031210cc0b0813b1a6e00ac1108078886737042b343138d760c4c16382b50412185421981e90e0a1bd409b870d00462e1435191dd17721c9c60182ff0a4d1c9e011926505fe260a386c5f3040e5104327946705fe1c32327c6f50c9d1c1615a8433041a083c2d994fb0be6153c5af962106a2042a219c4eb0e0a1bd4219841128961f248fc8bc28e0b5a242194615858e0ad435d83130c2a30a42d986f50e0a0e3cb11865d147d1c1693287268c2b0b1c15a86bb06261c140f4882505fe1c9c3fe80230c2a3abc4b08e5d027e3c823fec38f24ed1c9e17f94410e1b07a47048e5d032e3c82382c6bb18520c4a2b1c5632bc11aee0428083014e02c40f282c716dd19c652385cd153d126e264849a8c2b581cb1086148bff20dc4ee44bf9122325c65b8423163233645bf8cd30cfa0a64976439f94ce29d43828a8086270b1c15a8313073e12fc1e285b380461b2a293c89d1cb90f162f984050dea3b1c293840d0c72442495f83c500b2191a202c5f3041a14e4af0840507222d6a25fc2ff058e12fc011948b0ff912fe10485b30bfe12fa2d9cc5d05fe22342d996330ce117fe1c6820d24ee26ec8e944bf897e22cc93b83ff0616474a1ffcf9d2bf24ed49f986c4873f0b1c38683ff0e4e209437a818b111e45cc35d85ff073d223e0f4944116dd2096106820f0676007a393c70d0be6149c35dc727081a442431c45278f96264c32b889887ff1c340f482c70a4e1aec01186a307fe522c412947503a6343c5c6470da6523b1a293c2090a4e58cc5e5837f28ea1fa448146bba7560b1c35d86f51e66012c41b939b13b91aee106820f24ee3e7400f93b5116d0c4e16382b5062600bc0168ec70a7630f21f6c28922850c4e1f6831300462f5c4b0431387da008c16382b50d76496437a813724aa25848cf83128d77008c92c84519cca1c321f6c2c7056a0fb429c85470422012c02c919487db114416382b50d76223c10886f500b2014421b866307da248a447c2c7056a114435d888e880b264c20295dd2b1e))) (q (q (ReplayFast.packedGroup 6 0x2a416080870722009c08680eb001902a61608067010e0e4401380e10b265a24011948904920434365811d022e1a8c05489470ac2083478f423d80461a8c52c866906a103860868359047a03841cfca33071b092452c8669108908f60868359049219c411e8be5179e2d2c5df866912364a3211ec10d06b21c241ac823c83ef07dc110435980460384006cafd180e0e341ac800d1eca485c35380b916750d6614783930d4e0d6450d43939f2e3cbca4d438d95fa05a47f481690d2a0ce63fb8737080d0b06043802702421b2c0138391010e019c16088db0246046c01185f30a9e22bc41b95dd09fa092c74842c182420b04b1986cb02420a3c75981230236008c1c7882f06722e8c1bf82090c8a34b4553437f9e8a4194b048646867334b42f18fb5051230ba160c1210b66236c457820d06760092033c08700ce0b043e4413380462cc42c38bfa80cf021c1c88027021a04cc03396330efa0ce407587e9043d0ce63be8c5d105e111410f88670b5d019e0998087004e04341bf811707260ce4011948b00cd0ce6b3e838d11ca0ce21c9c133010e009c08683930ce2019e10f80670cd2149a1c9c02706fe045c08e8133010e008c57e967d108249bc1068f27073d0dfe04386cb004e04cc60585ab0d7604341ff8f9d049a03043058397248d04ce0438391004e0484b0581e9026658cc5e589f112f628441bf8a3328ea2e32099c0270676048408683c507fd021e01380870d6a26b441a4087804e04cc08b811d0726105492a8523221e13cc0438ed71106234c41b958e810f021c3934393804e04cc0908393082249ac205910f176e148a208c705067b20bcb1986088267009c1598391004e0cf46058221081e104409984150be6123c31c441187220cf40138c0b0442103c2d5810d13260ffa207c28f1e890cf601381230826009c086840f07fe1f2c45685f310a2196432b833d0b7a112c0178432881f009c091810b081e584c1b9850706e9103e0138391051e04341ff840f0b8241947a2440f8cba195c1008f448727009c1c883930e4e37c435a8a2f23f61cc4b0644079462286c549933b14090ce619c8024880b043461483ff80461c4a1e2c2b300490e4e01382b324310e46157802686273c0c74781451b050b06412872684232874353835082d7334c0ec8bee8217443c50c90f2810f22b42f98851106e16f4b09898722ea1054b16836e80f32a7c54a85330baa281c54184bd148d009e1898079056a021c08580270efa08441ca86f50be60f142a7864f09fa012c09d816b1ab6465c85e863884230824b19817d01d6092469682c082fb58cc3be8209105e301c0be8bf5182e1a9c3f887bd0722321445e8cf082fb301c4178afd1a5a3e5a013c02724fe303c3e44027a4fe58cc1048c0f004e008c3518a8d1862199c4054027851e3b1c37a93ab1182012c9cd8211004e17fa0b6cafd13861672085c10b2d1201e4043810b0b260c4c39382b50b26083c10683ff02da0e4cb2f816f10124f040be43ff811250b40168f1e872743acac28dad0c5205ba085c08700f20ad4189810b0e5a1aec38287fd153e28cc124828f051205c668d8844821701e404383130216303c60381710ea50e46317823d980e152a0b8cf3715fa301c147823d07223fa440c8fdf0d4e1d540b88b488723301c1c8800d06b238da1c8d2170d4e282c1acc2891a3908f657e81691fd21a444018755146205c62088a8082d33d742e689f5141a1b5c510410b8e4e021c03c82b5041e4964106927707fe00b498b8f270cd60e7c33886c100cd021e1898079056a042c04385a9010e1bd4205926b2cba363c291917d23c604ec279840f0af63a04305864e810f3b1c04384eb24ca24240b48d8f0a4650746d64169906228fc1c98df11d8e22ec8ca860b0096193a043c7271d8e021c4848ec7232a211c0258683147d042e0858169004621ec6834169915a341a085c079056a0c4c246810b02d237c42758731096612d494a816f0a4647e4016941c82d3008ca20828f14662a7c1448d8f03123bac72781951bfd042e107820d2cfa49dc0858705091a2bf493b83792cfa14e492c820907fe597401683911b1e030c09d8f270c1605bc0b895e1039a01b44b286c509a2301434987f90ffe200c3cd87290eaa08f40b48b3f06b23e5c252846b17b105a617b8289080d042e27587310726158c30588ba80f30c4c03c840509fe05a40858207004647743518c0f0efa0d42085c169062601e42028c0f0efa042c1cac02323ba1a8c1a8ca07143a28cc43b8a8282170c4c03c840509fe22b42f98851086a0e4c1ca84b709720ab42a784fd06a21e140b0807500e6042c0618647049600c23c2c807095e153a25ccd49274e18e225bc22120ca080caee44358be622546ad90bd22ea465c31c416989fe5a240b4416da40a12e425b84fd2c4d05a627f87850b2628cc0b4942d0a760c2c9c44169862601e420284ff24ca164c0b4885d055a56442b085670cba57fc19f84b3252a10d4314816d00ea0dac4784629a32e329a0b4c31300f2101427f87850b260ab40b4417d841e08340858f1e82d35224ac882210c52481c0b488b502ee1f0c0ec8f091e023444112817d143918a631490eb263a3524a8d88b48f872c6466c87db16fd1e1601185938be614e4af0851f2156564412644ff862601e420287c304b7) (ReplayFast.packedGroup 6 0x1e429b86890046180c70b95e101b2163a03cc10f0022003403c816917fd01e60878011001a01e408980230d46233c681828b1732312c67886670a62441c6709123243a265c2e98c851db63322043cce1010e05dc0bf92b9199101e6087800d002201e40118a9e80f314dc34486031c2e491c03c858e821f05c45198155074205c4087800d0022044c46786a306860a9c8de877d04920a943ea86af0e9e1f7c38d828910d20cf44518b2315e607642cf82f903fa3854939862b05ae0b64191831f04160fcc1fb86e502f242fa0aac00d0022043c089817102aa2fec5f78bad0b3e133c0fe831d06422efc44d8e3c82ab043c0b8892b001a004408986a302aa30c415382770efa1fbc15287bb10d22b845918af30b3e59da13bc00d002205c408781550226433413b866702d62e1a13bc6a312560a9c2128c310fde0a9442f87bb0b3e4bfc18e844f1c7905564959123243a265c2e986030df61df43f3885f0faa1f7ca70410f82e228cc0b8810f00220034144815504ee0e3429b924f24ba0aac4584277801a477c90e899705a6267ca45827682ab0a240b8810f0022003416a838d0a6e22c414e815485ab569400691df243a0b4c37d82778d4641bc3348a58821f004429b800d0d12180c70b95e1248e043c2c74171802200340b4c023022714fc3018e172a39043e03c80d981b209dc28082e681b30d8430185c30a7e1a243638469281e328c107834480f30d8430195fa802300440118a9f0022008c519800d002213bc011828f05120e3441390cd058e51d40b8401180220034087801114660d0c008800d022630c40b490cd00f2036444881d90cd22e820b4c3430022003486683470caa01e2089c671021f35a438240118022281433983388023003486681690686270c0068455237a00444fb89fd140227cc0ec84890cde0fb2008c6650ce6562c3fc87f710061e0c3cd87370eaa0b545058a271452288c516885b053205fc38b84211c5e086425487eb0226043c183801085ab0a2417e82f505aa076450a41698686270c1ac816906a10d662238ad516e21b5c15143518cca1fbc3fd958b1c6e19bc5004347884a14e4b3e8347281e0094155925286730ce479b869286870ea4006433d96322f94637866910d10a9e5bf90ff17322e245a581d91d9d0a964348b3084f7133c2618c24815319943f1400d801a09ec054800d054a0cf4153839e867b386401142a581520034343883505490b0632e87310ac90a961528023153e267ca4586a314b219a45198a0710d22872054c0a9001a09ee86d968d1f2902a613d82c1015209ec15382c129161a8ca3a86cb02420cf454686670fe644444d7859f24fe2a0c5198a470512210a19ec8870d9509ee0068687054e1834160833d06a204846c78ded089a114c462865d1b82078c13d860f06850d465a28450867b003429b833d04f64c0219ec00d0c1a0b04307833d0242363c2298ded1b82078c1a1c87b01850cf6153840524b10b0601182a79c320032152c70309ea180ca6482e704ee596212dc25b16562adc5708b0d0b2a05fca60967684b714c4334802704b60a9c14c82a50fb22fdc3a28c10854f0c842988b9116da2ddc10c859500421efc8ab87b708b221aa152c2990cd214cc6b587d90e721e7499d8d5f17b5096e5a98c41175a22a4612417d8046569437d80270d460364a318669026605f4299825b16062adc5998ae10f3e2c3212dc53304b60a6415387d90b320a920becc4102fa33f2153c2190a661f4c3ec85d5054b1d144d7425b97222e643e08d848403506463a417d97ee20f460840d98a4e2efa03cc07916fd02e6729844e810f07643a0407997ca11fc65b406795fa019c043807905322e0c5a18c1f245d021e24d8ac5010e2c4203cc0790172120c5e38b670dae326a05cc6950fee1cdc15d821927ae2fa203ccbdf199e1b5c5bd406789362bf40338079158a021e5848d8715f501e603c8483017101e634a87f70e6e01e404380b9978e0b545b3408790021ecc3fc879b09a644fc4a182d501b101e665c8b7326762f52033c98517bd009e0138b030cf62caa013c67d0cfe3292006c067001a198401380790172021c1c5959f0686081a05cc00d186a021e3938079801a196c445866104020a84153840e804f019c006865b00f2021c01380b909f605f4103c77d072905f6011829f0cc2588c1cd81210d9502e601380790f91009e03c8087004630c43518067285e58cc54680270f62291c1908a590153303c365408780f2019c00686610cb6080414f888b051e021cb118089015202e40be8f4481730a744578e5324c102a6152825b058d021e03c800d1116019c417963302da30c425f4079801a30d4393800d186a1c1403c800d11160a3c32d86610402021c22682ab1e89021e033800d111630d419e407980ce0034445882f2c6630d415282c709ae18243824067801a0a9c006865f0ac1009e0118133153e2a542cc8078801b021c03382c101521df40068027040e0e52013c2c10152009c0868391010e019c00680b901d747843be82108173008c103802310a2584c60384b70be62bf407580b919662a4473886a7157902e67398bb31a5e345c6938b830ae202e45ae40eb93b2038465985cf1829038634a87f90f0624cc5308a390b4224c2006c0a90582021c013810d001a09246ba87a0801b)) (q (ReplayFast.packedGroup 6 0x34086935303421a84039882f0d9e3e5ca4d8e3718d906865cf8b750d9e1e640d041e1824a302c02b817c8343199434a87f90f061f54353864d08862d8a0bec00d0046009451e817b858e0ba4417828f02f605f44d5821d1b7a17f20becdd1151258020bdc2e90d9e2e7c6d4811312a9016e0288027001a048409b805b02f605f45518a1d23c22e7417482c712923aa4691961f099e281c6e487f282fb05f40138073004505f6013805100b6109c09082c7051e008c2bc8f4482f748649a683351875030613d95072b7a030433387f30e6e05ec5818ddb161905ee14c82e31b8621bc15e40c1ab7a1c3c5918cbd0daa18fc171817f094d016e0138051024204dc02d80c0821f17c476a963d20ca11e42c440c1824204340068713004601cc3678665058e0ba4ade882f01823aa418b945b16d2526c700810e81831b3cade8a731556526a02dc05124de016a028c027001a01449a980c10df647840bb8d0701d505de4a48b9d0efa02c40b8d06f1465030601180c100e61b3c08089ab180e2e7c7d9821d0bfa04249b1922f05124ad4099c4d124510406367811313021df47cb839329361e64700810082272ac43918873153a40c419086a10d4e2d52080c3c7065d0306011882f00e717c429f86350a3e50dc74f4067abc2491c12680c12641014615a82c7004e303c00695bd00a209ec9a991e1151a28cc33387f320aa281c55186c9276d01460069353062e008c36786652b7a113432c85b9105e3e5c71b81010b4232ec75a8c37281633ca013c067001a1a340288073022605c4519800d12922e7437d80270efa04cc0754171801a1b3c174868d18461df4b25810d155e26041578fdb1e9a3814070816d05da3ecc2fe83b10dae28320b6c6af1f2e1d546748bb522ca2e0a070c6ad13b2154c1d9837d01c105a60928c0b0092048e11082c705d22abcac98f4c82270034346805100ce4864ac881690036015c160898a80e7048c74e883713c9019e028800d056a019c039877d02262e5c1038023004e1bec4a48167826628ca089c051056a019c039877d001a044c01391e10df62e744a48a33042204ce8f08e011545044e0068051056a019c03980b30266044c04a9119274e12e400c887106dd044e02882b500ce003403980b30d9e341c603898102ce044c7cb4167801a0ad4028806700e60ba40598aaf0266341c3e7895882671b3c18e89811a0e301c05d8535022739c473940bb96ea2764ae28a6114be28e48e8858c816702cc37d8ae6816720bcb19877d05d21b3c34987f9155e34cc3ea8adf173d01ce02882b500ce01cc90c8023291208f2039c00d05d201cc01189491a0e0a3c30880b11a023f0a039c3bf0569019e60782c680a301cc099806700a20434006868d05d202cc05d8113023a2abc17f957a8267019c028810d001a1a3402d81770177140c17480232912252408f8d31043d019e0338051001a56f43468073016602ec08e8133022720dc14a40bb801a049420a804900ae2572059c051021a0034346828f02fa308c059811d106e198c42480bb06fe059c1b940b3905e0a3cb19800d2b7a0b1c41f81712a42136a039c0510242048c086800d0d1a0ffc41b866308520c34089406780a20034346805b02ee20140be405b8246251c751856480a3062c006868d056a0b1c059816d02f6019c2298207049220dc2a2807300a2016c9d3836e82f70034346925902ee1c9a0b6c0b3056a0b1c0c5800d0d1a05ec0b6806708a6081c14a883700e620dc2da84b900b5019e174831d25ea019c4a4895680cf56f403382cd062e168429a416dac6605b413b417b801a1a340d0825281670ad400695bd03fa05ec059820303c204ce0118a7f285e2964a31825b0265078600682c70d1a09242a28e3124aa10540f085230bde57e42df42498cc655c42e0420383fa05ec05982b5058e1134229865d049204ec6e081e306361c9a059c00d01660884b0482030b7a008c13bc27b15cd07f6006868d20ca05ec059827703fa0a2c14ac663086e212498b88f4851709dc2a385b52afa515a0fec2b5058e1134229865d03f909de379958328ad07f6124813b1b82078c0fe85ef04da515a059c00d2c6620bc0598c0515ce1b3c2c140b3856a02cc229425382ee5644129417b9a0e05ea124c1e1119a07246e041fd8276370485e81e30bea030a0bdc00d0d1a49640bb817c82f308bc7b341778a720c3a0b8c17b18c223f413d4169928e11d20aacd350c69043e4a784871449042e024810a8167043c0594113a32a43cc05780e7299a0db2087c04d20fe587206cc2b71b6902ce14784e681631e4c519408b822e04740184051ac260142043c5b126a9014677185be8023014414a400d801a1a2400884f70d8623140e192828023004405885f9288a004404580b10fae021c011930309a200341de90db104e13043be82d30fce2d3c52c80b3021e281c89d80d881672c644498b7e81170034866800d002202c4a84808b1f2902c639380878022003434486bf0e5e17cc0438271081a18e2045c015014e02c4059819d115a20248798023058e0b9c47388c7114a022c425410f9696441c5bf40d9a20e2f6a043c6890f9501e633982991be900460068011021e01e408980230d46233c1458bff19e2199c88383a919c101e6087800d00f22ccc5cc8bff0752021a03cc00d0022) (q (ReplayFast.packedGroup 6 0x1604012868f001a0134417808b01622b8c62680e10ce6130c92b8c270ff21ee407740b1800a0824026882f016103be10481ef0ab50136012800504121604011868f001a01340778ae310b22e7c2619125184e310ca3387cc81df001410480b1a25637443fc87b90ab60acc18e80b124c20c5a026c68f001a2f4489587f90e860132070cae3189a2e7c3398e36804b168400282090b9e133c04540058d1e0474012886d0009016e332874f0ea2016c3ea40b181c23742013c5d328ad00962d080ef0162009c08486730d261fe440187430eaa1a3c006810105c20bdc0c9802482131a3c0068ae31f662b548958c0f10060c544828968804f1a3c00680ef004e0406479868f0009009e2d08dd10b4244ac3fc8743023a009a058c0ef0b422aec0588baf225604043fb85fd14060a8a080c5a1164a3742077c4cf0b9e16843478dd1001a006a075c23f2a8903862668386818316546e540bb88520cca05cc0d71c5902ce18188ee81631a3c0064095999635e45cd408b8b02155c7cb4027809a009a03cc41700ea03ba039c6651ba256343ea4071847e578202dc643276101461c792d51b36185c1f191e2804b27d452487e514190016002811d00490136417942f0b9e28344fa9641241a08fc76a8a40804f44ac3fb866d0d4201447cb882f285e285c4ff82e30099006e50f86a7003500960068027004a16842cd8e751cda30cc6078e3c804b0034013802522562abc3fc93630e86134402d8fb3062e37dc507405b801a2abc9b184d122561fdc1748827058e0c5c9cc92051d52016c6e48585129644c40a3857e80b7133c50640519cea06147368dc91bb9009e01280510cda1a840118665004e37443f985a120aa2ac435b85d3170201c45da405180461154417805b0b42014202dcaaf0cda1a8489582eb26c61fe440183db0e861d5402d8951164a173c593813d141a27d4141828700f234e43f2405b905e008c50b89ff009b44ac3fb87370ff21d0c175936307b6186c33685a7241a0a64b2082bb042a091a013c0250d4219940138dd10fe616842cd9055156243542688471150d009e012866d0d42008c557882f009a009c028c59b17262a1a013c66d0046199489593630ff2009c3fb404d904e2542013ca1713fe41543a182991b92590459e823f1a7a127a012c02316ea009c0128267178a2f8c5cf86730d26200c3aa87f70e6e1fe43dc882723d60c742ad8a1f17620894ae34025943e1a9c012402799d216842d18b9319e500965ba801b9f2e005e3398a08800b005c0128005004e006a002c0250036005c0028661001a56bc4a482e923c22e741638d2315a2030450389ed12c100966298004803700345518017800a005c01280510cc20a5c32d865f009a003402d801b06ba1a84011800d0d9e199432f81131bd2174c8f290650b79006e00680050cbe005c0128661052e196c00d804d00b6008c174829f053a44ac6e887f90fee200c4d58fb30bfa39b460287b90e6e1d5442790ad2a1a022c11283870ab610fc721405b8d9e016c5cf85a10b4a1bbc5c5405b973e1b3c4b78f9680a3198414b865b0cbe0134028800d0d9e2abc02d8ce5176a01c46838c0680e31a843329221229637f4738405ba25637443fb82ed1f6617f439b953680a300345578ce9173e0ba43678f9705423492026c023001a1b3c5578b7500a214f4026882e80a301448e88ed880a320bc35686a900461a4c17593630ff2174c26887430b7a08fc49e82cb22620734a2a8a9116fa307a012c01b000a198405c401b802e001414f829d0cbe196c0068023004a05ec47a801b02d2013676a90652129006e002829d0046003400b802502f628f4002829d0cbe008c0068017004a05ec47a82c705d20a7c09b8221155e584c72c8d251d523dac7ee804d1fb6014402d80711c0a066400d40719a9244646ce401b80360b1c1748aaf1a4a05ec0918071023639ca02dc6cf16ea27644a8843d0f16205c2b888e880a30b1c0068025002e2abc1748005053a0a7c32f802302f623d40268e592c2624e404a82c30246062c87980e31bcd013649f804d0245009600282a9058e394c21d4017800a0a7c14e8023067e0092002c00d00a2001400b8072804f541c075877d001a25245ce86fb02cd005e006800500a21bec5ce82e91292005c2b085392912341c11e4017851e02c43388d1f02e1001602880270056003402d8117004604748b88005147a0ba4417828f020226ac2fe821d02120a241c38abf26fd0016028811d001a02cc0028c07173e3ecc2fe841522c50016006805100b6009c08b811d22e2005c04a82e9155e26043678665017600147218e6101c205b205dc00d00a204740598aaf13021b3c68380bb1f2e39c491040bb8d9e2dd44ec80bb087a48f43c588030ba61d5431a8281164e0bd451540b3804620bc08080b31809047690c802280b7014402d802682370bfc20a8f1a80b7005c015800d004648648b8817d02f60b1c110812321e6038c20c80e5125a3d42028c0270056046c21582b502320b1a013c00d004e016c028935300e72a8c8f086fb02ee541c8f0877d12921bec40a84d1245603aa028c05b00a204340138569001a1b3c0f0811d0046169c9a981a100e626ac7d985fd1cda30142d0869305d64d8c3fc880309a20f6c3a1875510720bd40f88289141e091cb1d40738046) (ReplayFast.packedGroup 6 0x14a441d814d214e391213bce4504eb096c7b8426788f23dc212dc191160a3b7a129d3bb1dbd093e07380ed118109262898f76848f493476f40f19dbe03c49dd424182a23dd211fcd591d2504d609a8e44847b3b7c9028e92845f3c1c6c48d7f0296464472242258eea1c74068851703be0a24997421f8d424ffa10ec67d0cea2cda091c1231831085626c92872191084625795f8841745fc9ed840b176d080e03f91c483e317841c141ef8cf20aeca9e87dc83c3575c35c416f844e15ca098c2e31cc501ce8688a2a80b302240c193f500b20e741cb80af017e01ca02cc1830c764fd40f781e100b21424101813121be55fc1cc83e91b4d04c6101805921d64fd40b79205249a04c20b7d1d32aea0e62098c55d257e4b8c9fa81e12aea0e647609581026242f4156816f1c7204ac0f842078b1601ba101c1830ac24c3431940598406158404480590e6212d2101d3f50cba14e4a5b84b483e336947b5822f1fc9016625784ab04ea07bc0c181e1011218cc8a2930d0abe0c2c02c8ca305662394146959b08de17ea0f7c0891a0d060e04483dd040614e490c91d326420c2c02c81830e62328a0c1c2030a72474c90c81ef041a19641ee932101122dac25a818303e107ee33181fb020e2daa101d41d1aca51ea0f7c1ef0a7202240f8c51f1d1107be1ee91d32642486429c84ab03c202f427c81ef0c6a17c40f882ad0d3d07f6aa981fd046e08bc7b141fd9b3e08b46c541f180b20c2c044861883df486429c8631215616f20f0c1e10c261a0400641e1a7ea0e64a5b83e90d89075e0eb855f0a7614e4a0e837083af474ca0a41b783ae06dca7641d7827a3f8c0a681471cb2586475441b7836e075c7f1814d1cb2462c7fe41d7924e3f8a0dbc1cd036d04de09c8137015647520dbc13d055e06dc0eb9573231a137a0ebc1d7250a399a0ebc14d02a2351a0dbc1b7027e051c73341b79c3e053475c41a197da0764668416d82da18046504193881201ca0c2c0b70cda3e5a0bfc47d09b2131420f90c908ce206c40f87830f6653146ef417d86be1a2c6c64097875641dc04b417787920e8c40941718dfa1d8423183d711aa4de20b6c60110c5059e4a7828912bd048e8f382408237144c4da411982323d5c7e082311b69046608c8d9f046a3d1a058c0b11449046611982371af904261168da081df3e046d9822f203d0386055920081630a2453340a99ede0f5c7bb409583b2561a028c40b0a4639947fb80510a19022eb09923680e717bc319405b899213345274051815e0e2420191e2809b3a14864401b9192046200bc5a10d1e00340268051002e006a028c68f001a013407086672b7a014402d86730d261fe440187430eaa01cc2e581670fa901ce5cd8dbf1e69016e026868f001a56f402880e10046169c3338b35114e2ae458785cb051205fc26186af00b602a417e82f524e63e5c045874904d6075c0d483cf0c92082c168405181c21a3c0068acf0ce6025200dc68f001a038434987f90e861ee4012802300a214fc127823f009a048c08d953f099a006a026c0b10046014429f80e10a9201cc02683c3162e3742039c0b12256200c3aa87f901c201cc0778109224e2c2a058d12b0fee415401180510a7e1a3c006802525aa02c42e98427085a0bac54e8723063a4324858840b10e9059e5399126812b30045ee85cb098638da028c68f001a0144070949d0d26200c3aa87f9004600943338a35024628240b395bd012a2b4c3258b7882cf1a4c3fc87430c3e287a084c68f001a038416d817081df199c5608acb154a172c6bc407381c203ba028c16d0d421a3c00680e1293a1a4c3fc80250a920144386810905c248bc5d4810100e50426070810901dd0146011838f00a21974922960f038a059a0b6c025081605b4347800d293a1a4c3fb905502ee0b849db9227245d05de0bb868f001a0384a4e86930fee41540778b0b14e64b24500416d82ee1a84347800d01c252742a48b3913e61a4c3fb905500463e5c539816c82ef0094347800d01c2008c93180510cba49142689363081649ec858831d153903862d08025004645dc0be868f001a527434988030eaa1ffc3e3861b0046169c0708a09146a2a1454b887d10fe086406081d9057e48bc17e83d905be09ac14385ea81c305f4347800d293a1a4c40187550fee4154012840d02ee0614709817702fa0614347800d293a1a4c40087b30ff21e6c3c1802501c227f44fd9173237a07641bc92df13f10616347800d293a1a4c3fb9055145228b45138aaf235505f6347800d293a1a4c3fb873702fa28245578a971cc6287a0bec68f001a527434988030eaa05f4557936322260bda0bec68f001a527434987f70e6e27cc5578a2d1cc6282a0bdd00d0ae23e0a0bbc023004a0e3cb1e840d004a008c1c7868f001a527434987f720aa1fe43a191e3015605dc0bd861f02d2287a0bdc02500461a3c006838f02ce28d20bbc68f001a008c012838f02ce28220b8d5bd156a2ae455685cb0cda2e3a0b6ca351416591429f804c82d34fec56c93b682cf2abc7118dac82471aa43568ad28237109c1c78c4f2c460c74015852d0aa9044e3ab9158821313240db41018986132453640ef9ba2172c50240e193fa27dc4fd84891c5e3e340c7926681634b5492285d32269013689587f90e863ba4ab39640804b15242d080050412))))) (q (q (q (ReplayFast.packedGroup 6 0x362403c86db0dfa1fd40d680f080f33624854800a800300047ba4075840a0932000c0751b1200040a88697029e3c1c3928e4480eb002432d866100ea0d9c23b40758012196c330810308da01d4a8b4001800211541278f731b1201e4783851701ba3a4c2368f6f265a1e5424a868f001a438a06ec24f1ee601e4783851705a611540628d151a2e069c05087070e021dfc3cb871f265e0fe424881df0b9a132cad840a188aa00240d692a31dbd01e622a8009015e02ac056890f1bf242a436d86fd00f23a4c0d68b411dbd01e6004810323b6078c44a400188aa002432f865b0cc202bc05680a71ed600046fc80791e0e038c49b8d891ec209747ba80a1035e06cc76f8e9308da3dbc06e90a90db61d841288f7103f6367206ec14f23f63912050cd8900ba01ec00480c50f6a1b6c6ce90a9029e0aac72240799ed63dd40508d8901ca3d84179825d035200046fc824f1ee602ac28b8079027a05340a38e4523223a4a03cc07b0b92236403c8832814306a40008df900f611541278f73018a01740198f7503e2246436d86fd0f6a0b740c892cd047900061278f73018a036c06f80dd1b123d8478382f303523dd40f88001014107c628b8151222a2462050c15100ba06a46628224801307c4004800b801637e201ec3c91ee1002600480a7015e02b40508f07126e3d840f8803c814307c46c480331eea00241278f730a2e2464371877f03223b7c1338f6d04d20e841d280a084d3093c7b980c50156065c1fc8e45079209d2133c1f11b123dd401989190dc61dfc1278f730a2e00240558177032e09da12ac25b1c8907c67ba8009049e3dcc06280ab01b6038c6fc8f070a2e07c47b683ab032e06447228edf04b607d4089cf7109320f2408992d283e307c41b38f6e83e3036c6fc80e31e0e3dd4004824f1ee607c47b6825507420e947b8830b04220a8a12ac24f1ee6038c7838f7500122d5c3bb80978ede036c6fc80e31e0e065c72280ab012e08fe0c88499043707d476f41f181c63c1c06d8df9049e3dcc1d5803f16ae1de487e875d2bd607b4a6f8e9308724e7472240a1ac5e3dc204bc0ab032e350413b400b81be2302004c24f1ee63ddc00485111ee900267bb80a11ede002c6fc80091e0e021e0748f6101c600f685b8d88801301ec031824f1ee60f3406281ab001202e488080871b1203947b086271ef10026004824f1ee60f3404b8d8901ca3d8412c8f59050e1de43bb90fd0ede1b9c01e8f71060a0e9412888970702118c09acedf09320634749403d849e3dcc05685b7026a00f412a8f3e826b0e841d58f4f06163db204bc1ab0012174c1278f73079a03140578d151a2e021c3bc87a507f20e841d283ad075e0eac7b88f6d06164c847a7849904c6138c27086771bd1021e01986df05390026031824f1ee60f340628f7b010e3d8407480e51e0e362404b8f71060a0e941fc80090ef21ddc11f876f03e1025e7bd80871ec203946c480e91e0e018c1278f730156086c04b88110ef21dd436f823f0f4642a42f3809f027a35fc0a584550269025e0438f6101d23c1c0d580e51b12093c7b983cd018a02bc2ed85dd012e3db411f87790f4a0fe427183a109324c8211fc0ab21fa1b7c46e8eef21521154749813d029604d210dcd8900663c1c03d824f1ee6041436d829c810f01ec031824f1ee60f34062825f1a0a1dd43da821b1d5a06d47b5823f1dbd002e0508f6f00c63ddc1278f7301be03747b08f0700163dc404080871ef6097c31280b8810f3dc418280dd1e0e037c7b080db1b12018c1278f731eee0f3406285d3010e3db497a83a107f200243bb825d0ede3dacace921f1dbd021e01c817707461de43bb80092a6608c43ae876f04b20ca40438e948017037c7b0824f1ee60f3413d80dd1e0e036c6c48063049e3dcc1e680c50ef21dd487e8269020a0a2c756800b027a35fc76f834f08aa55e2050cf7704ce0a547b880a11bf209a606d80df1ec2097c12c8f7b1eb23d0c6ce40a19eee093c7b983cd01421ba437586df0efe0a1c7b080e901ca0a82050cf7704ce0a547b88311014e02846c480e501c63d84783825f04b23dec7ac8f4f0b6e0e84852803d032e3cfc722963f03f209a2050c2951ee20a7c7b080e901410a7e188825f04b23dec7ac8f4f07421fb2050c2951ee202841278f73079a0314783829f0db61b8c3d1877f07f20ff41d084790932138427184550bba584c7bd857709620a8e0c88ede853f0a7c7834295849e3dcc1e6828d0ef21ddc36f876f052a3d8406f80e901ca37e4150cf071b120a7e019829d92323dd214ac24f1ee609747b582951eda42dc14bc3671b110a569698499094233dc76f428d849e3dcc06283f9074a37e406f827b1ec1099e1278f731eee0f341338df901b6037c06e8f6104f63624783824f1ee60314120828b80ba1de43ba86df020a00040374287849e09ec7b94267849e3dcc7bb83cd018a01ec1338e9300be06d43da86f70eea1eac1fc83a1074a3dc423c849909c2116c7ba4267815e02b405382671e0e038c7558d89216e3d8213dc7331ef1099e03d824f1ee63ddc1e6826708aa09ec082805d1b1201d409b427b849e3dcc06286db0eea0fe41d58f6d1eea0d9c6c4803311c5099e7bb81ab00f6093c7b983cd018a09ec3da92dd0eea12641fc83a1074a099a13dc1cd049e01746c480751eea) (ReplayFast.packedGroup 6 0x1dcc0dc849903ce13840b187a51b121b7cb35410381763ddc7ba8f7301e23a4c22d8511063a00940058e070e0e426c3cb86e1092a59ac6c48163136a3de4a75844081e300040ab91f28177040c783910f00020c740818f07020e3a4c0df8f7300163624b3581e70db61bf43ab80f11dbe06b422a80310175041e98a80770709040e7b98f750a2e035c05580fd1dbe03ec0e293bb0226437207ec0010322036a07bc0ab1025038e8548df91182038688488d0815700041d080aa81bf3624005800121361b8485480dba1ca37e2062c257050a0a4c7b040bb8a0612640058d892cd61b6c3ab92d31ee20f9ca9d95550a1502e628992af1231022e00583bb076a37e404b8f7080973efc6fc40418a2e14447838f7707d6421a012c1211eea01047b9800b000202ec062833b01b6012c1b3808b004a145c2888f0710ae3dda012c9cb004a274a045d07b210a02e45db808a80973de47ba80411ee6002c7b780df133626d41fa89bd0d3e26fc025937b016d037e22c845d1eee3e8474940db808202ec062833b1eea10e4000941300023efc6fc845500160d9c6c490a90dc21e54249801712b503167ba8f7300163db41bb927906da11e47b883a3133a145c2888f071eee06fcb0a40bb8e7e46f493d865901721a7400640ab8756021e39a8df88083048404380ab1ee247ac93c8f751eda010400580b9017641ec06280db1bf20e9c4ce84831341036e02080010e690316a4b89b281773dd405c907b001600047bc91d310a23da420d804b07c20f7c7bb84591edd02e6005850313923dda055c04107ba021c93c95690895021e020800b000211241b28f751ede0dac19d8f79010e141c6b283dd08361a7c05580ad017a02e47bb939911ae070476e8f0720e2046a05cc00b037e072427c8173136e16844df40ad8c36169c00e8f6f0002030c2f782571ef615bc1ec96708157115422e84591d263ddc0e491b2810f0dac6c4804100020d947b78f750892015c21c8f71010e02ac7bb83e10836214405684550a0639bcac440ad8016025c9388df881570c14005845911fe025c78387691bf1021e020800106ca3dbc7b883051ef20dac7ba8439001602dc043841b07c20f8c7bb8f7b08b24a5cb398492810f021c31888c0810f3de434f85890ade02dc54a4041810e3dbc19b83df017600047b6844b24f2196432e84250d360da41b18d8927e23de4366801d008242848c380aa8083196434d84250cc2197474980ad00823c1a056c001211207fc055cf770d86047c00b816c810f3dd41d084390016021c78383371eda112c93c8301084a23fc7bb84010a0a068c0e281c91dbe3a4c07b845d025a1bfc383875b0f2e0c9400b8492810f0cdc04340a188ba025e8b090a8810f3dd40058f6d089649e421290890ee64c547bb8edf1d26116c8f69072809726e421889be808310047ba83a1087200e448c86db0dba1bf43ad81ed064e3dbc0078303299a1fd47b886cd08b650442db8f772caa140a018d07b0019002e000813d00163c1c018804b1b1100c60188f7300163c1c04385211eee3dd409e836b1eda0da47bc8f6f20e61d8c3ad910f233e39140208f3e810f002c7838087221e3912043cf7500163c1c0a190811d2500c60058f07027a00040f28031027a46340058f0703763a4c0188d89028244847224031810e00c434b8d88806300c47b6813d000206c2043c00b1e0e04f403ac0012301012e8c086968063012c6c4800b1e0e00c472287250d2d012e6fc8075002a012c0248f3f1c8a3de42a88f45075600fc0058f07010e025c3ae832d087a3dd204bc3ab019a002c783813d0ef20fe40ca850f06ae3b7a03ac13d00e9021e1e783cd1ef625047bb400b827a00041208d8900163a4c09f90fb1c8901d600090f28017002c722814d1ee9002e1208d89000201da004c3a507f100060558087001637e406d8097001637e406d8d8901be3d840008f77010e3c1c1278f73018a01d40048f5880eb01740d58515079a01fc12c90c301721c8414481de801300240568074812f04f4117400b812e39140438f07001602ac0c8821a812f021c03cc1971e0d00c60a78f74801700040048661096a038400440018002025c6c4400180623c1c1278f73015601b40008f750a2e01e4371877f01423dc400580dd832e0952050c24f1ee60f241464069831e3b7a000c0310002002432f865b015604f41788d7e80630004004865f0cb602ac0718d8900d202847b680a7015e02b449b8f610156243c6fc80e31b12002432d8661049e3dcc85486db0e56241c1d083a51ee20c2c10894b71dbe169c0ca8e4501fa015c0188d3f040a3cfc0f98f58814302bc05680ab121e37e40718d89049e3dcc1d589070156038c6c480010012197c32d8069827a0bc434b40018012093c7b9845500023db403480971b1259ac36d86e30ec21bf43ab877f21663dbc2368f751d2602840d68f6b1dbe59b40838e4501ba3c1c078c773093212bc9698f7081bb145c0bb93bb1ee1025e06d80e31bf23c1c0cb8e4503224e5c76f406980d2038c78380971ede11b47ba81471d25025e0008f6d01b637e41278f730756115485980970ec501a609e800900d2040c8ed40699b120374034800881bb11b434b400188aa093c7b9800107960f247b78f7108da3a4c1b38d890d2e02bc05680a701ba3c1c49b88c081bb)) (q (ReplayFast.packedGroup 6 0x3db4001850f00163c1c29483691b1205cc01c804901721b843ca84910872008c092818b009e015400240498072246201bc0331eea000c287800b006e10e422580ff00923a4c22e96290f221d8437e817104a206b47bb82531ee1012601b8033089603fc93c91eb08723db41808f750016000498a818d1e0e3b7c47f8f771b2605646c48039019e01bc36e875b03da06441d08086806f000406d8037000601242058f72806f3dd40198f6d0016000439a8df9006e3dc41d380571d264e746c490a9012e1b6c22a84590eae4c547bb8d411e0e072411f4057806e3dc41e880010e6a37e40198f6d074e3dd4005845d237245743b38499213606b464a8ede806f000439a8df900923dcc1a5800300ae3a4c01b80a90a423c1c0c896531dbd015e0248f731eea00cc7b6800300164e746c490a90db61d848398f770a42072406e8f06806f3dd40198f6d0006143c005845d23721d9c84d87a7035a3b7c07d93bb1eee06d401b84e080933dd40198f6d0006143c00083cb0156033401683f91b121de403b90fd2bd63a4a019cf750006002c0198f6f00923dcc8a88df900ae3dc40468d89012e116422e8f771d2614840e48f070322091a046c04906d63dca02bc0491ee60dac6c4830b076a359404491511bf200cc7b780571eea002c85486db0dc21bf43ca808d08720d2490c88e501f203ec7498edf08ba06b2046cf750006143c005962909223a4c22a845901f24c547bb93bb0119012601983f100920dd2046cedf03223c1a024c3f10006000487d81630a5500c6854803080670a5c01983651ee500ce0628df900660c24001850f001642a4371877f007e0e841d28f7101120f9423c9415009223ac30d808d1ef618847bc408d8a1e00047bc87331ec209cc14880c2809300041e683cf1eee3dec27484ed1b6e0d8a01fc00b120d00f66fc83671ef20384a9c40378932062a016c0030a1e002c07b402586d63622004c3a1077200f41fc4003800600240008025076e1cd2012c009000600dc7b680011bf2027c6c483691ef23dbc87d81631e0e03240128f3f0aa200b420685670d3e00140b5402d9e7e15441808df9007e0f74000841b07420ca43ae86e90119009604f8d890002009487d81631e0e00241b48f6f1eea01dc749845d1ef2012400183dd011200dc016841b014a3cbc06f8cab0b3e166464f93f114c9037e842869d0cae157c06f80e303b2324a071c5950b32068206fcbc90b2a2f1a052d18b26a2157cb19890d09ca150a016c009013e36241b48f6f1eea000403b8e9308ba3de48878f07014a3d84318802d097615bc7bb847312290296000809f1b1201dc749910f1e0e37e4064800906d23dd401681a71ede11740058f77015205c428983530e3a0a0c0ef402d813e36248878f0700120da47b78f75000201dc749845d1ef201246fc800307ba00b405681c5054500b62068089283a00bc0168f1f1d8d027e7bc8df9001642a436d876100da2304468828f00aa000c01b8f6d001210340eb86311ef624847b7864f2829000e0018031818a37e2001c001000601dc01b8d891eda3dc400583a7120d000e7ba80030092015446840039d260024012800308aa116c22e8f771ede0f841b4809f02e600c4a9d409f8b560bfc842836280073a4c7b8809f001600241b48f6f04a21d9c84d81ad1dbe00dc7b680251c06058c78381a7025a000c05280bb87420e9c9038df8814b09443b387950ec61d6c01b8f6d0606002c8ae83290932005c0fa8495038a092204fce93004a002c04586db0dfa06b476f8e0323f605ca045cd890016038a01bc009004a002c02b836b06ca3dd46c48f6f006e3a4c22e808b1ee2025c8a88df8811736247b78f751d2611740458f790002359418583dd0692106c0c1869f015a06f46d7817305fd00de90280250012027c7838edf22a2003e0c88df880133dcc0048f750a2e3c1c01b800f1eed027e02b907c801300dc7bb8009001f06fc00081ea8013027c7b68f751ee6002c0008f0700120d9c03b8f6f1ef23a4c22e83cb014a069c12b800f0eea245c399861b27423d82007c7610dfa0d3c007812c80133dcc78380d7006e3ddc04f8f6d00ae002c6c480c51bf202ec85481730dc607243bf825b1ee20f2400440c58002439201bcf73079a3dd428884d1013e3db402b8025001600dc783907d1d26116c06f80c51b120d9c0b184731369031622d800b018a3de206fc45b036a002c37e87a31c0e138476f84990ee5031606983cd0a221dd43c883fd0b46125201bcf731eea1444268809f1eda015c012800b006e3a4c22d80c5136a380c2398edf06ce037c70340c59eea3a4c22d81cd0a22002c0b983671ede3de40b88791092a1dd42d188108177009470182a2806f06ac7b980d7079a3dd4288809f1eda002c00080771b12017401b881107f2186c1d08fbf1bf201ec01990a903e21b6c0628104806f06ac06b800b0ef21dec14586df0e4242a401b84f11bf20a0c79f91091ec1027e7ba8f730016000405d8f770a220f340788f07013e3a4c03b8d8901ef59ac371877f01ed027e0d580d7079a1444005845b020e027c270849902263b7c70387070efe040a089c00b01f602ac86e83f903861de466a8f6b0e020b94097410781ae1e9c3bd810381560fe2078cf7301763ddc1e68f750a22002c00080f11d26116c08181b51dbe) (ReplayFast.packedGroup 6 0x760018e4500020f7c7ba8f7920ea00747498031018500ee04d803b1b12000c72280111eda010c003800b00de1b843ca8f750a264a9201dc00f1ee200447b68303000e000c722800b06d23dbc2f68f748067426c370809b000639140088f6d008601a2008c003009e3912003c00f1ee200441e883c91ede3dcc00383651ed9001e7bb800f1ee200441e48f7307aa3dec7ba80031c8a00cc6c4803512321b743ad86db0e56000421e8303064e0e841d3837b1bf2063c0418edf038a350c0038f591ec207cca158f3e8067003c7b8801107a23dbc1e483691ee500460088f7b00763dac0d48f751eee003c7b880810006391400080531b1200d4067804504c600cc6a140538002012c8828df8802300440258df8808b0174022401180763dac13581a91eea003c7b88081000639140088d8900ba00d40678045a1ce2462008c0111eda00ec7b5826b1eea0d9c7b78063008a01268a88f72808b003c7b880810002035c28b80452c6d00260048fbe802300ec7b5826b03523dd40078f710102000c722843d008e3624008805f1d26065c6fc8077001e3dc418180031c8a010c19387590eae0e0424c818f031a3b7a008c00f1ee202047ba803b1ed606a413580471b12012406b80c901aa3dcc6fc8f611ef200443ac87611242015a008c00f1ee20c0c0018e45087a010c19583270aa20e840088f3e8093003c7b88081035209ac0238d890606000c722843d008644043ae80bb064d011e02e80cf21ce012201dcf751eee003c7b880031c8a00040e5803b07c224d47ac80531eda010c21e8303008e362402e80cf00921b6c36e86df0eae1d6c19383a71bf2020c4858f7b0406203c0d281a70269011e0018e451eee01547bd908f008d015600180531eee072c000803b07c224d40e68055120202140418b6e80ef0e8490340559ec23d64132800f1ee216b47b68f790c46015c490856b20d1014e0018e450076013e8a88047832e37e201dcf75001e3dc40018e45001600047b9804b01ae145c6fc803b1b1200d401689191eda1b8c022c0530efe0024048403b9eea3dcc0008f77009637e4041890b1ef6035c01d8f6f001e3dc41828f790c424a5c87e8779122d00ee000808312163dec0e5800f1ee20fac061893504e23d647b0862501660d9c7b64037803a000431386211ec20fbc7bd400f8006391401d8df9008a0ee47b683b71ee600dc76f80f50002023c0018e451eea002c023800e808b00ec6fc8001012500de04380451ee600ec6fc8379223236240698036808b00ec6fc83b7274d00ee0018e4500f20de401d804f1eee06fc0228edf095e062201dc03b06d200ec1f28f75000639147b981951dbe424c7498087019a0f3422d807680773dd40018e4500aa0fc41b58f6d00763a4c0ae81952ae63b7a01dcf6f0602000c722843d039a00ec0058d151a2e1174044809f2372028c3e8409f887a00ec3b187670eb61e541938491098e0ecc28e4089a0ea427483940559ede3dd40018e4500163dcc066819503323b7c8498e930112027c7bb851100a9027e25783e7030e4262044c0031c8a002c2878055010f3ddc257919880ab117407983cb036a05c458080550eea1e441fe83f9092a165c2e68dd0809f362406380379ee2013c6c48f751ee6000c722800b006a01bc36d86fd20ea3a4c01886e30efe14441e68375006e3de2018c0031c8a06ec0e08030809f13447ba80031c8a362401a800b00020f740278087083601bc36d86e10ec21bf43b6879520ea3a4c0448d6506ca3dbc0548f7908b202b41aa81a3038e15bc3768f6b0b6e098a044c3dd0002106c7ba80031c8a002c7b681d7087a41cc7b7941508f249940448f0702ea144c4d240899ef2169c30d8089001600048b682570bee3dec1ed85e90ad2584c22a8e710925021e0018e4500020edc6fc8197032a3c1c9e08ede809f102c6c4809f118223441b280111ede37e40278086813f143c7ba80031c8a00d40058f6d08a610f403786db0dc21d843ca9073092e3dbca0a84151ef2474c2d18bf0811b45840374087808a3b7a03bc07b00063914005800101e606d4378825711ae01e2034c00b00dd015e1b48f6e80ab03cc231936d26f1013e1ee850f0002012c78381b911ae095c02781b5095a3a4a027cf7500f60f7404480030002013c06380cb1b123d840038765125e3dec7b586b3188a3db418585071aca0ed493295e11019013e22c83d700c6440496e90fd093241cc2838f6c8097000c0cb8e44808b000c0ca8e44807f11647ba403987420e940254037803a00041fe87330c423d840228f7a8067000c72281bf038a00c60348f06805b59ac8a68176801f3624b3586dd0df20452001c001000600cc7b6800f1d2600b47b980ab00624e7401f4031a3d64c54295402d8002000c20587351bf2003c749802d1e0e06449028ede805b06ec0ab85212235003e7ba80030016000401880fb1dbe00e40168f7301161b6c37e8e071eee102c2908735001e3c1a016c0391b1200c407d8edf006e3dbc0198f6d001600b4b3583cf0db63dec37e857d08aa06b201cc0310002045c87d403180723b7c01880fd1e0d00c60198f6d000600040188f770a423dcc055910f007f362401f80da806300e476f8f7500160004703909b0dc200c48868d888063002c0184039a3f64e5c7bb8f7508b6049c01b8f6f0066))) (q (q (ReplayFast.packedGroup 6 0x1c4451d4005802e28ac00b8005001700345474005804e0b8401180170d1e01840058281000a389c40b8073231e333c29f85f11daa18dc83294ab0d9a0292002c023004e01840058281000a18d40118017004e0184039800a800b008c00b802700c20014874800b050201cc2f8918f199d001617086730e9a531c002400b8ce6543499f800b0ba600163a887fb209a005c2d1805f000a2a1a02fc4d10d1e58cc6eb8eb513be017c26e8c0f1975001626887510ff641346eb874d20aa1ac400b868f1daa50d40b6835b014a05a467f81f90009018601382e1004619cc34982eb26c61fdc40187370eaa0bd412f83db05c2169c97b81ab01aa018489385e880c31d2c3d480890116018415c402785c202340568281015e02ac01382ea815f02b400b8072815b15a4339868f015a58cc01b8692815b023417086730da202aea1a85d305c215a4339868f29060a048c79632811b166c00b86730d26200c3aa90e90ce61a4c40187550fee1cdc3ff87c705c20bac2f29363123e4bdc17a81d3039e023438082192a6e0ae4328829b26f215d2054d0652cb102966598200814702fc057819281430b6c8a5404383a6010c9784079a68a1d5403c409f8a5e0b8c14c86750432165409881ef0e721cf46b587c708be15d204ec36b23a5026e10c82ad000102660918a63011e0b2204bd09f22d9024e5fe8ac905c62d1a048c2e900b253ea047c56d02f5000e03e800280ef01dc489408d80ee0602045c0772631022603b86f6810f2a841448a34810b172c3338d6e81073a34416407f801a0ba203ec07d045608dc7c8407d82f23f5a03dc669236101de03b807b001a232a03dc0830ff21ce403d885b00fe01f433995c70db208b4349407d801a22aa03bc0830ff201ec03b912b010a01f403f885b00f619b416785d301061d3c89b82810c4618d444f408580fe216c03d866d01061fe439c95c70db208b4895407780ee1d1c38c885b010a485450a408581061fe403d885b110a44ac40d93fb0e9e2284a868623118501de04187f900f6216c442912b10364fec3a790e92a1a285431188a100ed020e00688550e86216c03e807f24be21fa040c5c5296901ee42d8879117e003443f807d00f620ac0e9885325ee1d3c38a819f0336130c266810d10ca499443040798cce4f3203bc07d00fe230c92f88e080eb16f448e85c080df0754492406980d216542cc89da80d3275c2cf89e280cf3544b10852480c70b8c032405f93b6121c64e405d85122a02006d3610019015e3338b6480ab121428c40538e7e35ec93f4051a4d61ebc8cf804a809f11ec8c5404ba312082a024c67915ed011e6f086530f1d0116aaf90cb1ded010e3c4875525ed01062059162807f1d0c075403d8c7a520a01dc33125f100e61a088c91d3500768de801c806f373c40140359a120b6c5ff40338a72572a018c27900cd00a61448028805b04440e9870a804b55fc78e401da4f60142008c67b069a1192007c00d1a11002e1709482801331444db848b1921001e337821c800736440848dba800300040078f71001200747b683651ee600e400580111b12000c7228035001200747b683651ee6034c03786e30efe003c7b883c91ef23dd40038f0707f20fec2888f77037e00da00ec011003a1b74045401d800639147ba843d002236240078f71060600d47bc82351e7e00043ad832707420e9ca158df8802300241b38f7500223dcc004800f1ee2000c722800b1eda010c18183a3087a0c9c99287590ebe12643ab87951d2a169c7bc80b7092e124c2878455008100461b48009804a00247b780071e0e003c7b880031c8a002c0088f73003a42046c4803501a6023200ec0111ee600947b7800f1ee2143c00e91191bf203341d2966e803b00447b9800f1ee23dbc1e8801d1b11004601280091ede001c783800f1ee2000c722800b005a143c7ba801102ba362404b8df904a245443b38f6d0f2a4a92016c025000e3c1c004800f1ee23dbc18280031c8a002c00090811b1200d47ba80971bf2094404e91510ece1d6c7b6879529be10f41d0849328560012012c0071e0e00240dd800103d63dbc7ba84591eee001c7838009001e3dc41e8850f0a423dcc00e8d8902ba004200ec0071e0e003c7b880031c8a002c01a80d3005a01bc7b686e30efe0fe41d083a51efe37e2008c00700ea3c1a004cf6f1d26371c0078f711ede3a4c004825100063914079800f1ee20c141e8800b00021d8c3b3876f21360e0c9bc81ad2cda3ddc76f8f6b010a242c94992f28013000c7228e93001e3dc47b783d100160e840048f6d074e37e49038d891b8e010c8dc87670ed6426c37180992ad9002674980091ee63dbc0088df9004a003c7b8800b01423dd2008c04900130e840078f71000e3c1c1d283a31bf23dfc7b64007800e00447b9851501ae003c7b883d3000639140048f6d00860c0c1d183f90ef21d74af18f74801300247b7804b00790026008804b1bf2001c7b9851501ae003c7b88001060a00747b68f7508b2153487e8008803b003c7b88305000e00447b9851501ae0f4c1d183f90ef200cc87e854c80131de400440119eea003c7b8808100223db400383d3035600740238d890006391421e830300160da447f8f6e803b001c01d801d00623622019c03f000d00c61b48030803b00ec12b800700660074018c03f1edd) (ReplayFast.packedGroup 6 0xee0008a23004e00ec527801d058a003462d89b1007a1a940424027800200ec527801d058a0034511803f18b62b944d18c5703a61054013403fa2fe000201ec00123161a1405a80cf02bd00ee01d8001001a45fc62d403b94961a8451181d90cce00ec82380a1155100ee2a48a231f6e27644fb80dd1b8900de73582371a8d00a6014894c8057088c11080bd005604ea01ac21912fa259c99e89788067298c58984d91659007634f8000800f12142408a4e8003000493e80068003024406d801d00020b6c030401d800a001a000c6a10166027c0008667000e00840488037229619dc88381cd102a565c04a400f817a431a003c007003a027c01d8033014a19a4061800d001e1a8401a906e807700ec04f80070092288c00680750512014c01e8029226e174c320877d0e9e00fcaf040498122001c00680b71c6a1d3c057912680770034046803b003a01d405d803d9446027c0038053015a0a2401e80288077023404f86690116175c01d80490102206c9fd80588093029c01dc08b0cd2024404f80070051007604e80db000e024435088a1013e19a43ea874f00c23c5c04a4007800e003405f80b3015622840458061012a024406580490075001e0068007009e00042e3808d00ba00dc0448061011602bc47d801d078102260458007012a018401b80910196078202ec04f0171001e02780b9001a013c00085c7011a2e4c06280070a5e018404580c700760a6435582191cc607bc39c84d1093e0222027d689009e026a01ac03500b9037626884d50111013e048800d0116013c06280af2679013e30d80bf0b964fc40004021a4fa0084929842501b90086027809f0002031433380050166036c350802081bb04840be40db801a022a010c7ef0f7647ac18e802080bf199c61584cf1e0a017a023c48509b20b8402340d78b2a2bea011c023089903562cc8be881a70344594859f163903462cc8595164100761c7801c819f13a400e40b5885a007204bd3dd012d028e05a80a2809b11f4262804c819b11f410a409f899e027c00284cd0139032e0ec8090819316545584099a312026406440a982c204da04cc41501ce1a7c8d4836b22fe46241b4926d001a0b14879813703d2006411082e9015218d42ca90eb1562562404c40a985d22abc75e8e6b201a406c8028f2d087a02a2064d17f082a22fc1b480e7001a43cc09b801904420ba424e8635013243acac4400180022a3201ac0010069003e000800e818f0004aa840c580022a52061c0010f2502fe0008670817700044e240b980021fa205bc001173902ce00091e0815f00044a440ad80025572055c001291102a600091f4814f00045a540a580022ffa04fc001148d02760008a588137000454f409580022a0a048c001146502360008a9a81170004551407580023222030c001143901760008b9880b3000455b405380022d8201dc001140d00de0008a6880670004642402589a2148a011c4270039005e02e8a2880030004012800d293a005c019802314022a4c516803724ad008e029811d0046003478880908067005c00080530046009401888a1006628045168a7d14a60b849ec403195260a24516401780a6047401281f70136005c00091690fee4154012802300a60474106800d293a006c78880588037281414489f2802f00048b488030eaa1ffc369859b00a604741048017003600c450289f30bb24f9c3168133268900c68b488030eaa28144f987ad13f9006e029811d0412005c8b488030eaa22844f9945113f900060068a0900a604741048025001a00044508087152e005e2cd8219227245a2000c00d00a604741048025004607dc10680750a7259f4a4e85a7002e1a3c018813d003600ec030859b043245a400087ff10020ac439487b3047208ec04380d10c36157c78892f51a3237ec1038f9714b61b742e88a35150a24ec1d7809480c3009454b403b91921852018c0250d1e0b1c0008219152d00960298023023a4fc401d92f90062008cb3e8075023a083401d893900c210bcadf800d004a14fc23a808b0c0a181c1568771051e230404e808d0f9e22ec8cf852a811b2abc7f1408b804601d4b3e803b023a083449c8061085e4be418e95bf004a57842c48367023a0834006828f216a07f443982ef0e450096012802280b353ec02c82d3216a09fc35b40899ace007203ac20f0239006e00d805a80df003451a4053802e01d201cc11125e212040a9401fa312298a002c0531cfa01bc00b927b237a0034002800d237a0cdc47693f1235a1a34106820f0072232400f82450632420a037c5591cfa49ec8de800d0a06047c163806f03d23c8a002c005093605b45888afb158a07640b24015802a029c87940318a7200c203ac00513fd018613e80a8806301d4018824b2155009e7dd8522803b00748c4802714de27ec0068a790cce0074538917f14ba027c509405f8b9e411a00ec01d14ed009e00e926d14ed007600b801d000a2c2200ec05f14ea009c006801d14f219b43508e370b96284c53793f114e2018c4fd401d801a0072013c31700c20c5c013800d14f21a840c28dd1021e005c2cd805f1971009e01386ad00c3003453c866d0d4229d49e98a3a804f009c02fc05f004500760808317003a293202fc539001a29e44508dab021e017c2cd8a7080bf44ac401875513f6289c8748a6c804f)) (q (ReplayFast.packedGroup 6 0xb8402a402b807a36d49d68d8b045201246be40038106143c006804500d60ba40ce80650006013c6b885131b6600fcb104003808a0034041850f05d200f401f802b000501c60068045139a01c44c64083807e020a045c00d008a26444f382e112e9020e03580090103003c02cc03d082a01642914009801a011401e80610102002424089cd00e301d44ea400980760114040800d007a002464c8a6300e22be2040c017131901ee43a8a150532454c70e4079807600040bf8a7a80eb00ec4e5807112e101ce01d89b712da01c62ca8018809b19dc26c804d019a432418e83f1103a0dbc3c6821280d701ac006803d00fe12746d8406b807636ec006807f019236c2033c01912f1000e040800280cb020404c40078102001a02bc08100ad0026040800880c30204527405b8102016a02ec081128901560408ae480a302045114041810226a201bc081136100d604089a6806702044b540318102294a017c08115d5009e0408c7c804b020462d4023801a00fc6504019800a086417093fb13d220743288d56802702042738221003200bc1a49194801f003400780450046253409582e90d4e0a3c012801302ce257c4a7894b12c63f042cf82f52902175c4ad875500650096011800d008a003c09582e9051e046401e93aa80470a3c01e800d05d20114007812b129a008c012803513ce278c4ba8289289e52047e086d913c2174c0388068804b00341748045001e04ac0b38f6280470114007800d133226544b380651321003e0078111003d008601e89890445007e0408024802f020451184811449003e0078021001a0a3c00b803f007a008c01380d3003e04a401884811caa025c750403181020a3c09e80311c36581c4398e5080630a3c09e8053012e3a2c018810b010500c688782351aa5007e2cc801e804f395c7eb80971d4a051c0a48f15221e368a011c081007a00fc0108d5500e602c401884810b22009c73b401781020a3c010805b002e288c0378023297a00fc512808b083e05fc00d862500a9008e0408a2300462f7c2458fd7007a0352011c0811446167c514848b1fad005e006828f0042005c0438a8f0102016c2cf8d210109005e0408021004600dc2e5866900b6010400b81db0121010604085cb0cd2016c020821f13f9010604085cb0cd21a8402d81db28fd00de4ff82e1267a00f45434023810200845288081149e076c350805b00f10086040828f001e003401f8021144628942408023010e00f45fc85991fad008e040803f004228945118481001e04f44f981290046377c3c087371252282a011c081144600fc02d84cb00a200f45d380670b323b2a010c00f0512008401f828f001e003401b89f90cf2008a01bc00d001e0a3c0108677004500ce04092190f5e51e452a807b1485008e04086a105d22abc17a8fc11ca2347ca41874f00a6175c30e87d524321ebc6064021807e00340438a0914d62abc6b68a1e801f0034174800f051e00840db802300a6443c77f8f0d04663cb2011ce511cd638ec11980951c85008608c8053006e3942007c4a315d254d2000c5d3286a174c002803d0d6200fc31a96570c660554531800104e2003c24e800501de136453e401b8036174c002803d0d622acc24e8ac70c6a18cc14091370e9a4154358806100ba19ac20a80332189006e002801b007a2ca200dc28f0d620ba4002801b004200f424e4021804200f458e40218b3e3f02002c0410ba600fc2ef8005008a00843198635286a03b401140218ad2008401f9613014616ec2a28362804300ec2b48b1f256625dc2ca944515ba00fc57f803b163e18cca1a8409162a0084242826115dd01062ec80051409008e2e986350d6205548da826f001e023c3598f8a800b00142ec8a31000a177c01d804117d6199c29782190b2a1ac45a380930532008a020c6b10ba615a4b2b9435007e00ec02081550d66032400782191f2501062b485d32cae055431a826d04e216fcb09808e800b0b842ef85d90d42011401d80750136257c54c809d000a295c0358041150101ae0ed806a813b01144af8667148a20bc2a0409b80ea0b842e9856904321654b2b86350c663e0c07691b480eb00ec2e980750c6a0a044118a1680eb00ec2ec8a8a804719d435082bb0e721cf43f587c7083a15d41a58075144a1184211841f08ae288c7658097004501d603a84d103dd000e0fe8003013304ac439848b10e902060138080803b02a400e409782b6007204ad16b00390246350947f22960b8400d406b940a01ac6e280dd14cd023626c8874811702c426c94bc811301140f4402180420d8c8d284290895000604c800080a30144000404b80960002040c6bd000101d69f2800080c31a64000405d8d0a000202cc00122fe2eda029c2b10039007e000917f003d013e074809680930ab400e403da3120002013c2af003900965118027004a293c01e8ee513ed00f6006803d008b22fc000403d95ea288c0128a4f004e26c46a68b62804b003452d8001001a009c5118677007a0074162896b03a621cc000918915da288c17b933d0e9a2bc482a8415004a431201ec001003a0b144a98001004e462451182e103a604a497b80450ea21cec15c821916b9009e013805b098600f452540278002009c8bf8c51007749b400040278002007416286671446009c2e5828900761a8410f808512d5) (q (ReplayFast.packedGroup 5 0x40068087004d0046000802b003e11f4000806f001a076c504800308aa0074022821902523a5c0108e86800b000c8af944501ca4722000c01f0a1e016c009801b001e00940028675008a00a400084d9083e4324233881b103a207c2ca87830f1a1f143d9928d002203042b9851b12ce085c0e881dd00ed00a6012803f002628942ca801913f10096007803f003e0094000803d14c5009601e8045007e006c287805b14c6022c78292888037007c245847d007a00fc5318a25008a01ca009c013003600ec0228972803700ec009801f003605fc01f8afa802700fc0128029008e00f40098a62805300ec00f8a25007a05fc0028be8804b00ec022895a802f01b4001c03d0005002e03c8c9080070204001800b002e003c01f8a63006200045f0804316250006000817e802f000c0058017008a00ec02d805d1322275c4f185cb0051005e0228003007e298c00589cd0082000401740038016000c0028045002e00cc01a805900e2009401f802f00e6289201ac045006a00dc0338994806b00ec02286b1131e276c46f933c805f131401740338076011400b800b000a01a42ca803f00b2263c01a89b700b601d4017c47d0099005e01d800b0006005c019803f00b200e42ca80d700f200ba01cc0030016005c01980592cae00fc02286b100720ba404b8d512c42012c0a58f2d00923cea025c6b11cd639e4024c08d0e4500e60018039044e0124121805306250126001803300b2022201cc03f00723a640a48f908073011404b8d511c92052c7854033807603440198a05006f19d400285cb006e4a443ef87e10f721f140b792bc806f08ac118928a806700ec3588ac516422ac499e40178016000c00b8033006e086400280c10f8a1f8451885cb251608c494840338076000c0058017006e2fb40318b42802f002c001803f2cae00dc00b8032806f086400293fb05c2006440e8821046e1cec3aa82b9028a0bea019c0450432004c51281290065004e01d8219000a4fec1708019103a165439d8a6102520ae2005c013001500ce03e8e9721d604e2005c03b0015004e003800d008a14bc2ca801f006626645678013007e0444512878700722ebc0259610806700ac006801f0066074c01f803914d500ce0068a08805700340228962804f00345048823143d004e4cc803f002d001e006802717f201144f38b2d03a600e401f8a62800700ec01e800700fe003c01f915f00264eac00181fc804b00340228051006e010400c8032800f0034174806b0106143c006804500ca00aa001c03b0006020c006804500d600f401f800711be022c2ca80d912da11f401940078a1e001c2458017004a) (ReplayFast.packedGroup 3 0x3c450803b003e0114001800d000a0004561898d007e289420f8be70cf21a845ef803d17c214bc03d4005800600ec02b4003807a0004004800d150a003c00080090022018401f80030076000400540038002005c0038003000a0024008806100b6165400c801b15ad00460008070800f001c004c8a1001d001e01d8001008a001c350805b199e2c4c4e6805f000a021466b40038002000c0228015007e341c0044001807a00440008006802300ec00b8001003e143c02d8045001a0044009803f000a008c4e08a25183a122c00dc3210059004e000800d146a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31577 : (runProg 6 (evenMask 217) (s31577,get4 s31577 0) p31577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h91 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s31577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5217 u22 22) u86 86) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2057 100),(R Z5651 u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2860,(R Z6990 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4252 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R Z5295 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2246,Z5784,Z2246,Z2246⟩,⟨(R u121 Z3045 121),Z7185,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z5478 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z5868,Z2446,Z2446⟩,⟨Z3425,(R Z7407 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4816 u93 93),Z625,Z625⟩,⟨Z1893,(R Z5571 u93 93),Z1893,Z1893⟩,⟨Z2658,(R Z6802 u108 108),Z2658,Z2658⟩,⟨Z3707,Z7602,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7796 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5236 u22 22) u86 86) u96 96),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2089 57),Z5727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2884,Z7048,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z314 7),(R Z4360 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5311 u22 22) u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2310,Z5806,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7244 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u90 Z482 90),Z4652,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1729,(R Z5496 u91 91),Z1729,Z1729⟩,⟨Z2489,(R Z6527 u116 116),Z2489,Z2489⟩,⟨Z3472,(R (R Z7449 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4857,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1924,(R Z5600 u96 96),Z1924,Z1924⟩,⟨(R u20 Z2681 20),(R Z6835 u108 108),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3739,(R Z7671 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R Z7848 u116 116),(R u1 Z43 1)⟩,⟨Z1038,(R (R Z5263 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨(R u57 Z2937 57),(R Z7080 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),(R (R Z5435 u91 91) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2356 62),Z5829,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z548,Z4722,Z548,Z548⟩,⟨Z1755,(R (R Z5514 u93 93) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6732,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7497 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),Z4875,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5616 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6886,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3784,(R Z7703 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4215 u22 22) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5279 u22 22) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z5765,Z2204,Z2204⟩,⟨(R u121 Z2963 121),Z7137,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4459 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1560,(R Z5462 u91 91),Z1560,Z1560⟩,⟨Z2423,Z5850,Z2423,Z2423⟩,⟨Z3355,Z7323,Z3355,Z3355⟩⟩,⟨⟨Z580,(R (R Z4782 u22 22) u86 86),Z580,Z580⟩,⟨Z1805,(R Z5549 u93 93),Z1805,Z1805⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6766,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3642,(R Z7578 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z791,Z4894,Z791,Z791⟩,⟨(R u71 Z2012 71),(R Z5633 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,Z6918,Z2838,Z2838⟩,⟨Z3828,(R Z7736 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R Z7778 u108 108),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5221 u22 22) u86 86) u91 91),Z864,Z864⟩,⟨(R u100 Z2062 100),Z5711,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2865,(R (R Z6997 u28 28) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4320 u91 91) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1200 20),(R (R Z5299 u22 22) u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2254,Z5788,Z2254,Z2254⟩,⟨(R u121 Z3056 121),(R Z7200 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4596,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5482 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z5872,Z2451,Z2451⟩,⟨Z3437,(R Z7419 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4825 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1900,(R Z5575 u93 93),Z1900,Z1900⟩,⟨(R Z2662 u116 116),(R Z6808 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3715,(R Z7614 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3982 u22 22) u86 86),Z7826,(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2117 121),Z5732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2899 u64 64),Z7055,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4366 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5421 u91 91) u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2320,Z5812,Z2320,Z2320⟩,⟨(R u62 Z3181 62),(R Z7248 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z503,Z4683,Z503,Z503⟩,⟨(R Z1735 u36 36),(R Z5500 u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6553 u28 28) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3512,Z7456,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),Z4863,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1934,(R Z5604 u96 96),Z1934,Z1934⟩,⟨Z2723,(R (R Z6844 u28 28) u108 108),Z2723,Z2723⟩,⟨Z3756,(R (R Z7683 u108 108) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z5267 u22 22) u86 86),Z1049,Z1049⟩,⟨Z2171,Z5749,Z2171,Z2171⟩,⟨(R u57 Z2941 57),(R Z7105 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4418 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R (R Z5439 u91 91) u96 96),Z1461,Z1461⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5835,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3319,Z7286,Z3319,Z3319⟩⟩,⟨⟨Z555,Z4732,Z555,Z555⟩,⟨Z1763,(R (R Z5518 u93 93) u96 96),Z1763,Z1763⟩,⟨Z2560,(R Z6744 u108 108),Z2560,Z2560⟩,⟨Z3596,(R Z7518 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),Z4882,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z5620 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),Z6890,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3795,Z7715,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4226 u22 22) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5283 u22 22) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,Z5769,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7142,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4468 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5466 u91 91),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2428,Z5856,Z2428,Z2428⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩,⟨⟨Z589,(R Z4802 u91 91),Z589,Z589⟩,⟨(R u100 Z1851 100),(R Z5555 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,Z6779,Z2613,Z2613⟩,⟨Z3649,(R Z7586 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4898,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u71 Z2019 71),(R Z5638 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z6923,Z2848,Z2848⟩,⟨Z3833,(R Z7743 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7783 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5226 u22 22) u86 86) u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2070,Z5715,Z2070,Z2070⟩,⟨Z2872,Z7006,Z2872,Z2872⟩⟩,⟨⟨(R Z295 u78 78),(R Z4334 u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5303 u22 22) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2264 u36 36),Z5796,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3092 u64 64),Z7216,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4616,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1698 65),(R Z5488 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z6333 u108 108),Z2459,Z2459⟩,⟨Z3447,Z7439,Z3447,Z3447⟩⟩,⟨⟨(R u14 Z654 14),(R Z4833 u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1909,(R Z5579 u93 93),Z1909,Z1909⟩,⟨Z2667,(R Z6814 u108 108),Z2667,Z2667⟩,⟨Z3725,(R (R Z7628 u108 108) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u93 93),Z7831,(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2914,(R Z7064 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z324 71),(R Z4380 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1328 90),(R (R Z5425 u91 91) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2339,Z5817,Z2339,Z2339⟩,⟨Z3211,(R (R Z7255 u28 28) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z519,Z4696,Z519,Z519⟩,⟨(R u100 Z1741 100),(R Z5504 u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6589,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7472 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4867,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1942,(R Z5608 u96 96),Z1942,Z1942⟩,⟨Z2741,(R Z6852 u108 108),Z2741,Z2741⟩,⟨Z3760,(R Z7692 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4194 u22 22) u86 86) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5271 u22 22) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5755,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z7119,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4432 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R Z5454 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z5840,Z2401,Z2401⟩,⟨Z3333,Z7294,Z3333,Z3333⟩⟩,⟨⟨Z564,(R (R Z4773 u22 22) u86 86),Z564,Z564⟩,⟨(R Z1788 u36 36),(R Z5539 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2576,Z6751,Z2576,Z2576⟩,⟨Z3616,(R (R Z7527 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z768,Z4886,Z768,Z768⟩,⟨(R u7 Z1990 7),(R Z5624 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2795 u22 22),Z6894,(R Z2795 u22 22),(R Z2795 u22 22)⟩,⟨Z3806,(R Z7723 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4236 u22 22) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1163 71),(R (R Z5287 u22 22) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2236 u108 108),Z5774,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3021 57),(R Z7163 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4546,Z387,Z387⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5470 u91 91),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2434,Z5860,Z2434,Z2434⟩,⟨Z3385,(R Z7356 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z596 u108 108),(R Z4806 u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5559 u93 93),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2632,Z6784,Z2632,Z2632⟩,⟨Z3665,(R Z7591 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R (R (R Z5208 u22 22) u86 86) u91 91) u93 93),Z811,Z811⟩,⟨Z2030,(R Z5642 u96 96),Z2030,Z2030⟩,⟨Z2852,Z6934,Z2852,Z2852⟩,⟨Z3840,(R Z7754 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7791 u108 108),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z2075 100),Z5722,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2877,Z7038,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z304 7),(R Z4344 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5307 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z5801,Z2295,Z2295⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7225 u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z470,Z4640,Z470,Z470⟩,⟨(R u65 Z1704 65),(R Z5492 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),(R Z6443 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z7444 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z670 14),(R Z4837 u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1920,(R Z5584 u93 93),Z1920,Z1920⟩,⟨(R u20 Z2673 20),Z6820,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3733,(R Z7649 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R Z7839 u108 108),(R u1 Z39 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5259 u22 22) u86 86),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7072 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4392 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),(R (R Z5430 u91 91) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3234 u64 64),(R Z7261 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4706,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u100 Z1750 100),(R (R Z5510 u93 93) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2538 121),Z6716,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7485 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),Z4871,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,(R Z5612 u96 96),Z1957,Z1957⟩,⟨Z2764,Z6868,Z2764,Z2764⟩,⟨Z3776,Z7697,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4202 u22 22) u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5275 u22 22) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4441 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1556,(R Z5458 u91 91),Z1556,Z1556⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨Z3341,(R Z7303 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z574,(R (R Z4777 u22 22) u86 86),Z574,Z574⟩,⟨(R u100 Z1794 100),(R Z5543 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2585,Z6758,Z2585,Z2585⟩,⟨Z3632,(R Z7568 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u14 Z774 14),Z4890,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u7 Z1996 7),(R Z5629 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z6898,Z2830,Z2830⟩,⟨Z3823,(R Z7729 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4247 u22 22) u86 86),Z194,Z194⟩,⟨(R u71 Z1171 71),(R (R Z5291 u22 22) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2240 u108 108),Z5780,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3031 57),(R Z7170 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5474 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2440,Z5864,Z2440,Z2440⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩,⟨⟨(R u14 Z602 14),(R Z4810 u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1871,(R Z5565 u93 93),Z1871,Z1871⟩,⟨Z2652,Z6795,Z2652,Z2652⟩,⟨Z3691,(R (R Z7595 u28 28) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5213 u22 22) u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u36 36),(R Z5646 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2856,(R Z6961 u28 28),Z2856,Z2856⟩,⟨Z3859,(R Z7760 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7772 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5218 u22 22) u86 86) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2058,(R Z5652 u96 96),Z2058,Z2058⟩,⟨Z2862,Z6991,Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4314 u91 91) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1187 20),(R (R Z5296 u22 22) u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2248,Z5785,Z2248,Z2248⟩,⟨(R u121 Z3046 121),Z7191,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),(R Z5479 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,Z5869,Z2448,Z2448⟩,⟨Z3427,(R Z7409 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z638,(R Z4817 u93 93),Z638,Z638⟩,⟨Z1894,(R Z5572 u93 93),Z1894,Z1894⟩,⟨Z2659,(R Z6804 u116 116),Z2659,Z2659⟩,⟨Z3708,(R Z7603 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3918 u93 93),(R Z7819 u108 108),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5237 u22 22) u86 86) u96 96),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z5729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2885,(R Z7049 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z315 7),(R Z4361 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1316 90),(R (R Z5312 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2313,Z5808,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7245,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4664,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1732,(R Z5497 u91 91),Z1732,Z1732⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6533 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z705,Z4859,Z705,Z705⟩,⟨Z1925,(R Z5601 u96 96),Z1925,Z1925⟩,⟨(R u20 Z2684 20),(R Z6837 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3750,(R Z7674 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R (R Z7851 u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z1041,(R (R Z5264 u22 22) u86 86),Z1041,Z1041⟩,⟨Z2159,Z5746,Z2159,Z2159⟩,⟨(R u57 Z2938 57),Z7086,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4411 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1367,(R (R Z5436 u91 91) u96 96),Z1367,Z1367⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5830,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7279 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z550,Z4724,Z550,Z550⟩,⟨Z1756,(R (R Z5515 u93 93) u96 96),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7499 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),Z4876,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5617 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6887,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3786,Z7704,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4216 u22 22) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5280 u22 22) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5766,Z2207,Z2207⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7139,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4460 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1566,(R Z5463 u91 91),Z1566,Z1566⟩,⟨Z2425,Z5852,Z2425,Z2425⟩,⟨Z3359,Z7325,Z3359,Z3359⟩⟩,⟨⟨Z583,(R (R Z4783 u22 22) u86 86),Z583,Z583⟩,⟨Z1817,(R Z5550 u93 93),Z1817,Z1817⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6769 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3644,Z7579,Z3644,Z3644⟩⟩,⟨⟨Z802,Z4895,Z802,Z802⟩,⟨(R u71 Z2013 71),(R Z5634 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2839,Z6919,Z2839,Z2839⟩,⟨Z3829,(R (R Z7737 u28 28) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,Z7779,(R u1 Z14 1)⟩,⟨(R u20 Z868 20),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z2067 100),Z5712,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2866,(R (R Z6999 u28 28) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u14 Z265 14),(R Z4330 u91 91),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1206 u22 22),(R (R Z5300 u22 22) u86 86),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2255,Z5789,Z2255,Z2255⟩,⟨(R u121 Z3058 121),Z7204,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4610,Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z5485 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,Z6031,Z2452,Z2452⟩,⟨Z3439,(R Z7421 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4830 u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1902,(R Z5576 u93 93),Z1902,Z1902⟩,⟨(R Z2663 u116 116),Z6809,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3983 u22 22) u86 86),(R (R Z7828 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2119 121),Z5733,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2900 u64 64),Z7056,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4367 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1322 90),(R (R Z5422 u91 91) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2332,Z5814,Z2332,Z2332⟩,⟨(R u62 Z3188 62),(R Z7251 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z514,Z4684,Z514,Z514⟩,⟨(R Z1736 u36 36),(R Z5501 u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z6555 u28 28) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3517,(R Z7457 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z4864,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R Z5605 u96 96),Z1937,Z1937⟩,⟨Z2726,(R (R Z6846 u28 28) u116 116),Z2726,Z2726⟩,⟨Z3757,(R Z7684 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1062,(R (R Z5268 u22 22) u86 86),Z1062,Z1062⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5750,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2942 57),Z7113,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4419 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R (R Z5440 u91 91) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z5836,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3323,(R (R Z7288 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z557,(R (R (R Z4769 u22 22) u86 86) u91 91),Z557,Z557⟩,⟨Z1765,(R (R Z5519 u93 93) u96 96),Z1765,Z1765⟩,⟨Z2561,(R Z6746 u116 116),Z2561,Z2561⟩,⟨Z3613,(R Z7520 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),Z4883,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),(R Z5621 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),(R Z6891 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3801,(R Z7716 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4228 u22 22) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5284 u22 22) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2232,Z5770,Z2232,Z2232⟩,⟨Z3018,(R Z7143 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),Z4516,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R Z5467 u91 91),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2430,Z5857,Z2430,Z2430⟩,⟨Z3380,(R Z7343 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z593,(R Z4803 u91 91),Z593,Z593⟩,⟨(R u100 Z1857 100),(R Z5556 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2619,Z6780,Z2619,Z2619⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4899,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z2021 71),(R Z5639 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2849,(R Z6928 u108 108),Z2849,Z2849⟩,⟨Z3835,(R Z7749 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7787 u108 108),(R u65 Z19 65)⟩,⟨Z917,(R (R (R Z5227 u22 22) u86 86) u93 93),Z917,Z917⟩,⟨Z2071,Z5716,Z2071,Z2071⟩,⟨Z2873,Z7030,Z2873,Z2873⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4336 u91 91),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5304 u22 22) u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2266 u36 36),Z5797,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z458 14),Z4624,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u65 Z1700 65),(R Z5489 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z6341 u116 116),Z2461,Z2461⟩,⟨Z3451,(R Z7440 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z656 14),(R Z4834 u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1911,(R Z5580 u93 93),Z1911,Z1911⟩,⟨Z2668,Z6815,Z2668,Z2668⟩,⟨Z3727,(R Z7630 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3997 u96 96),(R Z7832 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2126 121),Z5738,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7068,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4382 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5426 u91 91) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5818,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3231,(R Z7256 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z540 u91 91),Z4700,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1743,(R Z5506 u91 91),Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z6595 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z7475 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),Z4868,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1943,(R Z5609 u96 96),Z1943,Z1943⟩,⟨Z2757,Z6853,Z2757,Z2757⟩,⟨Z3762,(R (R Z7693 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4195 u22 22) u86 86) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5272 u22 22) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5756,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2947 57),Z7123,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4434 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z5455 u91 91),Z1553,Z1553⟩,⟨Z2402,Z5841,Z2402,Z2402⟩,⟨Z3335,Z7295,Z3335,Z3335⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4774 u22 22) u86 86),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1789 u36 36),(R Z5540 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2579,Z6753,Z2579,Z2579⟩,⟨Z3618,(R (R Z7529 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u14 Z770 14),Z4887,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u7 Z1992 7),(R Z5625 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6895,Z2825,Z2825⟩,⟨Z3811,(R Z7725 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4240 u22 22) u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u71 Z1165 71),(R (R Z5288 u22 22) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2237 u108 108),Z5776,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3022 57),(R Z7165 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4552,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,(R Z5471 u91 91),Z1614,Z1614⟩,⟨Z2435,Z5861,Z2435,Z2435⟩,⟨Z3386,(R Z7357 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z597 u108 108),(R Z4807 u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5560 u93 93),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2635,(R Z6789 u108 108),Z2635,Z2635⟩,⟨Z3670,(R Z7592 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5209 u22 22) u86 86) u91 91) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2038,(R Z5643 u96 96),Z2038,Z2038⟩,⟨Z2853,(R Z6936 u28 28),Z2853,Z2853⟩,⟨Z3841,(R (R Z7755 u28 28) u108 108),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R (R Z7792 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z943,(R (R (R Z5232 u22 22) u86 86) u93 93),Z943,Z943⟩,⟨Z2080,Z5723,Z2080,Z2080⟩,⟨Z2878,Z7042,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z305 7),(R Z4348 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R (R Z5308 u22 22) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2297,Z5802,Z2297,Z2297⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7238 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4644,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1706,(R Z5493 u91 91),Z1706,Z1706⟩,⟨(R Z2477 u64 64),(R Z6493 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z7446 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4850,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1921,(R Z5585 u93 93),Z1921,Z1921⟩,⟨(R u20 Z2675 20),Z6822,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3735,Z7655,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R (R Z7844 u108 108) u116 116),(R u1 Z40 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5260 u22 22) u86 86),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2147,Z5742,Z2147,Z2147⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7073,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4396 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R Z5432 u91 91) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z5825,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,Z7262,Z3254,Z3254⟩⟩,⟨⟨(R Z545 u91 91),Z4708,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u100 Z1752 100),(R (R Z5511 u93 93) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),Z6718,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7486 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),Z4872,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1963,(R Z5613 u96 96),Z1963,Z1963⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6879 u108 108) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3778,Z7700,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4203 u22 22) u86 86) u96 96),Z87,Z87⟩,⟨(R u7 Z1135 7),(R (R Z5276 u22 22) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5760,Z2196,Z2196⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4444 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,(R Z5459 u91 91),Z1557,Z1557⟩,⟨Z2408,Z5846,Z2408,Z2408⟩,⟨Z3351,(R Z7305 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z575,(R (R Z4778 u22 22) u86 86),Z575,Z575⟩,⟨(R u100 Z1796 100),(R Z5544 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2586,(R Z6760 u108 108),Z2586,Z2586⟩,⟨Z3633,Z7569,Z3633,Z3633⟩⟩,⟨⟨Z777,Z4891,Z777,Z777⟩,⟨(R u7 Z1997 7),(R Z5630 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,(R Z6899 u116 116),Z2832,Z2832⟩,⟨Z3824,(R Z7733 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4248 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5292 u22 22) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨(R u57 Z3032 57),Z7173,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4577,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5475 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2441,Z5865,Z2441,Z2441⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩,⟨⟨(R u14 Z603 14),(R Z4811 u91 91),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1874,(R Z5566 u93 93),Z1874,Z1874⟩,⟨Z2655,(R Z6796 u28 28),Z2655,Z2655⟩,⟨Z3692,(R Z7596 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5214 u22 22) u86 86) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2053 u36 36),(R Z5648 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2857,(R Z6969 u116 116),Z2857,Z2857⟩,⟨Z3860,(R (R Z7761 u28 28) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7774 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5219 u22 22) u86 86) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2059,Z5709,Z2059,Z2059⟩,⟨Z2863,(R Z6992 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4315 u91 91) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,(R (R Z5297 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2249,Z5786,Z2249,Z2249⟩,⟨(R u121 Z3047 121),(R Z7192 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4586,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z5480 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z5870,Z2449,Z2449⟩,⟨Z3428,Z7412,Z3428,Z3428⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4818 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1897,(R Z5573 u93 93),Z1897,Z1897⟩,⟨(R Z2660 u116 116),Z6806,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,Z7604,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3922 u96 96),Z7822,(R u65 Z28 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5238 u22 22) u86 86) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2112 121),Z5730,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,(R Z7051 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),(R Z4364 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2316,Z5809,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7246 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4668,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1733 u36 36),(R Z5498 u91 91),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6535 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3503,(R (R Z7451 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z4861,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z5602 u96 96),Z1928,Z1928⟩,⟨(R Z2687 u36 36),(R Z6839 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3753,(R Z7680 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R Z7852 u116 116),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R (R Z5265 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2161,Z5747,Z2161,Z2161⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4412 u93 93),Z334,Z334⟩,⟨(R u90 Z1436 90),(R (R Z5437 u91 91) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 Z2360 62),Z5832,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7281 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z551,Z4726,Z551,Z551⟩,⟨Z1757,(R (R Z5516 u93 93) u96 96),Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z6738 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R Z7512 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),Z4879,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5618 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z6888,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3787,Z7713,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4223 u22 22) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5281 u22 22) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z5767,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7140,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4462 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1571,(R Z5464 u91 91),Z1571,Z1571⟩,⟨Z2426,Z5854,Z2426,Z2426⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨Z584,(R (R Z4799 u91 91) u93 93),Z584,Z584⟩,⟨(R u100 Z1845 100),(R Z5552 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6770,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3645,Z7581,Z3645,Z3645⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4896,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u71 Z2016 71),(R Z5636 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2842,Z6920,Z2842,Z2842⟩,⟨Z3830,(R (R Z7739 u28 28) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z7780 u116 116),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2068 100),Z5713,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2868,Z7003,Z2868,Z2868⟩⟩,⟨⟨(R Z270 u22 22),(R Z4332 u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5301 u22 22) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2258,Z5790,Z2258,Z2258⟩,⟨(R Z3069 u91 91),(R Z7211 u108 108),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z440,Z4612,Z440,Z440⟩,⟨(R u65 Z1694 65),(R Z5486 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,Z6173,Z2453,Z2453⟩,⟨Z3443,Z7435,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R Z4831 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1903,(R Z5577 u93 93),Z1903,Z1903⟩,⟨(R Z2664 u116 116),Z6811,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3719,Z7622,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u91 91),(R Z7829 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5242 u22 22) u86 86) u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2121 121),Z5734,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2903 u64 64),(R Z7058 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4368 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5423 u91 91) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2334,Z5815,Z2334,Z2334⟩,⟨(R u62 Z3191 62),(R Z7252 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z515,Z4688,Z515,Z515⟩,⟨(R Z1738 u36 36),(R Z5502 u91 91),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2507,(R (R Z6563 u28 28) u116 116),Z2507,Z2507⟩,⟨Z3519,(R Z7459 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4865,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1939,(R Z5606 u96 96),Z1939,Z1939⟩,⟨Z2735,Z6849,Z2735,Z2735⟩,⟨Z3758,(R Z7688 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5269 u22 22) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5751,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2943 57),(R Z7116 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4420 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R (R Z5441 u91 91) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5837,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3326,(R Z7289 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z559,(R (R (R Z4770 u22 22) u86 86) u93 93),Z559,Z559⟩,⟨Z1782,(R Z5534 u93 93),Z1782,Z1782⟩,⟨Z2563,Z6749,Z2563,Z2563⟩,⟨Z3614,(R Z7522 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z758,Z4884,Z758,Z758⟩,⟨(R u7 Z1986 7),(R Z5622 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),Z6892,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3803,Z7717,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4232 u22 22) u86 86),Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R Z5285 u22 22) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨(R u57 Z3019 57),Z7153,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4524,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5468 u91 91),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2431,Z5858,Z2431,Z2431⟩,⟨Z3382,(R Z7351 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),(R Z4804 u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5557 u93 93),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2620,Z6782,Z2620,Z2620⟩,⟨Z3661,(R Z7589 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z809 u96 96),Z4900,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2022 71),(R Z5640 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,Z6932,Z2850,Z2850⟩,⟨Z3837,(R (R Z7752 u28 28) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7789 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z2073 100),Z5718,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2874,(R Z7036 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4338 u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5305 u22 22) u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2267 u36 36),Z5799,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7218,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),Z4628,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1701 65),(R Z5490 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6409 u28 28),Z2463,Z2463⟩,⟨Z3452,(R Z7442 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z657 14),(R Z4835 u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1914,(R Z5582 u93 93),Z1914,Z1914⟩,⟨(R u20 Z2670 20),(R Z6816 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3729,Z7631,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,Z7836,(R u1 Z37 1)⟩,⟨(R u20 Z986 20),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2128 121),Z5739,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7069,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4384 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5428 u91 91) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5819,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3232 u64 64),Z7258,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z541,Z4702,Z541,Z541⟩,⟨Z1746,(R Z5507 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2522 57),Z6713,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,Z7482,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1951,(R Z5610 u96 96),Z1951,Z1951⟩,⟨Z2758,(R Z6854 u116 116),Z2758,Z2758⟩,⟨Z3763,(R (R Z7695 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4199 u22 22) u86 86) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u93 93),(R (R Z5273 u22 22) u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2189,Z5757,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7124 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4436 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R Z5456 u91 91),Z1554,Z1554⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4775 u22 22) u86 86),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1790 u36 36),(R Z5541 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2581,(R Z6754 u28 28),Z2581,Z2581⟩,⟨Z3619,(R Z7535 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z771 14),Z4888,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u7 Z1993 7),(R Z5626 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6896,Z2826,Z2826⟩,⟨Z3818,Z7726,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4244 u22 22) u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1167 71),(R (R Z5289 u22 22) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2238 u108 108),Z5777,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3029 57),Z7166,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4556,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5472 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z5862,Z2437,Z2437⟩,⟨Z3388,(R (R Z7358 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z598 u108 108),(R Z4808 u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5563 u93 93),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2637,(R Z6791 u116 116),Z2637,Z2637⟩,⟨Z3689,(R (R Z7593 u28 28) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5211 u22 22) u86 86) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2044,(R Z5644 u96 96),Z2044,Z2044⟩,⟨Z2854,Z6937,Z2854,Z2854⟩,⟨Z3854,(R Z7756 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R Z7793 u108 108),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5233 u22 22) u86 86) u93 93),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨Z2879,(R Z7043 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u7 Z306 7),(R Z4352 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5309 u22 22) u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2304,Z5804,Z2304,Z2304⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7239,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z480 90),Z4646,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨(R Z2478 u64 64),(R Z6495 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3469,(R Z7447 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4852,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1922,(R Z5586 u93 93),Z1922,Z1922⟩,⟨Z2677,(R Z6829 u28 28),Z2677,Z2677⟩,⟨Z3737,(R Z7656 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R Z7845 u108 108),(R u1 Z41 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5261 u22 22) u86 86),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2151,Z5743,Z2151,Z2151⟩,⟨(R u57 Z2933 57),Z7077,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4400 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z5433 u91 91) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z5826,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3257,(R Z7263 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z546,Z4716,Z546,Z546⟩,⟨(R u100 Z1753 100),(R (R Z5512 u93 93) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),Z6722,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z7490,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z739 71),Z4873,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5614 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6884,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3780,(R Z7701 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4204 u22 22) u86 86) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5277 u22 22) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4448 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1558,(R Z5460 u91 91),Z1558,Z1558⟩,⟨Z2413,Z5848,Z2413,Z2413⟩,⟨Z3352,Z7320,Z3352,Z3352⟩⟩,⟨⟨Z577,(R (R Z4779 u22 22) u86 86),Z577,Z577⟩,⟨(R u100 Z1797 100),(R Z5546 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2596,(R Z6762 u116 116),Z2596,Z2596⟩,⟨Z3635,Z7572,Z3635,Z3635⟩⟩,⟨⟨Z778,Z4892,Z778,Z778⟩,⟨(R u71 Z2007 71),(R Z5631 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2834,Z6900,Z2834,Z2834⟩,⟨Z3825,(R Z7734 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4249 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5293 u22 22) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z5782,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z7175,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4579,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5476 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z5866,Z2443,Z2443⟩,⟨Z3422,Z7400,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z605 14),(R Z4812 u91 91),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1879,(R Z5569 u93 93),Z1879,Z1879⟩,⟨Z2656,Z6797,Z2656,Z2656⟩,⟨Z3694,Z7598,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5215 u22 22) u86 86) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2055 u36 36),(R Z5649 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2858,Z6975,Z2858,Z2858⟩,⟨Z3861,(R Z7762 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7777,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5220 u22 22) u86 86) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2061 100),Z5710,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2864,(R Z6996 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4316 u91 91) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1199 20),(R (R Z5298 u22 22) u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2252,Z5787,Z2252,Z2252⟩,⟨(R u121 Z3055 121),(R Z7198 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4592,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1678 1),(R Z5481 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2450,Z5871,Z2450,Z2450⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z647 u78 78),(R Z4824 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1898,(R Z5574 u93 93),Z1898,Z1898⟩,⟨(R Z2661 u116 116),Z6807,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,Z7612,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3966,(R Z7825 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5239 u22 22) u86 86) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2115 121),Z5731,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z7054,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z318 71),(R Z4365 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5420 u91 91) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2318,Z5811,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7247,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4681,Z493,Z493⟩,⟨(R Z1734 u36 36),(R Z5499 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6543 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),Z4862,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z5603 u96 96),Z1931,Z1931⟩,⟨Z2719,(R Z6843 u28 28),Z2719,Z2719⟩,⟨Z3754,Z7681,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z5266 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2162,Z5748,Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R Z7103 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z5438 u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u62 Z2362 62),Z5833,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3263 u125 125),(R Z7285 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z553,Z4730,Z553,Z553⟩,⟨Z1758,(R (R Z5517 u93 93) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z6739,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,Z7513,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),Z4881,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,(R Z5619 u96 96),Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z7714 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4224 u22 22) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5282 u22 22) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z5768,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7141 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4464 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z5465 u91 91),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2427,Z5855,Z2427,Z2427⟩,⟨Z3373,Z7329,Z3373,Z3373⟩⟩,⟨⟨Z586,(R (R Z4800 u91 91) u96 96),Z586,Z586⟩,⟨(R u100 Z1848 100),(R Z5553 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6772,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3647,(R Z7584 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z806 u78 78),Z4897,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u71 Z2018 71),(R Z5637 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2843,(R Z6922 u28 28),Z2843,Z2843⟩,⟨Z3832,(R Z7740 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,Z7781,(R u1 Z16 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z2069 100),Z5714,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2869,(R Z7005 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4333 u91 91),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5302 u22 22) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2261,Z5794,Z2261,Z2261⟩,⟨Z3071,(R Z7213 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z447 14),Z4614,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u65 Z1695 65),(R Z5487 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z6309 u28 28),Z2454,Z2454⟩,⟨Z3446,Z7437,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z653 14),(R Z4832 u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1905,(R Z5578 u93 93),Z1905,Z1905⟩,⟨Z2665,Z6812,Z2665,Z2665⟩,⟨Z3722,(R Z7627 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3992 u91 91),(R Z7830 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2123 121),Z5735,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z7059,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4372 u93 93) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5424 u91 91) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2336,Z5816,Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7253 u28 28) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z518,Z4694,Z518,Z518⟩,⟨(R u100 Z1740 100),(R Z5503 u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R Z6567 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7470 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1940,(R Z5607 u96 96),Z1940,Z1940⟩,⟨Z2740,Z6850,Z2740,Z2740⟩,⟨Z3759,(R Z7690 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4193 u22 22) u86 86) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R Z5270 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5754,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2945 57),(R Z7118 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4428 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1471 u30 30),(R (R Z5442 u91 91) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5838,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3328,Z7293,Z3328,Z3328⟩⟩,⟨⟨Z561,(R (R (R Z4771 u22 22) u86 86) u96 96),Z561,Z561⟩,⟨(R Z1787 u36 36),(R Z5536 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2572,Z6750,Z2572,Z2572⟩,⟨Z3615,(R Z7526 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u14 Z761 14),Z4885,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u7 Z1987 7),(R Z5623 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2789 62),Z6893,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,Z7722,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4235 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5286 u22 22) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,Z5772,Z2234,Z2234⟩,⟨(R u57 Z3020 57),Z7158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,Z4536,Z386,Z386⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5469 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2433,Z5859,Z2433,Z2433⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z595 u108 108),(R Z4805 u91 91),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5558 u93 93),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2623,(R Z6783 u28 28),Z2623,Z2623⟩,⟨Z3663,(R Z7590 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4901,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u71 Z2023 71),(R Z5641 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2851,Z6933,Z2851,Z2851⟩,⟨Z3839,(R Z7753 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7790,(R u65 Z21 65)⟩,⟨(R u20 Z924 20),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z2074 100),Z5719,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2876,Z7037,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z302 7),(R Z4340 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5306 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2268 u36 36),Z5800,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7223 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z469 90),Z4632,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1703 65),(R Z5491 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R Z6411 u28 28),Z2472,Z2472⟩,⟨Z3454,Z7443,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z663 14),(R Z4836 u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1919,(R Z5583 u93 93),Z1919,Z1919⟩,⟨Z2671,Z6817,Z2671,Z2671⟩,⟨Z3732,(R Z7647 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R Z7837 u108 108),(R u1 Z38 1)⟩,⟨(R u20 Z989 20),(R (R Z5258 u22 22) u86 86),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2131,Z5740,Z2131,Z2131⟩,⟨(R (R Z2927 u116 116) u118 118),Z7070,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4386 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5429 u91 91) u93 93),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z5821,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z7260,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4704,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u100 Z1749 100),(R Z5508 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z6715,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R (R Z7484 u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),Z4870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1954,(R Z5611 u96 96),Z1954,Z1954⟩,⟨Z2761,Z6855,Z2761,Z2761⟩,⟨Z3775,(R Z7696 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4200 u22 22) u86 86) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5274 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2191,Z5758,Z2191,Z2191⟩,⟨(R u121 Z2955 121),(R Z7126 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4440 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1555,(R Z5457 u91 91),Z1555,Z1555⟩,⟨Z2406,Z5844,Z2406,Z2406⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨Z573,(R (R Z4776 u22 22) u86 86),Z573,Z573⟩,⟨Z1791,(R Z5542 u93 93),Z1791,Z1791⟩,⟨Z2582,Z6755,Z2582,Z2582⟩,⟨Z3620,(R Z7537 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z772 14),Z4889,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u7 Z1995 7),(R Z5628 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,(R Z6897 u108 108),Z2827,Z2827⟩,⟨Z3821,(R (R Z7728 u108 108) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4246 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5290 u22 22) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2239 u108 108),Z5778,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3030 57),(R (R Z7168 u108 108) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5473 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2439,Z5863,Z2439,Z2439⟩,⟨Z3390,Z7364,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4809 u91 91),Z599,Z599⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5564 u93 93),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2651,Z6793,Z2651,Z2651⟩,⟨Z3690,(R Z7594 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5212 u22 22) u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2050,(R Z5645 u96 96),Z2050,Z2050⟩,⟨Z2855,(R Z6942 u108 108),Z2855,Z2855⟩,⟨Z3858,(R (R Z7759 u28 28) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7794 u116 116),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5234 u22 22) u86 86) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2086 57),Z5726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z7044,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z309 7),(R Z4359 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5310 u22 22) u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2308,Z5805,Z2308,Z2308⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7243,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z481,Z4649,Z481,Z481⟩,⟨Z1720,(R Z5495 u91 91),Z1720,Z1720⟩,⟨(R Z2480 u64 64),Z6497,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3471,(R Z7448 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4855,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1923,(R Z5598 u96 96),Z1923,Z1923⟩,⟨(R u20 Z2679 20),Z6830,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3738,(R Z7669 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,Z7847,(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5262 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2154,Z5744,Z2154,Z2154⟩,⟨(R u57 Z2936 57),(R Z7078 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4404 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5434 u91 91) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z5827,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7274 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4718,Z547,Z547⟩,⟨(R u100 Z1754 100),(R (R Z5513 u93 93) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2544 121),Z6731,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z740 71),Z4874,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1973 u118 118),(R Z5615 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6885,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3782,Z7702,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4214 u22 22) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5278 u22 22) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,Z5762,Z2200,Z2200⟩,⟨(R u121 Z2962 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4452 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1559,(R Z5461 u91 91),Z1559,Z1559⟩,⟨Z2417,Z5849,Z2417,Z2417⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z578,(R (R Z4781 u22 22) u86 86),Z578,Z578⟩,⟨(R u100 Z1799 100),(R Z5548 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6764,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3637,Z7575,Z3637,Z3637⟩⟩,⟨⟨Z783,Z4893,Z783,Z783⟩,⟨(R u71 Z2010 71),(R Z5632 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2836,Z6901,Z2836,Z2836⟩,⟨Z3827,(R Z7735 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4251 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5294 u22 22) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z5783,Z2245,Z2245⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4580,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5477 u91 91),Z1659,Z1659⟩,⟨Z2444,Z5867,Z2444,Z2444⟩,⟨Z3424,Z7402,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4813 u93 93) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1885,(R Z5570 u93 93),Z1885,Z1885⟩,⟨Z2657,Z6799,Z2657,Z2657⟩,⟨Z3696,Z7599,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5216 u22 22) u86 86) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2056 u36 36),(R Z5650 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2859,(R Z6982 u28 28),Z2859,Z2859⟩,⟨Z3862,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31577 ok31577)
